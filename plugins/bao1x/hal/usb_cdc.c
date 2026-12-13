/*
 * LeanKey Zero-Rust Corigine xUDC USB 2.0 High-Speed CDC-ACM Driver (Baochip-1x).
 *
 * Pure freestanding C99 (<stdint.h>/<stddef.h> only, polling mode, 0 IRQs, 0 heap).
 * Derived directly from Baochip-1x hardware register definitions:
 *   - CORIGINE_USB_BASE = 0x50202000 (DEV_OFFSET = 0x400)
 *   - IFRAM1 DMA window = 0x5003B000 (5 pages at top of HW_IFRAM1_MEM)
 *   - Dabao PC13 dual-purpose USB SE0 / user button via HW_IOX_BASE = 0x5012F000
 */
#include "usb_cdc.h"

/* --- Memory-mapped peripheral bases --- */
#define CORIGINE_USB_BASE   0x50202000u
#define CORIGINE_DEV_BASE   (CORIGINE_USB_BASE + 0x400u)
#define HW_IOX_BASE         ((volatile uint32_t *)0x5012F000u)
#define HW_D11CTIME_BASE    ((volatile uint32_t *)0x40042040u)
#define HW_SYSCTRL_BASE     ((volatile uint32_t *)0x40040000u)

#define UDC_REG(byte_off)   (*(volatile uint32_t *)(CORIGINE_DEV_BASE + (byte_off)))
#define UDC_RAW(byte_off)   (*(volatile uint32_t *)(CORIGINE_USB_BASE + (byte_off)))

/* Corigine DEV register byte offsets (from CORIGINE_DEV_BASE) */
#define REG_DEVCAP          0x000u
#define REG_DEVCONFIG       0x010u
#define REG_EVENTCONFIG     0x014u
#define REG_USBCMD          0x020u
#define REG_USBSTS          0x024u
#define REG_DCBAPLO         0x028u
#define REG_DCBAPHI         0x02Cu
#define REG_PORTSC          0x030u
#define REG_U3PORTPMSC      0x034u
#define REG_U2PORTPMSC      0x038u
#define REG_DOORBELL        0x040u
#define REG_EPENABLE        0x060u
#define REG_EPRUNNING       0x064u
#define REG_CMDPARA0        0x070u
#define REG_CMDPARA1        0x074u
#define REG_CMDCTRL         0x078u
#define REG_IMAN            0x100u
#define REG_IMOD            0x104u
#define REG_ERSTSZ          0x108u
#define REG_ERSTBALO        0x110u
#define REG_ERSTBAHI        0x114u
#define REG_ERDPLO          0x118u
#define REG_ERDPHI          0x11Cu

/* IOX register word indices (Port PC = index 2, pin 13) */
#define IOX_AFSEL5          5u
#define IOX_GPIOOUT_PC      (76u + 2u)
#define IOX_GPIOOE_PC       (82u + 2u)
#define IOX_GPIOPU_PC       (88u + 2u)
#define IOX_GPIOIN_PC       (94u + 2u)
#define IOX_SCHM_PC         (140u + 2u)
#define PC13_BIT            (1u << 13)

/* IFRAM1 layout (top 5 pages of 0x50020000 + 128 KiB = 0x5003B000) */
#define CRG_UDC_MEMBASE         0x5003B000u
#define CRG_EVENT_RING_SIZE     32u
#define CRG_EP0_TD_RING_SIZE    16u
#define CRG_EP_NUM              8u
#define CRG_TD_RING_SIZE        64u
#define CRG_UDC_EP0_REQBUFSIZE  256u
#define CRG_UDC_APP_BUF_LEN     512u

#define OFF_ERST        0x0000u
#define OFF_EVENTRING   0x0100u
#define OFF_EPCX        (OFF_EVENTRING + CRG_EVENT_RING_SIZE * 16u) /* 0x0300 */
#define OFF_EP0_TR      (OFF_EPCX + 0x0200u)                        /* 0x0500 */
#define OFF_EP_TR       (OFF_EP0_TR + 0x0100u)                      /* 0x0600 */
#define OFF_EP0_BUF     (OFF_EP_TR + CRG_TD_RING_SIZE * CRG_EP_NUM * 16u)
#define OFF_APP_BUF     (OFF_EP0_BUF + CRG_UDC_EP0_REQBUFSIZE)

/* Directions: USB_SEND (device->host IN) = 0, USB_RECV (host->device OUT) = 1 */
#define DIR_SEND 0u
#define DIR_RECV 1u

/* TRB types */
#define TRB_XFER_NORMAL     1u
#define TRB_DATA_STAGE      3u
#define TRB_STATUS_STAGE    4u
#define TRB_LINK            6u
#define TRB_EVT_XFER        32u
#define TRB_EVT_CMD_COMPL   33u
#define TRB_EVT_PORT_CHG    34u
#define TRB_SETUP_PKT       40u

/* Commands */
#define CMD_INIT_EP0        0u
#define CMD_UPDATE_EP0      1u
#define CMD_SET_ADDR        2u
#define CMD_CONFIG_EP       4u
#define CMD_SET_HALT        5u

typedef struct {
    uint32_t dplo;
    uint32_t dphi;
    uint32_t dw2;
    uint32_t dw3;
} trb_t;

typedef struct {
    uint32_t seg_addr_lo;
    uint32_t seg_addr_hi;
    uint32_t seg_size;
    uint32_t rsvd;
} erst_t;

typedef struct {
    uint32_t dw0;
    uint32_t dw1;
    uint32_t dw2;
    uint32_t dw3;
} epcx_t;

typedef struct {
    trb_t   *first_trb;
    trb_t   *last_trb;
    trb_t   *enq_pt;
    uint8_t  pcs;
    uint8_t  running;
} ep_ring_t;

static ep_ring_t g_eps[CRG_EP_NUM];
static volatile trb_t *g_evt_dq;
static volatile trb_t *g_evt_last;
static uint8_t g_evt_ccs;
static uint8_t g_setup_tag;
static uint8_t g_configured;
static uint8_t g_dtr;
static uint8_t g_cur_iface;
static uintptr_t g_ep0_data;
static uintptr_t g_ep0_status;
static uintptr_t g_initial_status;
static uintptr_t g_tx_pending;
static uintptr_t g_rx_pending;
static uint8_t g_tx_failed;

/* Software CDC RX ring buffer in SRAM */
#define SW_RING_CAP 2048u
static uint8_t  g_rx_ring[SW_RING_CAP];
static uint32_t g_rx_head, g_rx_tail;

static void invalidate_session(void) {
    if (g_configured || g_tx_pending) g_tx_failed = 1u;
    g_configured = 0u;
    g_rx_pending = 0u;
    g_rx_head = g_rx_tail = 0u;
}

static void spin_approx_ms(uint32_t ms) {
    /* Conservative busy-wait (~200-700 MHz CPU clock -> ~150k loop iters/ms) */
    for (uint32_t m = 0; m < ms; m++) {
        for (uint32_t i = 0; i < 160000u; i++) {
            __asm__ volatile ("nop");
        }
    }
}

static void mem_zero32(volatile uint32_t *dst, size_t words) {
    for (size_t i = 0; i < words; i++) {
        dst[i] = 0u;
    }
}

static void mem_copy8(uint8_t *dst, const uint8_t *src, size_t n) {
    for (size_t i = 0; i < n; i++) {
        dst[i] = src[i];
    }
}

/* --- Dabao PC13 GPIO helpers --- */
static void dabao_pc13_se0_assert(void) {
    /* Set PC13 AFSEL to GPIO (00 in bits 10..11 of AFSEL5) */
    HW_IOX_BASE[IOX_AFSEL5] &= ~(3u << ((13u - 8u) * 2u));
    HW_IOX_BASE[IOX_GPIOPU_PC] |= PC13_BIT;
    HW_IOX_BASE[IOX_GPIOOUT_PC] &= ~PC13_BIT; /* Drive LOW = SE0 */
    HW_IOX_BASE[IOX_GPIOOE_PC] |= PC13_BIT;   /* Output enable */
}

static void dabao_pc13_se0_release_to_button(void) {
    HW_IOX_BASE[IOX_SCHM_PC] |= PC13_BIT;     /* Schmitt trigger enable */
    HW_IOX_BASE[IOX_GPIOPU_PC] |= PC13_BIT;   /* Pull-up enable */
    HW_IOX_BASE[IOX_GPIOOE_PC] &= ~PC13_BIT;  /* Switch to Input for button */
    spin_approx_ms(5);
}

int dabao_button_pressed(void) {
    /* Active-low switch on PC13 with pull-up */
    return (HW_IOX_BASE[IOX_GPIOIN_PC] & PC13_BIT) == 0u ? 1 : 0;
}

void dabao_hold_disconnect(void) {
    dabao_pc13_se0_assert();
    invalidate_session();
}

void dabao_reboot_to_boot1(void) {
    UDC_REG(REG_IMAN) = 0u;
    UDC_REG(REG_USBCMD) = 0u;
    UDC_REG(REG_EVENTCONFIG) = 0u;
    dabao_pc13_se0_assert();
    spin_approx_ms(300);
    HW_SYSCTRL_BASE[32] = 0x55AAu; /* SFR_RCURST0 */
    for (;;) {
        __asm__ volatile ("wfi");
    }
}

/* --- Corigine command & TRB ring helpers --- */
static int command_ready(void) {
    for (uint32_t polls = 0; polls < 2000000u; ++polls)
        if (!(UDC_REG(REG_CMDCTRL) & 1u)) return 1;
    g_tx_failed = 1u;
    return 0;
}

static int udc_issue_cmd(uint32_t cmd, uint32_t p0, uint32_t p1) {
    if (g_tx_failed || !command_ready()) return 0;
    UDC_REG(REG_CMDPARA0) = p0;
    UDC_REG(REG_CMDPARA1) = p1;
    UDC_REG(REG_CMDCTRL)  = 1u | ((cmd & 0xFu) << 4);
    __asm__ volatile ("fence iorw, iorw" ::: "memory");
    return command_ready();
}

static void udc_knock_doorbell(uint32_t pei) {
    __asm__ volatile ("fence iorw, iorw" ::: "memory");
    UDC_REG(REG_DOORBELL) = pei & 0x1Fu;
}

static void ring_setup_link(trb_t *trb, trb_t *target) {
    trb->dplo = ((uint32_t)(uintptr_t)target) & 0xFFFFFFF0u;
    trb->dphi = 0u;
    trb->dw2  = 0u;
    trb->dw3  = (TRB_LINK << 10) | (1u << 1); /* link_toggle_cycle = 1 */
}

static void ring_advance(ep_ring_t *ep) {
    ep->enq_pt++;
    uint32_t t = (ep->enq_pt->dw3 >> 10) & 0x3Fu;
    if (t == TRB_LINK) {
        if (ep->pcs) {
            ep->enq_pt->dw3 |= 1u;
        } else {
            ep->enq_pt->dw3 &= ~1u;
        }
        ep->pcs ^= 1u;
        ep->enq_pt = ep->first_trb;
    }
}

static void ep0_queue_status(uint8_t set_addr, uint8_t stall, uint8_t dir) {
    ep_ring_t *ep = &g_eps[0];
    trb_t *trb = ep->enq_pt;
    g_ep0_status = (uintptr_t)trb;
    trb->dplo = 0u;
    trb->dphi = 0u;
    trb->dw2  = 0u;
    trb->dw3  = (uint32_t)(ep->pcs & 1u)
              | (1u << 5) /* IOC */
              | (TRB_STATUS_STAGE << 10)
              | ((uint32_t)(dir & 1u) << 16)
              | ((uint32_t)(g_setup_tag & 3u) << 17)
              | ((uint32_t)(stall & 1u) << 19)
              | ((uint32_t)(set_addr & 1u) << 20);
    ring_advance(ep);
    udc_knock_doorbell(0u);
}

static void ep0_send(const void *src, size_t len) {
    uint8_t *ep0_buf = (uint8_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_EP0_BUF);
    ep_ring_t *ep = &g_eps[0];
    if (len > 0u) {
        if (src != ep0_buf) {
            mem_copy8(ep0_buf, (const uint8_t *)src, len);
        }
        trb_t *trb = ep->enq_pt;
        g_ep0_data = (uintptr_t)trb;
        trb->dplo = (uint32_t)(uintptr_t)ep0_buf;
        trb->dphi = 0u;
        trb->dw2  = (uint32_t)(len & 0x3FFFFu);
        trb->dw3  = (uint32_t)(ep->pcs & 1u)
                  | (1u << 2) /* ISP */
                  | (1u << 5) /* IOC */
                  | (TRB_DATA_STAGE << 10)
                  | ((uint32_t)DIR_SEND << 16)
                  | ((uint32_t)(g_setup_tag & 3u) << 17);
        ring_advance(ep);
    }
    ep0_queue_status(0u, 0u, DIR_RECV);
}

static void ep0_receive(size_t len) {
    uint8_t *ep0_buf = (uint8_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_EP0_BUF);
    ep_ring_t *ep = &g_eps[0];
    if (len > 0u) {
        trb_t *trb = ep->enq_pt;
        g_ep0_data = (uintptr_t)trb;
        trb->dplo = (uint32_t)(uintptr_t)ep0_buf;
        trb->dphi = 0u;
        trb->dw2  = (uint32_t)(len & 0x3FFFFu);
        trb->dw3  = (uint32_t)(ep->pcs & 1u)
                  | (1u << 2) /* ISP */
                  | (1u << 5)
                  | (TRB_DATA_STAGE << 10)
                  | ((uint32_t)DIR_RECV << 16)
                  | ((uint32_t)(g_setup_tag & 3u) << 17);
        ring_advance(ep);
    }
    ep0_queue_status(0u, 0u, DIR_SEND);
}

static void ep0_stall(void) {
    ep0_queue_status(0u, 1u, DIR_SEND);
}

static uint32_t pei_of(uint8_t ep_num, uint8_t dir) {
    return (uint32_t)(2u * ep_num + (dir ? 1u : 0u));
}

static uint8_t *cdc_rx_dma_buf(void) {
    return (uint8_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_APP_BUF + CRG_UDC_APP_BUF_LEN * 2u);
}

static uint8_t *cdc_tx_dma_buf(void) {
    return (uint8_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_APP_BUF + CRG_UDC_APP_BUF_LEN * 3u);
}

static int ep_enable(uint8_t ep_num, uint8_t dir, uint16_t mps, uint8_t hw_ep_type) {
    uint32_t pei = pei_of(ep_num, dir);
    ep_ring_t *ep = &g_eps[pei];
    uintptr_t ring_addr = CRG_UDC_MEMBASE + OFF_EP_TR + (pei - 2u) * CRG_TD_RING_SIZE * sizeof(trb_t);
    mem_zero32((volatile uint32_t *)ring_addr, (CRG_TD_RING_SIZE * sizeof(trb_t)) / 4u);

    ep->first_trb = (trb_t *)ring_addr;
    ep->last_trb  = ep->first_trb + (CRG_TD_RING_SIZE - 1u);
    ep->enq_pt    = ep->first_trb;
    ep->pcs       = 1u;
    ep->running   = 1u;
    ring_setup_link(ep->last_trb, ep->first_trb);

    epcx_t *epcx = ((epcx_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_EPCX)) + (pei - 2u);
    uint32_t interval = (hw_ep_type == 3u) ? 3u : 0u; /* IntrOutbound */
    epcx->dw0 = (((uint32_t)(ep_num & 0xFu)) << 3) | (interval << 16);
    epcx->dw1 = (((uint32_t)(hw_ep_type & 0x7u)) << 3)
              | (15u << 8) /* max burst */
              | (((uint32_t)(mps & 0x7FFu)) << 16);
    epcx->dw2 = (((uint32_t)ring_addr) & 0xFFFFFFF0u) | 1u; /* deq_cyc_state = 1 */
    epcx->dw3 = 0u;
    __asm__ volatile ("fence iorw, iorw" ::: "memory");

    if (!udc_issue_cmd(CMD_CONFIG_EP, 1u << pei, 0u)) return 0;
    for (uint32_t polls = 0; polls < 2000000u; ++polls)
        if (UDC_REG(REG_EPENABLE) & (1u << pei)) return 1;
    g_tx_failed = 1u;
    return 0;
}

static void ep_bulk_xfer(uint8_t ep_num, uint8_t dir, void *buf, size_t len) {
    uint32_t pei = pei_of(ep_num, dir);
    ep_ring_t *ep = &g_eps[pei];
    trb_t *trb = ep->enq_pt;
    if (dir == DIR_SEND) g_tx_pending = (uintptr_t)trb;
    else g_rx_pending = (uintptr_t)trb;
    trb->dplo = (uint32_t)(uintptr_t)buf;
    trb->dphi = 0u;
    trb->dw2  = ((uint32_t)(len & 0x3FFFFu)) | (1u << 18); /* TD_SIZE = 1 */
    trb->dw3  = (uint32_t)(ep->pcs & 1u)
              | (1u << 5) /* IOC */
              | (TRB_XFER_NORMAL << 10);
    ring_advance(ep);
    udc_knock_doorbell(pei);
}

/* --- USB Descriptors (1d50:6196 so existing udev uaccess rule matches!) --- */
static const uint8_t k_dev_desc[18] = {
    18, 0x01, 0x00, 0x02,
    0xEF, 0x02, 0x01, /* Miscellaneous / IAD */
    64,               /* bMaxPacketSize0 */
    0x50, 0x1D,       /* idVendor  = 0x1d50 */
    0x96, 0x61,       /* idProduct = 0x6196 */
    0x00, 0x02,       /* bcdDevice = 2.00 (LeanKey) */
    1, 2, 3,          /* iManufacturer, iProduct, iSerialNumber */
    1                 /* bNumConfigurations */
};

static size_t build_cfg_desc(uint8_t *dst, int is_hs) {
    uint16_t bulk_mps = is_hs ? 512u : 64u;
    uint16_t int_mps  = is_hs ? 16u  : 8u;
    uint8_t  int_ivl  = is_hs ? 9u   : 10u;
    const uint8_t tmpl[75] = {
        /* Config (9) */
        9, 0x02, 75, 0, 2, 1, 0, 0xC0, 250,
        /* IAD (8) */
        8, 0x0B, 0, 2, 0x02, 0x02, 0x01, 0,
        /* Interface 0: CDC Comm (9) */
        9, 0x04, 0, 0, 1, 0x02, 0x02, 0x01, 0,
        /* CDC Header (5) */
        5, 0x24, 0x00, 0x10, 0x01,
        /* CDC Call Mgmt (5) */
        5, 0x24, 0x01, 0x00, 1,
        /* CDC ACM (4) */
        4, 0x24, 0x02, 0x02,
        /* CDC Union (5) */
        5, 0x24, 0x06, 0, 1,
        /* EP2 IN Interrupt (7) */
        7, 0x05, 0x82, 0x03, (uint8_t)(int_mps & 0xFFu), (uint8_t)(int_mps >> 8), int_ivl,
        /* Interface 1: CDC Data (9) */
        9, 0x04, 1, 0, 2, 0x0A, 0x00, 0x00, 0,
        /* EP3 OUT Bulk (7) */
        7, 0x05, 0x03, 0x02, (uint8_t)(bulk_mps & 0xFFu), (uint8_t)(bulk_mps >> 8), 0,
        /* EP3 IN Bulk (7) */
        7, 0x05, 0x83, 0x02, (uint8_t)(bulk_mps & 0xFFu), (uint8_t)(bulk_mps >> 8), 0,
    };
    mem_copy8(dst, tmpl, sizeof(tmpl));
    return sizeof(tmpl);
}

static size_t build_utf16_str(uint8_t *dst, const char *s) {
    size_t n = 0u;
    while (s[n] != '\0' && n < 60u) {
        n++;
    }
    size_t total = 2u + n * 2u;
    dst[0] = (uint8_t)total;
    dst[1] = 0x03u;
    for (size_t i = 0; i < n; i++) {
        dst[2u + i * 2u]      = (uint8_t)s[i];
        dst[2u + i * 2u + 1u] = 0u;
    }
    return total;
}

static void udc_update_speed(void) {
    uint32_t spd = (UDC_REG(REG_PORTSC) >> 10) & 0xFu;
    if (spd == 3u || spd == 1u) {
        udc_issue_cmd(CMD_UPDATE_EP0, 64u << 16, 0u);
    }
}

static void handle_setup_pkt(const uint8_t setup[8]) {
    if (g_ep0_status || g_ep0_data) {
        g_tx_failed = 1u;
        return;
    }
    uint8_t  bmReqType = setup[0];
    uint8_t  bRequest  = setup[1];
    uint16_t wValue    = (uint16_t)setup[2] | ((uint16_t)setup[3] << 8);
    uint16_t wIndex    = (uint16_t)setup[4] | ((uint16_t)setup[5] << 8);
    uint16_t wLength   = (uint16_t)setup[6] | ((uint16_t)setup[7] << 8);
    uint8_t *ep0_buf   = (uint8_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_EP0_BUF);

    uint8_t req_type = bmReqType & 0x60u;
    if (req_type == 0x00u) { /* Standard */
        switch (bRequest) {
        case 0x00u: { /* GET_STATUS */
            ep0_buf[0] = ((bmReqType & 0x1Fu) == 0u) ? 1u : 0u;
            ep0_buf[1] = 0u;
            ep0_send(ep0_buf, 2u);
            break;
        }
        case 0x05u: { /* SET_ADDRESS */
            if (!udc_issue_cmd(CMD_SET_ADDR, (uint32_t)(wValue & 0xFFu), 0u)) return;
            ep0_queue_status(1u, 0u, DIR_SEND);
            break;
        }
        case 0x06u: { /* GET_DESCRIPTOR */
            uint8_t dtype = (uint8_t)(wValue >> 8);
            uint8_t didx  = (uint8_t)(wValue & 0xFFu);
            int is_hs = (((UDC_REG(REG_PORTSC) >> 10) & 0xFu) == 3u);
            if (dtype == 0x01u) { /* DEVICE */
                size_t n = wLength < sizeof(k_dev_desc) ? wLength : sizeof(k_dev_desc);
                ep0_send(k_dev_desc, n);
            } else if (dtype == 0x02u || dtype == 0x07u) { /* CONFIG / OTHER_SPEED */
                size_t total = build_cfg_desc(ep0_buf, dtype == 0x02u ? is_hs : !is_hs);
                if (dtype == 0x07u) {
                    ep0_buf[1] = 0x07u;
                }
                size_t n = wLength < total ? wLength : total;
                ep0_send(ep0_buf, n);
            } else if (dtype == 0x03u) { /* STRING */
                size_t total;
                if (didx == 0u) {
                    ep0_buf[0] = 4u; ep0_buf[1] = 0x03u; ep0_buf[2] = 0x09u; ep0_buf[3] = 0x04u;
                    total = 4u;
                } else if (didx == 1u) {
                    total = build_utf16_str(ep0_buf, "Verity Labs");
                } else if (didx == 2u) {
                    total = build_utf16_str(ep0_buf, "LeanKey PQ Wallet");
                } else {
                    total = build_utf16_str(ep0_buf, "KAX62A");
                }
                size_t n = wLength < total ? wLength : total;
                ep0_send(ep0_buf, n);
            } else {
                ep0_stall();
            }
            break;
        }
        case 0x08u: { /* GET_CONFIGURATION */
            ep0_buf[0] = g_configured;
            ep0_send(ep0_buf, 1u);
            break;
        }
        case 0x09u: { /* SET_CONFIGURATION */
            if (wValue == 0u) {
                invalidate_session();
                ep0_send(NULL, 0u);
            } else if (wValue == 1u) {
                if (g_configured) {
                    invalidate_session();
                    return;
                }
                int is_hs = (((UDC_REG(REG_PORTSC) >> 10) & 0xFu) == 3u);
                uint16_t bulk_mps = is_hs ? 512u : 64u;
                uint16_t int_mps  = is_hs ? 16u  : 8u;
                /* Note Corigine HW ep_type reversal:
                   Outbound (device->host IN): Bulk=2, Intr=3
                   Inbound  (host->device OUT): Bulk=6 (2+4) */
                if (!ep_enable(2u, DIR_SEND, int_mps, 3u) ||
                    !ep_enable(3u, DIR_RECV, bulk_mps, 6u) ||
                    !ep_enable(3u, DIR_SEND, bulk_mps, 2u)) return;
                g_configured = 1u;
                ep_bulk_xfer(3u, DIR_RECV, cdc_rx_dma_buf(), CRG_UDC_APP_BUF_LEN);
                ep0_send(NULL, 0u);
            } else {
                ep0_stall();
            }
            break;
        }
        case 0x0Au: { /* GET_INTERFACE */
            ep0_buf[0] = g_cur_iface;
            ep0_send(ep0_buf, 1u);
            break;
        }
        case 0x0Bu: { /* SET_INTERFACE */
            g_cur_iface = (uint8_t)(wValue & 0xFu);
            ep0_send(NULL, 0u);
            break;
        }
        default:
            (void)wIndex;
            ep0_stall();
            break;
        }
    } else if (req_type == 0x20u) { /* CDC Class */
        if (bRequest == 0x20u) { /* SET_LINE_CODING */
            if (wLength == 7u) {
                ep0_receive(7u);
            } else {
                ep0_stall();
            }
        } else if (bRequest == 0x21u) { /* GET_LINE_CODING */
            uint32_t baud = 115200u;
            ep0_buf[0] = (uint8_t)(baud & 0xFFu);
            ep0_buf[1] = (uint8_t)((baud >> 8) & 0xFFu);
            ep0_buf[2] = (uint8_t)((baud >> 16) & 0xFFu);
            ep0_buf[3] = (uint8_t)((baud >> 24) & 0xFFu);
            ep0_buf[4] = 0u; ep0_buf[5] = 0u; ep0_buf[6] = 8u;
            ep0_send(ep0_buf, wLength < 7u ? wLength : 7u);
        } else if (bmReqType == 0x21u && bRequest == 0x22u && wIndex == 0u && wLength == 0u) {
            if (g_dtr && !(wValue & 1u)) invalidate_session();
            g_dtr = wValue & 1u;
            ep0_send(NULL, 0u);
        } else {
            ep0_stall();
        }
    } else {
        ep0_stall();
    }
}

static int reset_ready(void) {
    for (uint32_t polls = 0; polls < 2000000u; ++polls)
        if (!(UDC_REG(REG_USBCMD) & (1u << 1))) return 1;
    g_tx_failed = 1u;
    dabao_pc13_se0_release_to_button();
    return 0;
}

void usb_cdc_init(void) {
    static const struct { uint16_t off; uint32_t val; } k_phy_magic[18] = {
        {0x0fc, 0x00000001u}, {0x084, 0x01401388u}, {0x0f4, 0x0000f023u},
        {0x088, 0x3b066409u}, {0x08c, 0x0d020407u}, {0x090, 0x04055050u},
        {0x094, 0x03030a07u}, {0x098, 0x05131304u}, {0x09c, 0x3b4b0d15u},
        {0x0a0, 0x14168c6eu}, {0x0a4, 0x18060408u}, {0x0a8, 0x4b120c0fu},
        {0x0ac, 0x03190d05u}, {0x0b0, 0x08080d09u}, {0x0b4, 0x20060b03u},
        {0x0b8, 0x040a8c0eu}, {0x0bc, 0x44087d5au}, {0x110, 0x00000000u},
    };

    g_configured = 0u;
    g_setup_tag = g_cur_iface = 0u;
    g_rx_pending = g_tx_pending = g_tx_failed = g_dtr = 0u;
    g_rx_head = g_rx_tail = 0u;

    /* Hold SE0 low so Linux sees clean USB disconnect before re-enumeration */
    dabao_pc13_se0_assert();
    spin_approx_ms(250);

    for (size_t i = 0; i < 18u; i++) {
        UDC_RAW(k_phy_magic[i].off) = k_phy_magic[i].val;
    }

    UDC_REG(REG_USBCMD) &= ~(1u << 2);
    UDC_REG(REG_USBCMD) |= (1u << 1); /* SOFT_RESET */
    if (!reset_ready()) return;

    volatile uint32_t dummy = 0u;
    for (uint32_t i = 0; i < 72u; i++) {
        dummy += UDC_RAW(i * 4u);
    }
    (void)dummy;

    UDC_REG(REG_USBCMD) &= ~((1u << 2) | 1u);
    UDC_REG(REG_USBCMD) |= (1u << 1);
    if (!reset_ready()) return;

    g_initial_status = g_ep0_data = g_ep0_status = 0u;
    mem_zero32((volatile uint32_t *)CRG_UDC_MEMBASE, (5u * 4096u) / 4u);

    UDC_REG(REG_DEVCONFIG) = 0x80u | 3u; /* High-Speed / Full-Speed */
    UDC_REG(REG_EVENTCONFIG) = (1u << 0) | (1u << 1) | (1u << 3)
                             | (1u << 4) | (1u << 5) | (1u << 6);

    /* Event Ring 0 */
    erst_t *erst = (erst_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_ERST);
    uintptr_t evt_base = CRG_UDC_MEMBASE + OFF_EVENTRING;
    erst->seg_addr_lo = (uint32_t)evt_base;
    erst->seg_addr_hi = 0u;
    erst->seg_size    = CRG_EVENT_RING_SIZE;
    erst->rsvd        = 0u;

    g_evt_dq   = (volatile trb_t *)evt_base;
    g_evt_last = ((volatile trb_t *)evt_base) + (CRG_EVENT_RING_SIZE - 1u);
    g_evt_ccs  = 1u;

    UDC_REG(REG_ERSTSZ)   = 1u;
    UDC_REG(REG_ERSTBALO) = (uint32_t)(uintptr_t)erst;
    UDC_REG(REG_ERSTBAHI) = 0u;
    UDC_REG(REG_ERDPLO)   = (((uint32_t)evt_base) & 0xFFFFFFF0u) | (1u << 3);
    UDC_REG(REG_ERDPHI)   = 0u;
    UDC_REG(REG_IMAN)     = 3u; /* IE | IP */
    UDC_REG(REG_IMOD)     = 0u;

    UDC_REG(REG_DCBAPLO)  = (CRG_UDC_MEMBASE + OFF_EPCX) & 0xFFFFFFC0u;
    UDC_REG(REG_DCBAPHI)  = 0u;
    __asm__ volatile ("fence iorw, iorw" ::: "memory");

    /* Init EP0 transfer ring */
    ep_ring_t *ep0 = &g_eps[0];
    ep0->first_trb = (trb_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_EP0_TR);
    ep0->last_trb  = ep0->first_trb + (CRG_EP0_TD_RING_SIZE - 1u);
    ep0->enq_pt    = ep0->first_trb;
    ep0->pcs       = 1u;
    ep0->running   = 1u;
    ring_setup_link(ep0->last_trb, ep0->first_trb);
    if (!udc_issue_cmd(CMD_INIT_EP0, (((uint32_t)(uintptr_t)ep0->first_trb) & 0xFFFFFFF0u) | 1u, 0u)) {
        dabao_pc13_se0_release_to_button();
        return;
    }

    UDC_REG(REG_U3PORTPMSC) = 0u;
    UDC_REG(REG_U2PORTPMSC) = 0u;

    /* Start controller */
    UDC_REG(REG_EVENTCONFIG) = (1u << 0) | (1u << 1) | (1u << 3)
                             | (1u << 4) | (1u << 5) | (1u << 6)
                             | (1u << 12) | (1u << 13) | (1u << 14);
    UDC_REG(REG_USBCMD) |= (1u << 3) | (1u << 2) | 1u; /* SYS_ERR | INT_EN | RUN_STOP */
    UDC_REG(REG_IMAN) |= 2u;
    if (!udc_issue_cmd(CMD_SET_ADDR, 0u, 0u)) {
        dabao_pc13_se0_release_to_button();
        return;
    }
    ep0_queue_status(1u, 0u, DIR_SEND);
    g_initial_status = g_ep0_status;
    g_ep0_status = 0u;
    udc_update_speed();

    spin_approx_ms(120);
    /* Release SE0 and return PC13 to button input */
    dabao_pc13_se0_release_to_button();
}

void usb_cdc_poll(void) {
    if (g_tx_failed) return;
    uint32_t sts = UDC_REG(REG_USBSTS);
    if (sts & (1u << 2)) { /* SYSTEM_ERR */
        invalidate_session();
        UDC_REG(REG_USBSTS) = (1u << 2);
    }
    if ((sts & (1u << 3)) == 0u) {
        return;
    }
    UDC_REG(REG_USBSTS) = (1u << 3); /* clear EINT */
    UDC_REG(REG_IMAN)  |= 1u;        /* clear IP */

    unsigned processed = 0;
    while (!g_tx_failed && processed < CRG_EVENT_RING_SIZE && (g_evt_dq->dw3 & 1u) == g_evt_ccs) {
        ++processed;
        uint32_t dw0 = g_evt_dq->dplo;
        uint32_t dw1 = g_evt_dq->dphi;
        uint32_t dw2 = g_evt_dq->dw2;
        uint32_t dw3 = g_evt_dq->dw3;

        uint32_t trb_type = (dw3 >> 10) & 0x3Fu;
        uint32_t pei      = (dw3 >> 16) & 0x1Fu;

        if (trb_type == TRB_EVT_PORT_CHG) {
            uint32_t portsc = UDC_REG(REG_PORTSC);
            if (!(portsc & 1u) || (portsc & ((1u << 4) | (1u << 17) | (1u << 21))))
                invalidate_session();
            UDC_REG(REG_PORTSC) = portsc;
            udc_update_speed();
            UDC_REG(REG_EVENTCONFIG) |= (1u << 16); /* SETUP_ENABLE */
        } else if (trb_type == TRB_SETUP_PKT) {
            uint8_t setup[8];
            setup[0] = (uint8_t)(dw0 & 0xFFu);
            setup[1] = (uint8_t)((dw0 >> 8) & 0xFFu);
            setup[2] = (uint8_t)((dw0 >> 16) & 0xFFu);
            setup[3] = (uint8_t)((dw0 >> 24) & 0xFFu);
            setup[4] = (uint8_t)(dw1 & 0xFFu);
            setup[5] = (uint8_t)((dw1 >> 8) & 0xFFu);
            setup[6] = (uint8_t)((dw1 >> 16) & 0xFFu);
            setup[7] = (uint8_t)((dw1 >> 24) & 0xFFu);
            g_setup_tag = (uint8_t)((dw3 >> 21) & 3u);
            handle_setup_pkt(setup);
        } else if (trb_type == TRB_EVT_XFER) {
            uint32_t comp_code = (dw2 >> 24) & 0xFFu;
            uint32_t residual  = dw2 & 0x1FFFFu;
            if (pei == 0u && g_initial_status && dw0 == g_initial_status) {
                if (dw1 || residual || (comp_code != 1u && comp_code != 193u)) g_tx_failed = 1u;
                g_initial_status = 0u;
            } else if (pei == 0u) {
                g_initial_status = 0u;
                uintptr_t *pending = g_ep0_data ? &g_ep0_data : &g_ep0_status;
                if (!*pending || dw0 != *pending || dw1 || comp_code != 1u || residual)
                    g_tx_failed = 1u;
                else
                    *pending = 0u;
            } else if (pei == pei_of(3u, DIR_SEND)) {
                if (!g_tx_pending || dw0 != g_tx_pending || dw1 || comp_code != 1u || residual)
                    g_tx_failed = 1u;
                g_tx_pending = 0u;
            } else if (pei == pei_of(3u, DIR_RECV) && g_configured) {
                if (!g_rx_pending || dw0 != g_rx_pending || dw1 || (comp_code != 1u && comp_code != 13u)
                    || residual > CRG_UDC_APP_BUF_LEN) {
                    invalidate_session();
                } else {
                    size_t actual = CRG_UDC_APP_BUF_LEN - residual;
                    const uint8_t *rx_dma = cdc_rx_dma_buf();
                    for (size_t i = 0; i < actual; i++) {
                        uint32_t next = (g_rx_head + 1u) % SW_RING_CAP;
                        if (next == g_rx_tail) {
                            invalidate_session();
                            break;
                        }
                        g_rx_ring[g_rx_head] = rx_dma[i];
                        g_rx_head = next;
                    }
                    /* Always re-arm EP3 OUT even on ZLP */
                    if (g_configured) ep_bulk_xfer(3u, DIR_RECV, cdc_rx_dma_buf(), CRG_UDC_APP_BUF_LEN);
                }
            }
        }

        if (g_evt_dq == g_evt_last) {
            g_evt_ccs ^= 1u;
            g_evt_dq = (volatile trb_t *)(uintptr_t)(CRG_UDC_MEMBASE + OFF_EVENTRING);
        } else {
            g_evt_dq++;
        }
    }

    if (processed) {
        UDC_REG(REG_ERDPHI) = 0u;
        UDC_REG(REG_ERDPLO) = (((uint32_t)(uintptr_t)g_evt_dq) & 0xFFFFFFF0u) | (1u << 3);
        __asm__ volatile ("fence iorw, iorw" ::: "memory");
    }
}

int usb_cdc_is_configured(void) {
    return g_configured && !g_tx_failed;
}

int usb_cdc_getc(void) {
    if (g_rx_tail == g_rx_head) {
        return -1;
    }
    uint8_t c = g_rx_ring[g_rx_tail];
    g_rx_tail = (g_rx_tail + 1u) % SW_RING_CAP;
    return (int)c;
}

int usb_cdc_write_bounded(const uint8_t *buf, size_t len, uint32_t polls) {
    if (!g_configured || g_tx_pending || g_tx_failed) return 0;
    while (len) {
        if (!polls) goto failed;
        --polls;
        usb_cdc_poll();
        if (!g_configured || g_tx_failed || g_rx_head != g_rx_tail || !polls) goto failed;
        size_t count = len < CRG_UDC_APP_BUF_LEN ? len : CRG_UDC_APP_BUF_LEN;
        mem_copy8(cdc_tx_dma_buf(), buf, count);
        ep_bulk_xfer(3u, DIR_SEND, cdc_tx_dma_buf(), count);
        while (g_tx_pending && !g_tx_failed && polls) {
            --polls;
            usb_cdc_poll();
            if (g_rx_head != g_rx_tail) goto failed;
        }
        if (g_tx_pending || g_tx_failed || !g_configured) goto failed;
        buf += count;
        len -= count;
    }
    return 1;
failed:
    g_tx_failed = 1u;
    return 0;
}

int usb_cdc_write(const uint8_t *buf, size_t len) {
    return usb_cdc_write_bounded(buf, len, 2000000u);
}

void usb_cdc_puts(const char *s) {
    size_t n = 0u;
    while (s[n] != '\0') {
        n++;
    }
    usb_cdc_write((const uint8_t *)s, n);
}
