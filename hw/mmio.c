/*
 * LeanKey Bare-Metal Interactive USB-Serial Kernel (Baochip-1x, 0 Rust).
 *
 * Bridges Corigine xUDC USB CDC-ACM (`usb_cdc.c`), the silicon `combohash`
 * `Keccak-f[1600]` accelerator (`0x4002b000`), BIO / cycle counters, Dabao
 * `PC13` physical confirmation button, and our `lean-native` RV32IMAC Lean 4
 * kernel (`LeanKey/BootSelfTest.lean`).
 */
#include <stdint.h>
#include <stddef.h>
#include "usb_cdc.h"

#define HW_SEG_MSG_MEM      ((volatile uint32_t *)0x40020400u)
#define HW_SEG_HOUT_MEM     ((volatile uint32_t *)0x40020600u)
#define HW_COMBOHASH_BASE   ((volatile uint32_t *)0x4002b000u)

#define CH_SFR_CRFUNC           0u
#define CH_SFR_AR               1u
#define CH_SFR_FR               3u
#define CH_SFR_OPT1             4u
#define CH_SFR_OPT2             5u
#define CH_SFR_OPT3             6u
#define CH_SFR_SEGPTR_MSG       12u
#define CH_SFR_SEGPTR_HOUT      13u

#define HF_SHA3                 6u
#define OPT2_IFSTART            (1u << 2)

/* Exported by LeanKey/BootSelfTest.lean via lean-native */
extern uint32_t leankey_verify_keccak_zero_lane0(uint32_t obs_lo, uint32_t obs_hi);
extern uint32_t leankey_base4_sum_u32(uint32_t word);
extern uint32_t leankey_wots_sum64_check(uint32_t w0, uint32_t w1, uint32_t w2, uint32_t w3, uint32_t target_swn);

/* Note: Baochip-1x's VexRiscv omits optional Zicntr `mcycle` CSR (raises illegal-insn);
 * measure hardware wait iterations directly instead of `csrr mcycle`. */

static void put_hex_byte(uint8_t b) {
    static const char hex[17] = "0123456789abcdef";
    uint8_t out[2] = { (uint8_t)hex[(b >> 4) & 0xFu], (uint8_t)hex[b & 0xFu] };
    usb_cdc_write(out, 2u);
}

static void put_hex_u32(uint32_t v) {
    put_hex_byte((uint8_t)((v >> 24) & 0xFFu));
    put_hex_byte((uint8_t)((v >> 16) & 0xFFu));
    put_hex_byte((uint8_t)((v >> 8) & 0xFFu));
    put_hex_byte((uint8_t)(v & 0xFFu));
}

static void put_dec_u32(uint32_t v) {
    char buf[12];
    int i = 0;
    if (v == 0u) {
        usb_cdc_puts("0");
        return;
    }
    while (v > 0u && i < 11) {
        buf[i++] = (char)('0' + (v % 10u));
        v /= 10u;
    }
    while (i > 0) {
        uint8_t c = (uint8_t)buf[--i];
        usb_cdc_write(&c, 1u);
    }
}

static int str_eq(const char *a, const char *b) {
    size_t i = 0u;
    while (a[i] != '\0' && b[i] != '\0') {
        if (a[i] != b[i]) return 0;
        i++;
    }
    return a[i] == b[i];
}

int bao1x_keccak_f1600_hw(const uint32_t state_in[50], uint32_t state_out[50], uint32_t opt3_swap, uint32_t *cycles_out) {
    for (uint32_t i = 0; i < 50u; i++) {
        HW_SEG_MSG_MEM[i] = state_in[i];
    }

    HW_COMBOHASH_BASE[CH_SFR_SEGPTR_MSG]  = 0u;
    HW_COMBOHASH_BASE[CH_SFR_SEGPTR_HOUT] = 0u;
    HW_COMBOHASH_BASE[CH_SFR_OPT1]        = 0u;
    HW_COMBOHASH_BASE[CH_SFR_OPT2]        = OPT2_IFSTART;
    HW_COMBOHASH_BASE[CH_SFR_OPT3]        = opt3_swap;
    HW_COMBOHASH_BASE[CH_SFR_CRFUNC]      = HF_SHA3;
    HW_COMBOHASH_BASE[CH_SFR_FR]          = 0x7fu;

    uint32_t poll_iters = 0u;
    HW_COMBOHASH_BASE[CH_SFR_AR]          = 0x5au;

    uint32_t guard = 2000000u;
    while ((HW_COMBOHASH_BASE[CH_SFR_FR] & 1u) == 0u) {
        poll_iters++;
        if (--guard == 0u) {
            return 1;
        }
    }
    HW_COMBOHASH_BASE[CH_SFR_FR] = 1u;

    if (cycles_out) {
        *cycles_out = poll_iters;
    }
    for (uint32_t i = 0; i < 50u; i++) {
        state_out[i] = HW_SEG_HOUT_MEM[i];
    }
    return 0;
}

static void run_keccak_zero_diag(uint32_t opt3_swap) {
    uint32_t z[50], out[50];
    for (uint32_t i = 0; i < 50u; i++) {
        z[i] = 0u;
        out[i] = 0u;
    }
    uint32_t cyc = 0u;
    int rc = bao1x_keccak_f1600_hw(z, out, opt3_swap, &cyc);
    if (rc != 0) {
        usb_cdc_puts("ERR combohash timeout\r\n");
        return;
    }
    uint32_t ok_le = leankey_verify_keccak_zero_lane0(out[0], out[1]);
    uint32_t ok_hi_lo = leankey_verify_keccak_zero_lane0(out[1], out[0]);

    usb_cdc_puts("keccak_f1600(0) opt3=0x");
    put_hex_byte((uint8_t)opt3_swap);
    usb_cdc_puts(" cycles=");
    put_dec_u32(cyc);
    usb_cdc_puts(" lean_le=");
    put_dec_u32(ok_le);
    usb_cdc_puts(" lean_hilo=");
    put_dec_u32(ok_hi_lo);
    usb_cdc_puts("\r\nwords[0..7]=");
    for (uint32_t i = 0; i < 8u; i++) {
        put_hex_u32(out[i]);
        if (i + 1u < 8u) usb_cdc_puts(" ");
    }
    usb_cdc_puts("\r\n");
}

/* Benchmark WOTS+C grinding throughput on silicon combohash + Lean 4 sum check */
static void run_wots_grind_bench(void) {
    uint32_t msg[50], out[50];
    for (uint32_t i = 0; i < 50u; i++) {
        msg[i] = 0x4C45414Eu ^ (i * 0x9E3779B9u);
    }
    uint32_t ctr = 0u;
    uint32_t matched = 0u;
    uint32_t total_polls = 0u;
    for (; ctr < 4096u; ctr++) {
        uint32_t p = 0u;
        msg[16] = ctr; /* Counter word inside final Keccak block */
        if (bao1x_keccak_f1600_hw(msg, out, 0u, &p) != 0) {
            usb_cdc_puts("ERR combohash timeout in grind\r\n");
            return;
        }
        total_polls += p;
        if (leankey_wots_sum64_check(out[0], out[1], out[2], out[3], 128u) == 1u) {
            matched = 1u;
            break;
        }
    }
    usb_cdc_puts("wots_grind swn=128 found=");
    put_dec_u32(matched);
    usb_cdc_puts(" counter=");
    put_dec_u32(ctr);
    usb_cdc_puts(" hw_polls=");
    put_dec_u32(total_polls);
    usb_cdc_puts(" digest128=");
    put_hex_u32(out[0]);
    put_hex_u32(out[1]);
    put_hex_u32(out[2]);
    put_hex_u32(out[3]);
    usb_cdc_puts("\r\n");
}

static void handle_cmd(const char *cmd) {
    if (cmd[0] == '\0') {
        return;
    }
    if (str_eq(cmd, "ping")) {
        usb_cdc_puts("PONG LeanKey v0.1.0 (Baochip-1x RV32IMAC + Lean 4 + Keccak-f[1600] SCE)\r\n");
    } else if (str_eq(cmd, "keccak-zero")) {
        run_keccak_zero_diag(0x00u);
        run_keccak_zero_diag(0x30u); /* seg_msg | seg_hout endian swap */
        run_keccak_zero_diag(0xB0u); /* seg_msg | seg_hout | seg_result */
    } else if (str_eq(cmd, "wots-bench")) {
        run_wots_grind_bench();
    } else if (str_eq(cmd, "button")) {
        usb_cdc_puts("pc13_pressed=");
        put_dec_u32((uint32_t)dabao_button_pressed());
        usb_cdc_puts("\r\n");
    } else if (str_eq(cmd, "boot1") || str_eq(cmd, "reboot")) {
        usb_cdc_puts("Rebooting into boot1...\r\n");
        for (uint32_t i = 0; i < 50000u; i++) {
            usb_cdc_poll();
        }
        dabao_reboot_to_boot1();
    } else {
        usb_cdc_puts("Commands: ping | keccak-zero | wots-bench | button | boot1\r\n");
    }
}

void leankey_hw_entry(void) {
    usb_cdc_init();

    /* Fail-safe enumeration watchdog: if USB doesn't reach Configured within
     * ~15 seconds on boot, automatically reboot cleanly back to boot1! */
    uint32_t enum_guard = 15000000u;
    while (!usb_cdc_is_configured()) {
        usb_cdc_poll();
        if (--enum_guard == 0u) {
            dabao_reboot_to_boot1();
        }
    }

    char line[128];
    size_t len = 0u;
    for (;;) {
        usb_cdc_poll();
        int ch = usb_cdc_getc();
        if (ch < 0) {
            continue;
        }
        if (ch == '\r' || ch == '\n') {
            line[len] = '\0';
            if (len > 0u) {
                handle_cmd(line);
                len = 0u;
            }
        } else if (ch >= 0x20 && ch <= 0x7E && len + 1u < sizeof(line)) {
            line[len++] = (char)ch;
        }
    }
}
