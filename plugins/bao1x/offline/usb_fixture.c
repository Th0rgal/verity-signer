#include "../hal/usb_cdc.c"

void fixture_release(void) {
    dabao_pc13_se0_assert();
    dabao_pc13_se0_release_to_button();
}

int fixture_enable(void) {
    return ep_enable(3u, DIR_SEND, 512u, 2u);
}

void fixture_bootstrap(void) {
    ep0_queue_status(1u, 0u, DIR_SEND);
    g_initial_status = g_ep0_status;
    g_ep0_status = 0u;
}

void fixture_init(void) {
    g_configured = 1u;
    g_evt_ccs = 1u;
    g_evt_dq = (volatile trb_t *)(CRG_UDC_MEMBASE + OFF_EVENTRING);
    g_evt_last = g_evt_dq + CRG_EVENT_RING_SIZE - 1u;
    ep_ring_t *ep = &g_eps[0];
    ep->first_trb = (trb_t *)(CRG_UDC_MEMBASE + OFF_EP0_TR);
    ep->last_trb = ep->first_trb + CRG_EP0_TD_RING_SIZE - 1u;
    ep->enq_pt = ep->first_trb;
    ep->pcs = 1u;
    ring_setup_link(ep->last_trb, ep->first_trb);
    ep = &g_eps[pei_of(3u, DIR_SEND)];
    ep->first_trb = (trb_t *)(CRG_UDC_MEMBASE + OFF_EP_TR + 4u * CRG_TD_RING_SIZE * sizeof(trb_t));
    ep->last_trb = ep->first_trb + CRG_TD_RING_SIZE - 1u;
    ep->enq_pt = ep->first_trb;
    ep->pcs = 1u;
    ring_setup_link(ep->last_trb, ep->first_trb);
    ep = &g_eps[pei_of(3u, DIR_RECV)];
    ep->first_trb = (trb_t *)(CRG_UDC_MEMBASE + OFF_EP_TR + 5u * CRG_TD_RING_SIZE * sizeof(trb_t));
    ep->last_trb = ep->first_trb + CRG_TD_RING_SIZE - 1u;
    ep->enq_pt = ep->first_trb;
    ep->pcs = 1u;
    ring_setup_link(ep->last_trb, ep->first_trb);
    ep_bulk_xfer(3u, DIR_RECV, cdc_rx_dma_buf(), CRG_UDC_APP_BUF_LEN);
}
