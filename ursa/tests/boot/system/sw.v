// The same CPU with a data cache and the memory alone, for software.  A store at 0x1000_0000 is the end.
module sw(input wire clk, input wire reset,
  output wire i_req, input wire i_ack, output wire [28:0] i_adr, input wire [63:0] i_dat, output wire [2:0] i_cti,
  output wire d_req, input wire d_ack, output wire d_we, output wire [28:0] d_adr, input wire [63:0] d_rdat, output wire [63:0] d_wdat, output wire [7:0] d_sel, output wire [2:0] d_cti,
  output wire fin, output wire [63:0] fin_val);
  wire icyc, istb, dcyc, dstb, cyc, stb, we; assign i_req = icyc && istb; assign d_req = dcyc && dstb; assign fin = cyc && stb && we;
  VexiiRiscv cpu(.PrivilegedPlugin_logic_rdtime(64'd0), .PrivilegedPlugin_logic_harts_0_int_m_timer(1'b0), .PrivilegedPlugin_logic_harts_0_int_m_software(1'b0), .PrivilegedPlugin_logic_harts_0_int_m_external(1'b0),
    .FetchL1WishbonePlugin_logic_bus_CYC(icyc), .FetchL1WishbonePlugin_logic_bus_STB(istb), .FetchL1WishbonePlugin_logic_bus_ACK(i_ack), .FetchL1WishbonePlugin_logic_bus_WE(), .FetchL1WishbonePlugin_logic_bus_ADR(i_adr),
    .FetchL1WishbonePlugin_logic_bus_DAT_MISO(i_dat), .FetchL1WishbonePlugin_logic_bus_DAT_MOSI(), .FetchL1WishbonePlugin_logic_bus_SEL(), .FetchL1WishbonePlugin_logic_bus_ERR(1'b0), .FetchL1WishbonePlugin_logic_bus_CTI(i_cti), .FetchL1WishbonePlugin_logic_bus_BTE(),
    .LsuL1WishbonePlugin_logic_bus_CYC(dcyc), .LsuL1WishbonePlugin_logic_bus_STB(dstb), .LsuL1WishbonePlugin_logic_bus_ACK(d_ack), .LsuL1WishbonePlugin_logic_bus_WE(d_we), .LsuL1WishbonePlugin_logic_bus_ADR(d_adr),
    .LsuL1WishbonePlugin_logic_bus_DAT_MISO(d_rdat), .LsuL1WishbonePlugin_logic_bus_DAT_MOSI(d_wdat), .LsuL1WishbonePlugin_logic_bus_SEL(d_sel), .LsuL1WishbonePlugin_logic_bus_ERR(1'b0), .LsuL1WishbonePlugin_logic_bus_CTI(d_cti), .LsuL1WishbonePlugin_logic_bus_BTE(),
    .LsuCachelessWishbonePlugin_logic_bridge_down_CYC(cyc), .LsuCachelessWishbonePlugin_logic_bridge_down_STB(stb), .LsuCachelessWishbonePlugin_logic_bridge_down_ACK(cyc && stb), .LsuCachelessWishbonePlugin_logic_bridge_down_WE(we),
    .LsuCachelessWishbonePlugin_logic_bridge_down_ADR(), .LsuCachelessWishbonePlugin_logic_bridge_down_DAT_MISO(64'd0), .LsuCachelessWishbonePlugin_logic_bridge_down_DAT_MOSI(fin_val), .LsuCachelessWishbonePlugin_logic_bridge_down_SEL(),
    .LsuCachelessWishbonePlugin_logic_bridge_down_ERR(1'b0), .LsuCachelessWishbonePlugin_logic_bridge_down_CTI(), .LsuCachelessWishbonePlugin_logic_bridge_down_BTE(), .clk(clk), .reset(reset));
endmodule
