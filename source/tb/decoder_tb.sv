/*
    Filename: decoder_tb.sv
    Author: zlagpacan
    Description: Testbench for decoder module. 
    Spec: LOROF/spec/design/decoder.md
*/

`timescale 1ns/100ps

`include "corep.vh"
`include "instrp.vh"
`include "fpp.vh"

module decoder_tb #(
) ();

    // ----------------------------------------------------------------
    // TB setup:

    // parameters
    parameter int unsigned PERIOD = 10;

    // TB signals:
    logic CLK = 1'b1, nRST;
    string test_case;
    string sub_test_case;
    int test_num = 0;
    int num_errors = 0;
    logic tb_error = 1'b0;

    // clock gen
    always begin #(PERIOD/2); CLK = ~CLK; end

    // ----------------------------------------------------------------
    // DUT signals:

    // environment info
	corep::exec_mode_t tb_env_exec_mode;
	logic tb_env_trap_sfence;
	logic tb_env_trap_wfi;
	logic tb_env_trap_sret;
	logic tb_env_menvconfig_FIOM;
	logic tb_env_senvconfig_FIOM;

    // instr info
	corep::fetch4B_t tb_fetch4B;
	logic tb_btb_hit;
	logic tb_redirect_taken;
	logic tb_mid_instr_redirect;

    // FU select
	logic DUT_is_alu_reg, expected_is_alu_reg;
	logic DUT_is_alu_imm, expected_is_alu_imm;
	logic DUT_is_bru, expected_is_bru;
	logic DUT_is_mdu, expected_is_mdu;
	logic DUT_is_fpu, expected_is_fpu;
	logic DUT_is_ldu, expected_is_ldu;
	logic DUT_is_store, expected_is_store;
	logic DUT_is_amo, expected_is_amo;
	logic DUT_is_fence, expected_is_fence;
	logic DUT_is_sysu, expected_is_sysu;
	logic DUT_is_illegal_instr, expected_is_illegal_instr;

    // op
	logic [3:0] DUT_op, expected_op;
	logic DUT_dest_write, expected_dest_write;
	logic DUT_has_freg, expected_has_freg;
	logic DUT_trigger_wfr, expected_trigger_wfr;
	logic DUT_strong_want_checkpoint, expected_strong_want_checkpoint;
	logic DUT_weak_want_checkpoint, expected_weak_want_checkpoint;

    // A operand
	corep::ar6_t DUT_A_ar6, expected_A_ar6;
	logic DUT_A_unneeded, expected_A_unneeded;
	logic DUT_A_is_zero, expected_A_is_zero;
	logic DUT_A_is_ret_ra, expected_A_is_ret_ra;

    // B operand
	corep::ar6_t DUT_B_ar6, expected_B_ar6;
	logic DUT_B_unneeded, expected_B_unneeded;
	logic DUT_B_is_zero, expected_B_is_zero;

    // C operand
	corep::ar5_t DUT_C_ar5, expected_C_ar5;

    // dest operand
	corep::ar6_t DUT_dest_ar6, expected_dest_ar6;
	logic DUT_dest_is_zero, expected_dest_is_zero;
	logic DUT_dest_is_link_ra, expected_dest_is_link_ra;

    // imm
	logic [19:0] DUT_imm20, expected_imm20;

    // ordering
	logic DUT_amo_is_double, expected_amo_is_double;
	logic DUT_mem_aq, expected_mem_aq;
	logic DUT_io_aq, expected_io_aq;
	logic DUT_mem_rl, expected_mem_rl;
	logic DUT_io_rl, expected_io_rl;

    // yielding
	logic DUT_instr_yield, expected_instr_yield;
	logic DUT_restart_valid, expected_restart_valid;
	logic [1:0] DUT_restart_pc38_offset, expected_restart_pc38_offset;

    // ----------------------------------------------------------------
    // DUT instantiation:

	decoder #(
	) DUT (

	    // environment info
		.env_exec_mode(tb_env_exec_mode),
		.env_trap_sfence(tb_env_trap_sfence),
		.env_trap_wfi(tb_env_trap_wfi),
		.env_trap_sret(tb_env_trap_sret),
		.env_menvconfig_FIOM(tb_env_menvconfig_FIOM),
		.env_senvconfig_FIOM(tb_env_senvconfig_FIOM),

	    // instr info
		.fetch4B(tb_fetch4B),
		.btb_hit(tb_btb_hit),
		.redirect_taken(tb_redirect_taken),
		.mid_instr_redirect(tb_mid_instr_redirect),

	    // FU select
		.is_alu_reg(DUT_is_alu_reg),
		.is_alu_imm(DUT_is_alu_imm),
		.is_bru(DUT_is_bru),
		.is_mdu(DUT_is_mdu),
		.is_fpu(DUT_is_fpu),
		.is_ldu(DUT_is_ldu),
		.is_store(DUT_is_store),
		.is_amo(DUT_is_amo),
		.is_fence(DUT_is_fence),
		.is_sysu(DUT_is_sysu),
		.is_illegal_instr(DUT_is_illegal_instr),

	    // op
		.op(DUT_op),
		.dest_write(DUT_dest_write),
		.has_freg(DUT_has_freg),
		.trigger_wfr(DUT_trigger_wfr),
		.strong_want_checkpoint(DUT_strong_want_checkpoint),
		.weak_want_checkpoint(DUT_weak_want_checkpoint),

	    // A operand
		.A_ar6(DUT_A_ar6),
		.A_unneeded(DUT_A_unneeded),
		.A_is_zero(DUT_A_is_zero),
		.A_is_ret_ra(DUT_A_is_ret_ra),

	    // B operand
		.B_ar6(DUT_B_ar6),
		.B_unneeded(DUT_B_unneeded),
		.B_is_zero(DUT_B_is_zero),

	    // C operand
		.C_ar5(DUT_C_ar5),

	    // dest operand
		.dest_ar6(DUT_dest_ar6),
		.dest_is_zero(DUT_dest_is_zero),
		.dest_is_link_ra(DUT_dest_is_link_ra),

	    // imm
		.imm20(DUT_imm20),

	    // ordering
		.amo_is_double(DUT_amo_is_double),
		.mem_aq(DUT_mem_aq),
		.io_aq(DUT_io_aq),
		.mem_rl(DUT_mem_rl),
		.io_rl(DUT_io_rl),

	    // yielding
		.instr_yield(DUT_instr_yield),
		.restart_valid(DUT_restart_valid),
		.restart_pc38_offset(DUT_restart_pc38_offset)
	);

    // ----------------------------------------------------------------
    // tasks:

    task check_outputs();
    begin
		if (expected_is_alu_reg !== DUT_is_alu_reg) begin
			$display("TB ERROR: expected_is_alu_reg (%0d'h%h) != DUT_is_alu_reg (%0d'h%h)",
				$bits(expected_is_alu_reg), expected_is_alu_reg,
				$bits(DUT_is_alu_reg), DUT_is_alu_reg);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_alu_imm !== DUT_is_alu_imm) begin
			$display("TB ERROR: expected_is_alu_imm (%0d'h%h) != DUT_is_alu_imm (%0d'h%h)",
				$bits(expected_is_alu_imm), expected_is_alu_imm,
				$bits(DUT_is_alu_imm), DUT_is_alu_imm);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_bru !== DUT_is_bru) begin
			$display("TB ERROR: expected_is_bru (%0d'h%h) != DUT_is_bru (%0d'h%h)",
				$bits(expected_is_bru), expected_is_bru,
				$bits(DUT_is_bru), DUT_is_bru);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_mdu !== DUT_is_mdu) begin
			$display("TB ERROR: expected_is_mdu (%0d'h%h) != DUT_is_mdu (%0d'h%h)",
				$bits(expected_is_mdu), expected_is_mdu,
				$bits(DUT_is_mdu), DUT_is_mdu);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_fpu !== DUT_is_fpu) begin
			$display("TB ERROR: expected_is_fpu (%0d'h%h) != DUT_is_fpu (%0d'h%h)",
				$bits(expected_is_fpu), expected_is_fpu,
				$bits(DUT_is_fpu), DUT_is_fpu);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_ldu !== DUT_is_ldu) begin
			$display("TB ERROR: expected_is_ldu (%0d'h%h) != DUT_is_ldu (%0d'h%h)",
				$bits(expected_is_ldu), expected_is_ldu,
				$bits(DUT_is_ldu), DUT_is_ldu);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_store !== DUT_is_store) begin
			$display("TB ERROR: expected_is_store (%0d'h%h) != DUT_is_store (%0d'h%h)",
				$bits(expected_is_store), expected_is_store,
				$bits(DUT_is_store), DUT_is_store);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_amo !== DUT_is_amo) begin
			$display("TB ERROR: expected_is_amo (%0d'h%h) != DUT_is_amo (%0d'h%h)",
				$bits(expected_is_amo), expected_is_amo,
				$bits(DUT_is_amo), DUT_is_amo);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_fence !== DUT_is_fence) begin
			$display("TB ERROR: expected_is_fence (%0d'h%h) != DUT_is_fence (%0d'h%h)",
				$bits(expected_is_fence), expected_is_fence,
				$bits(DUT_is_fence), DUT_is_fence);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_sysu !== DUT_is_sysu) begin
			$display("TB ERROR: expected_is_sysu (%0d'h%h) != DUT_is_sysu (%0d'h%h)",
				$bits(expected_is_sysu), expected_is_sysu,
				$bits(DUT_is_sysu), DUT_is_sysu);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_is_illegal_instr !== DUT_is_illegal_instr) begin
			$display("TB ERROR: expected_is_illegal_instr (%0d'h%h) != DUT_is_illegal_instr (%0d'h%h)",
				$bits(expected_is_illegal_instr), expected_is_illegal_instr,
				$bits(DUT_is_illegal_instr), DUT_is_illegal_instr);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_op !== DUT_op) begin
			$display("TB ERROR: expected_op (%0d'h%h) != DUT_op (%0d'h%h)",
				$bits(expected_op), expected_op,
				$bits(DUT_op), DUT_op);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_dest_write !== DUT_dest_write) begin
			$display("TB ERROR: expected_dest_write (%0d'h%h) != DUT_dest_write (%0d'h%h)",
				$bits(expected_dest_write), expected_dest_write,
				$bits(DUT_dest_write), DUT_dest_write);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_has_freg !== DUT_has_freg) begin
			$display("TB ERROR: expected_has_freg (%0d'h%h) != DUT_has_freg (%0d'h%h)",
				$bits(expected_has_freg), expected_has_freg,
				$bits(DUT_has_freg), DUT_has_freg);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_trigger_wfr !== DUT_trigger_wfr) begin
			$display("TB ERROR: expected_trigger_wfr (%0d'h%h) != DUT_trigger_wfr (%0d'h%h)",
				$bits(expected_trigger_wfr), expected_trigger_wfr,
				$bits(DUT_trigger_wfr), DUT_trigger_wfr);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_strong_want_checkpoint !== DUT_strong_want_checkpoint) begin
			$display("TB ERROR: expected_strong_want_checkpoint (%0d'h%h) != DUT_strong_want_checkpoint (%0d'h%h)",
				$bits(expected_strong_want_checkpoint), expected_strong_want_checkpoint,
				$bits(DUT_strong_want_checkpoint), DUT_strong_want_checkpoint);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_weak_want_checkpoint !== DUT_weak_want_checkpoint) begin
			$display("TB ERROR: expected_weak_want_checkpoint (%0d'h%h) != DUT_weak_want_checkpoint (%0d'h%h)",
				$bits(expected_weak_want_checkpoint), expected_weak_want_checkpoint,
				$bits(DUT_weak_want_checkpoint), DUT_weak_want_checkpoint);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_A_ar6 !== DUT_A_ar6) begin
			$display("TB ERROR: expected_A_ar6 (%0d'h%h) != DUT_A_ar6 (%0d'h%h)",
				$bits(expected_A_ar6), expected_A_ar6,
				$bits(DUT_A_ar6), DUT_A_ar6);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_A_unneeded !== DUT_A_unneeded) begin
			$display("TB ERROR: expected_A_unneeded (%0d'h%h) != DUT_A_unneeded (%0d'h%h)",
				$bits(expected_A_unneeded), expected_A_unneeded,
				$bits(DUT_A_unneeded), DUT_A_unneeded);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_A_is_zero !== DUT_A_is_zero) begin
			$display("TB ERROR: expected_A_is_zero (%0d'h%h) != DUT_A_is_zero (%0d'h%h)",
				$bits(expected_A_is_zero), expected_A_is_zero,
				$bits(DUT_A_is_zero), DUT_A_is_zero);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_A_is_ret_ra !== DUT_A_is_ret_ra) begin
			$display("TB ERROR: expected_A_is_ret_ra (%0d'h%h) != DUT_A_is_ret_ra (%0d'h%h)",
				$bits(expected_A_is_ret_ra), expected_A_is_ret_ra,
				$bits(DUT_A_is_ret_ra), DUT_A_is_ret_ra);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_B_ar6 !== DUT_B_ar6) begin
			$display("TB ERROR: expected_B_ar6 (%0d'h%h) != DUT_B_ar6 (%0d'h%h)",
				$bits(expected_B_ar6), expected_B_ar6,
				$bits(DUT_B_ar6), DUT_B_ar6);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_B_unneeded !== DUT_B_unneeded) begin
			$display("TB ERROR: expected_B_unneeded (%0d'h%h) != DUT_B_unneeded (%0d'h%h)",
				$bits(expected_B_unneeded), expected_B_unneeded,
				$bits(DUT_B_unneeded), DUT_B_unneeded);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_B_is_zero !== DUT_B_is_zero) begin
			$display("TB ERROR: expected_B_is_zero (%0d'h%h) != DUT_B_is_zero (%0d'h%h)",
				$bits(expected_B_is_zero), expected_B_is_zero,
				$bits(DUT_B_is_zero), DUT_B_is_zero);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_C_ar5 !== DUT_C_ar5) begin
			$display("TB ERROR: expected_C_ar5 (%0d'h%h) != DUT_C_ar5 (%0d'h%h)",
				$bits(expected_C_ar5), expected_C_ar5,
				$bits(DUT_C_ar5), DUT_C_ar5);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_dest_ar6 !== DUT_dest_ar6) begin
			$display("TB ERROR: expected_dest_ar6 (%0d'h%h) != DUT_dest_ar6 (%0d'h%h)",
				$bits(expected_dest_ar6), expected_dest_ar6,
				$bits(DUT_dest_ar6), DUT_dest_ar6);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_dest_is_zero !== DUT_dest_is_zero) begin
			$display("TB ERROR: expected_dest_is_zero (%0d'h%h) != DUT_dest_is_zero (%0d'h%h)",
				$bits(expected_dest_is_zero), expected_dest_is_zero,
				$bits(DUT_dest_is_zero), DUT_dest_is_zero);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_dest_is_link_ra !== DUT_dest_is_link_ra) begin
			$display("TB ERROR: expected_dest_is_link_ra (%0d'h%h) != DUT_dest_is_link_ra (%0d'h%h)",
				$bits(expected_dest_is_link_ra), expected_dest_is_link_ra,
				$bits(DUT_dest_is_link_ra), DUT_dest_is_link_ra);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_imm20 !== DUT_imm20) begin
			$display("TB ERROR: expected_imm20 (%0d'h%h) != DUT_imm20 (%0d'h%h)",
				$bits(expected_imm20), expected_imm20,
				$bits(DUT_imm20), DUT_imm20);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_amo_is_double !== DUT_amo_is_double) begin
			$display("TB ERROR: expected_amo_is_double (%0d'h%h) != DUT_amo_is_double (%0d'h%h)",
				$bits(expected_amo_is_double), expected_amo_is_double,
				$bits(DUT_amo_is_double), DUT_amo_is_double);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_mem_aq !== DUT_mem_aq) begin
			$display("TB ERROR: expected_mem_aq (%0d'h%h) != DUT_mem_aq (%0d'h%h)",
				$bits(expected_mem_aq), expected_mem_aq,
				$bits(DUT_mem_aq), DUT_mem_aq);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_io_aq !== DUT_io_aq) begin
			$display("TB ERROR: expected_io_aq (%0d'h%h) != DUT_io_aq (%0d'h%h)",
				$bits(expected_io_aq), expected_io_aq,
				$bits(DUT_io_aq), DUT_io_aq);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_mem_rl !== DUT_mem_rl) begin
			$display("TB ERROR: expected_mem_rl (%0d'h%h) != DUT_mem_rl (%0d'h%h)",
				$bits(expected_mem_rl), expected_mem_rl,
				$bits(DUT_mem_rl), DUT_mem_rl);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_io_rl !== DUT_io_rl) begin
			$display("TB ERROR: expected_io_rl (%0d'h%h) != DUT_io_rl (%0d'h%h)",
				$bits(expected_io_rl), expected_io_rl,
				$bits(DUT_io_rl), DUT_io_rl);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_instr_yield !== DUT_instr_yield) begin
			$display("TB ERROR: expected_instr_yield (%0d'h%h) != DUT_instr_yield (%0d'h%h)",
				$bits(expected_instr_yield), expected_instr_yield,
				$bits(DUT_instr_yield), DUT_instr_yield);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_restart_valid !== DUT_restart_valid) begin
			$display("TB ERROR: expected_restart_valid (%0d'h%h) != DUT_restart_valid (%0d'h%h)",
				$bits(expected_restart_valid), expected_restart_valid,
				$bits(DUT_restart_valid), DUT_restart_valid);
			num_errors++;
			tb_error = 1'b1;
		end

		if (expected_restart_pc38_offset !== DUT_restart_pc38_offset) begin
			$display("TB ERROR: expected_restart_pc38_offset (%0d'h%h) != DUT_restart_pc38_offset (%0d'h%h)",
				$bits(expected_restart_pc38_offset), expected_restart_pc38_offset,
				$bits(DUT_restart_pc38_offset), DUT_restart_pc38_offset);
			num_errors++;
			tb_error = 1'b1;
		end

        #(PERIOD / 10);
        tb_error = 1'b0;
    end
    endtask

    // ----------------------------------------------------------------
    // initial block:

    initial begin

        // ------------------------------------------------------------
        // reset:
        test_case = "reset";
        $display("\ntest %0d: %s", test_num, test_case);
        test_num++;

        // inputs:
        sub_test_case = "assert reset";
        $display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b0;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = 32'h0000_0000;
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(posedge CLK); #(PERIOD/10);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00000;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

        // inputs:
        sub_test_case = "deassert reset";
        $display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = 32'h0000_0000;
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(posedge CLK); #(PERIOD/10);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00000;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

        // ------------------------------------------------------------
        // uncompressed instrs:
        test_case = "uncompressed instrs";
        $display("\ntest %0d: %s", test_num, test_case);
        test_num++;

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LUI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {20'h12345, 5'h01, 5'b01101, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_LUI;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h01};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h45123;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AUIPC (+ redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {20'h6789A, 5'h02, 5'b00101, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_AUIPC;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h13};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h18};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h9A678;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b1;
		expected_restart_pc38_offset = 2'b10;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "JAL";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {20'hBCDEF, 5'h03, 5'b11011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_JAL;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b1;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h17;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h03};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hEFBCD;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "JALR (+ redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h123, 5'h04, 3'b000, 5'h05, 5'b11001, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_JALR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b1;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h04};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h20123;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal JALR (+ redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h123, 5'h04, 3'b010, 5'h05, 5'b11001, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::BRU_JALR;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h22123;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "BEQ";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h45, 5'h06, 5'h07, 3'b000, 5'h06, 5'b11000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_BEQ;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b1;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h07};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h06};
		expected_B_unneeded = 1'b0;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h11;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h06};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h388A6;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "BEQ (+ redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h45, 5'h06, 5'h07, 3'b000, 5'h06, 5'b11000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_BEQ;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b1;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h07};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h06};
		expected_B_unneeded = 1'b0;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h11;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h06};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h388A6;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "BNE (+ mid instr redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h78, 5'h08, 5'h09, 3'b001, 5'h09, 5'b11000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_BNE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b1;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b0;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1E;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h49F09;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b0;
		expected_restart_valid = 1'b1;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal B* (+ mid instr redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'hAB, 5'h0A, 5'h0B, 3'b010, 5'h0C, 5'b11000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b0;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0A;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5A56C;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b0;
		expected_restart_valid = 1'b1;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "BLT (+ btb hit)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'hDE, 5'h0C, 5'h0D, 3'b100, 5'h0F, 5'b11000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_BLT;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b1;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0D};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0C};
		expected_B_unneeded = 1'b0;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h17;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6CBCF;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "BGE";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h01, 5'h0E, 5'h0F, 3'b101, 5'h12, 5'b11000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_BGE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b1;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0F};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0E};
		expected_B_unneeded = 1'b0;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h12};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7D032;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "BLTU (+ restart)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h34, 5'h10, 5'h11, 3'b110, 5'h15, 5'b11000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_BLTU;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b1;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h11};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h10};
		expected_B_unneeded = 1'b0;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0D;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h8E695;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "BGEU (+ btb hit)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h67, 5'h12, 5'h13, 3'b111, 5'h18, 5'b11000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_BGEU;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b1;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h13};
		expected_A_unneeded = 1'b0;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h12};
		expected_B_unneeded = 1'b0;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h19;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h18};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h9FCF8;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LB";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h012, 5'h14, 3'b000, 5'h15, 5'b00000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_B_S;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h14};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hA0012;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LH (+ btb hit)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h345, 5'h16, 3'b001, 5'h17, 5'b00000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_H_S;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h16};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h06;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h17};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hB1345;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LW (+ redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h678, 5'h18, 3'b010, 5'h19, 5'b00000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_W_S;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h18};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h18};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h19};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hC2678;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b1;
		expected_restart_pc38_offset = 2'b10;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LD (+ mid instr redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h9AB, 5'h1A, 3'b011, 5'h1B, 5'b00000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_D_U;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h13;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hD39AB;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b0;
		expected_restart_valid = 1'b1;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LBU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'hCDE, 5'h1C, 3'b100, 5'h1D, 5'b00000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_B_U;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h19;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hE4CDE;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LHU (+ btb hit)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'hF01, 5'h1E, 3'b101, 5'h1F, 5'b00000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_H_U;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1E;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hF5F01;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LWU (+ mid instr redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h234, 5'h00, 3'b110, 5'h01, 5'b00000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_W_U;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h14};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h01};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h06234;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b0;
		expected_restart_valid = 1'b1;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal L* (+ redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h567, 5'h02, 3'b111, 5'h03, 5'b00000, 2'b11};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0A;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h03};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h17567;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SB";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h89, 5'h04, 5'h05, 3'b000, 5'h0A, 5'b01000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_B;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h05};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h2812A;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SH";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'hBC, 5'h06, 5'h07, 3'b001, 5'h0D, 5'b01000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_H;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h07};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h06};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0F;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h3978D;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'hEF, 5'h08, 5'h09, 3'b010, 5'h10, 5'b01000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_W;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1B;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h10};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h4ADF0;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SD";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h12, 5'h0A, 5'h0B, 3'b011, 5'h13, 5'b01000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_D;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h13};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5B253;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal S*";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h45, 5'h0C, 5'h0D, 3'b100, 5'h16, 5'b01000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h11;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h16};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6C8B6;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "ADDI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h789, 5'h0E, 3'b000, 5'h0F, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0F;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h70789;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SLLI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {6'b000000, 6'hAB, 5'h10, 3'b001, 5'h11, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SLL;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h10};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h11};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h8102B;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SLLI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {6'b010000, 6'hCD, 5'h12, 3'b001, 5'h13, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h12};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h13};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h9140D;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SLTI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'hEF0, 5'h14, 3'b010, 5'h15, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SLT;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h14};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h10};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1D;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hA2EF0;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SLTIU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h123, 5'h16, 3'b011, 5'h17, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SLTU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h16};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h17};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hB3123;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "XORI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h456, 5'h18, 3'b100, 5'h19, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_XOR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h18};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h16};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h19};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hC4456;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRLI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {6'b000000, 6'h78, 5'h1A, 3'b101, 5'h1B, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRL;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h18};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hD5038;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRAI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {6'b010000, 6'h9A, 5'h1C, 3'b101, 5'h1D, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRA;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hE541A;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SR*I";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {6'b110000, 6'hBC, 5'h1E, 3'b101, 5'h1F, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hF5C3C;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "ORI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'hDEF, 5'h00, 3'b110, 5'h01, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_OR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1B;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h01};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h06DEF;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "ANDI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h012, 5'h02, 3'b111, 5'h03, 5'b00100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_AND;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h03};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h17012;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "ADDIW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h345, 5'h04, 3'b000, 5'h05, 5'b00110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADDW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h06;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h20345;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SLLIW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h67, 5'h06, 3'b001, 5'h07, 5'b00110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SLLW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h06};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h07};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h31007;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SLLIW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0011000, 5'h89, 5'h08, 3'b001, 5'h09, 5'b00110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h06;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h41309;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRLIW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'hAB, 5'h0A, 3'b101, 5'h0B, 5'b00110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRLW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5500B;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRAIW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'hCD, 5'h0C, 3'b101, 5'h0D, 5'b00110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRAW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6540D;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SR*IW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100001, 5'hEF, 5'h0E, 3'b101, 5'h0F, 5'b00110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7542F;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal ALU Imm W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h012, 5'h10, 3'b110, 5'h11, 5'b00110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h10};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h11};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h86012;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "ADD";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h12, 5'h13, 3'b000, 5'h14, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h13};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h14};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h98012;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SUB";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h15, 5'h16, 3'b000, 5'h17, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SUB;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h16};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h15};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h17};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hB0415;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal ADD/SUB";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100001, 5'h18, 5'h19, 3'b000, 5'h1A, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h19};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h18};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hC8438;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SLL";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h1B, 5'h1C, 3'b001, 5'h1D, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SLL;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hE101B;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SLL";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h1E, 5'h1F, 3'b001, 5'h00, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hF941E;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SLT";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h01, 5'h02, 3'b010, 5'h03, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SLT;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h03};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h12001;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SLT";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1011111, 5'h04, 5'h05, 3'b010, 5'h06, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h05};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h17;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h06};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h2ABE4;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SLTU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h07, 5'h08, 3'b011, 5'h09, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SLTU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h43007;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SLTU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'h0A, 5'h0B, 3'b011, 5'h0C, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5B10A;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "XOR";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h0D, 5'h0E, 3'b100, 5'h0F, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_XOR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7400D;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal XOR";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1000000, 5'h10, 5'h11, 3'b100, 5'h12, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h11};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h10};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h10;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h12};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h8C810;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRL";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h13, 5'h14, 3'b101, 5'h15, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRL;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h14};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h13};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hA5013;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRA";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h16, 5'h17, 3'b101, 5'h18, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRA;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h17};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h16};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h18};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hBD416;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SR*";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100010, 5'h19, 5'h1A, 3'b101, 5'h1B, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h19};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hD5459;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "OR";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h1C, 5'h1D, 3'b110, 5'h1E, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_OR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hEE01C;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal OR";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000011, 5'h1F, 5'h00, 3'b110, 5'h01, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h01};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h0607F;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AND";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h02, 5'h03, 3'b111, 5'h04, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_AND;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h1F002;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal AND";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010000, 5'h05, 5'h06, 3'b111, 5'h07, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h06};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h07};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h37205;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "ADDW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h08, 5'h09, 3'b000, 5'h0A, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADDW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h48008;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SUBW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h0B, 5'h0C, 3'b000, 5'h0D, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SUBW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6040B;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal ADD/SUB W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000010, 5'h0E, 5'h0F, 3'b000, 5'h10, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h10};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7804E;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SLLW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h11, 5'h12, 3'b001, 5'h13, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SLLW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h12};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h11};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h13};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h91011;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SLLW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h14, 5'h15, 3'b001, 5'h16, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h15};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h14};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h16};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hA9414;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRLW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h17, 5'h18, 3'b101, 5'h19, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRLW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h18};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h17};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h19};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hC5017;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRAW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h1A, 5'h1B, 3'b101, 5'h1C, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRAW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hDD41A;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SR*W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0101000, 5'h1D, 5'h1E, 3'b101, 5'h1F, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0A;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hF551D;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal ALU Reg W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h00, 5'h01, 3'b010, 5'h02, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h0A000;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE iw, or; M";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {4'b0000, 4'b1001, 4'b0110, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h16};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h01;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18096;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE or, iw; S, sFIOM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b1;
	    // instr info
		tb_fetch4B = {4'b0000, 4'b0110, 4'b1001, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18069;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE or, iw; U, sFIOM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b1;
	    // instr info
		tb_fetch4B = {4'b0000, 4'b0110, 4'b1001, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18069;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE or, iw; U, mFIOM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b1;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {4'b0000, 4'b0110, 4'b1001, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18069;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE or, iw; S, mFIOM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b1;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {4'b0000, 4'b0110, 4'b1001, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18069;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE or, iw; M, mFIOM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b1;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {4'b0000, 4'b0110, 4'b1001, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18069;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE.TSO; M, mFIOM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b1;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {4'b1000, 4'b0011, 4'b0011, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h13};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h10;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18833;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE.TSO; S, mFIOM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b1;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {4'b1000, 4'b0011, 4'b0011, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h13};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h10;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18833;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FENCE";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b1;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {4'b0001, 4'b0011, 4'b0011, 5'h03, 3'b000, 5'h04, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h13};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h18133;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "ECALL; U";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'b00000, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00000;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal ECALL";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'b00000, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00020;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "EBREAK; S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'b00001, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00001;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal EBREAK";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'b00001, 5'h01, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h08001;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal ECALL/EBREAK";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'b10000, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h10};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00010;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FENCE.I";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h012, 5'h05, 3'b001, 5'h06, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::FENCE_I;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h05};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h06};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h29012;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FENCE*";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h012, 5'h05, 3'b010, 5'h06, 5'b00011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h05};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h06};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h2a012;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "MRET; M";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0011000, 5'b00010, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h06;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00302;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "MRET; S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0011000, 5'b00010, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h06;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00302;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "MRET; U";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0011000, 5'b00010, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h06;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00302;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal MRET; M";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0011001, 5'b00010, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h06;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00322;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "WFI; M";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00101, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00105;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "WFI; S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00101, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00105;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "WFI; S, trap_wfi";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b1;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00101, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00105;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "WFI; U";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00101, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00105;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal WFI; M";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00101, 5'h00, 3'b100, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h04105;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRET; M";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00010, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00102;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRET; S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00010, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00102;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRET; S, trap_sret";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b1;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00010, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00102;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SRET; U";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00010, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00102;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SRET; S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00010, 5'h00, 3'b000, 5'h10, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h10};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00102;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal WFI/SRET; M";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'b00011, 5'h00, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::SYSU_MISC;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00103;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SFENCE.VMA; M";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_M;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001001, 5'h07, 5'h08, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SFENCE_VMA;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h40127;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SFENCE.VMA; S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001001, 5'h07, 5'h08, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b1;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SFENCE_VMA;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h40127;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SFENCE.VMA; S, trap_sfence";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b1;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001001, 5'h07, 5'h08, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h40127;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SFENCE.VMA; U";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001001, 5'h07, 5'h08, 3'b000, 5'h00, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h40127;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal SFENCE.VMA; S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_S;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001001, 5'h07, 5'h08, 3'b000, 5'h09, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h40127;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "CSRRW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h123, 5'h0A, 3'b001, 5'h0B, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_CSRRW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h51123;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "CSRRS";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h456, 5'h0C, 3'b010, 5'h0D, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_CSRRS;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h16};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h62456;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "CSRRC";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h789, 5'h0E, 3'b011, 5'h0F, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_CSRRC;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0F;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h73789;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal CSR";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'hABC, 5'h10, 3'b100, 5'h11, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h10};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h15;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h11};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h84abc;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "CSRRWI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'hDEF, 5'h12, 3'b101, 5'h13, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_CSRRWI;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h12};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1B;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h13};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h95def;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "CSRRSI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h012, 5'h14, 3'b110, 5'h15, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_CSRRSI;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h14};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'ha6012;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "CSRRCI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h345, 5'h16, 3'b111, 5'h17, 5'b11100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b1;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::SYSU_CSRRCI;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h16};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h06;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h17};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hb7345;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "MUL";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h18, 5'h19, 3'b000, 5'h1A, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_MUL;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h19};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h18};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hc8038;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "MULH";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h1B, 5'h1C, 3'b001, 5'h1D, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_MULH;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'he103b;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "MULHSU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h1E, 5'h1F, 3'b010, 5'h00, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_MULHSU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hfa03e;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "MULHU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h01, 5'h02, 3'b011, 5'h03, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_MULHU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h03};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h13021;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "DIV";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h04, 5'h05, 3'b100, 5'h06, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_DIV;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h05};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h06};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h2c024;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "DIVU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h07, 5'h08, 3'b101, 5'h09, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_DIVU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h45027;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "REM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h0A, 5'h0B, 3'b110, 5'h0C, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_REM;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5e02a;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "REMU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h0D, 5'h0E, 3'b111, 5'h0F, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_REMU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7702d;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal Reg-Reg D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000010, 5'h10, 5'h11, 3'b111, 5'h12, 5'b01100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h11};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h10};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h12};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h8f050;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "MULW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h13, 5'h14, 3'b000, 5'h15, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_MULW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h14};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h13};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'ha0033;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal MDU W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h16, 5'h17, 3'b010, 5'h18, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h17};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h16};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h18};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hba036;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "DIVW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h19, 5'h1A, 3'b100, 5'h1B, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_DIVW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h19};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hd4039;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "DIVUW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h1C, 5'h1D, 3'b101, 5'h1E, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_DIVUW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hed03c;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "REMW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h1F, 5'h00, 3'b110, 5'h01, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_REMW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h01};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h0603f;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "REMUW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h02, 5'h03, 3'b111, 5'h04, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b1;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::MDU_REMUW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h1f022;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal Reg-Reg W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100001, 5'h05, 5'h06, 3'b000, 5'h07, 5'b01110, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h06};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h07};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h30425;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LR.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00010, 1'b0, 1'b0, 5'h00, 5'h08, 3'b010, 5'h09, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_LR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h42100;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SC.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00011, 1'b0, 1'b1, 5'h0A, 5'h0B, 3'b010, 5'h0C, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_SC;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h03;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5a1aa;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOSWAP.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00001, 1'b1, 1'b0, 5'h0D, 5'h0E, 3'b010, 5'h0F, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_SWAP;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h01;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h720cd;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOADD.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00000, 1'b1, 1'b1, 5'h10, 5'h11, 3'b010, 5'h12, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h11};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h10};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h12};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h8a070;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOXOR.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00100, 1'b0, 1'b0, 5'h13, 5'h14, 3'b010, 5'h15, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_XOR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h14};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h13};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'ha2213;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOAND.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b01100, 1'b0, 1'b1, 5'h16, 5'h17, 3'b010, 5'h18, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_AND;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h17};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h16};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h18};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hba636;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOOR.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b01000, 1'b1, 1'b0, 5'h19, 5'h1A, 3'b010, 5'h1B, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_OR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h19};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hd2459;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOMIN.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b10000, 1'b1, 1'b1, 5'h1C, 5'h1D, 3'b010, 5'h1E, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_MIN;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h10;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hea87c;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOMAX.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b10100, 1'b0, 1'b0, 5'h1F, 5'h00, 3'b010, 5'h01, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_MAX;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h01};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h02a1f;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOMINU.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b11000, 1'b0, 1'b1, 5'h02, 5'h03, 3'b010, 5'h04, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_MINU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h1ac22;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOMAXU.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b11100, 1'b1, 1'b0, 5'h05, 5'h06, 3'b010, 5'h07, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_MAXU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h06};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h05};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h07};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h32e45;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "LR.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00010, 1'b1, 1'b1, 5'h08, 5'h09, 3'b011, 5'h0A, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_LR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h4b168;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "SC.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00011, 1'b0, 1'b0, 5'h0B, 5'h0C, 3'b011, 5'h0D, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_SC;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h03;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6318b;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOSWAP.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00001, 1'b0, 1'b1, 5'h0E, 5'h0F, 3'b011, 5'h10, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_SWAP;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h01;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h10};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7b0ae;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOADD.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00000, 1'b1, 1'b0, 5'h11, 5'h12, 3'b011, 5'h13, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h12};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h11};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h13};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h93051;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOXOR.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00100, 1'b1, 1'b1, 5'h14, 5'h15, 3'b011, 5'h16, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_XOR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h15};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h14};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h16};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hab274;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOAND.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b01100, 1'b0, 1'b0, 5'h17, 5'h18, 3'b011, 5'h19, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_AND;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h18};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h17};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h19};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hc3617;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOOR.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b01000, 1'b0, 1'b1, 5'h1A, 5'h1B, 3'b011, 5'h1C, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_OR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hdb43a;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOMIN.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b10000, 1'b1, 1'b0, 5'h1D, 5'h1E, 3'b011, 5'h1F, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_MIN;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h10;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hf385d;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOMAX.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b10100, 1'b1, 1'b1, 5'h00, 5'h01, 3'b011, 5'h02, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_MAX;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h0ba60;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOMINU.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b11000, 1'b0, 1'b0, 5'h03, 5'h04, 3'b011, 5'h05, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_MINU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h23c03;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "AMOMAXU.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b11100, 1'b0, 1'b1, 5'h06, 5'h07, 3'b011, 5'h08, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b1;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::AMO_MAXU;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h07};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h06};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h3be26;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal AMO funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b00000, 1'b1, 1'b0, 5'h09, 5'h0A, 3'b000, 5'h0B, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h50049;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal AMO funct5";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'b11111, 1'b1, 1'b1, 5'h0C, 5'h0D, 3'b011, 5'h0E, 5'b01011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1F;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6bfec;
	    // ordering
		expected_amo_is_double = 1'b1;
		expected_mem_aq = 1'b1;
		expected_io_aq = 1'b1;
		expected_mem_rl = 1'b1;
		expected_io_rl = 1'b1;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FLW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h123, 5'h0F, 3'b010, 5'h10, 5'b00001, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_W_N;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h10};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7a123;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h55, 5'h11, 5'h12, 3'b010, 5'h0A, 5'b01001, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_W;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h12};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h11};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h15;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h92AAA;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMADD.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h13, 2'b00, 5'h14, 5'h15, 3'b000, 5'h16, 5'b10000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h15};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h14};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h13;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h16};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'ha8994;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMSUB.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h17, 2'b00, 5'h18, 5'h19, 3'b001, 5'h1A, 5'b10001, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h19};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h18};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h17;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hc9b98;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FNMSUB.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h1B, 2'b00, 5'h1C, 5'h1D, 3'b010, 5'h1E, 5'b10010, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1B;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'head9c;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FNMADD.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h1F, 2'b00, 5'h00, 5'h01, 3'b011, 5'h02, 5'b10011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1F;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h0bf80;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMADD RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h03, 2'b00, 5'h04, 5'h05, 3'b101, 5'h06, 5'b10011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h05};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h03;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h06};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h2d184;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FADD.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000000, 5'h07, 5'h08, 3'b100, 5'h09, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h44007;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSUB.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000100, 5'h0A, 5'h0B, 3'b111, 5'h0C, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h01;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5f08a;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMUL.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001000, 5'h0D, 5'h0E, 3'b000, 5'h0F, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7010d;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FDIV.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001100, 5'h10, 5'h11, 3'b001, 5'h12, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h11};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h10};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h03;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h12};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h89190;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSQRT.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0101100, 5'h00, 5'h13, 3'b010, 5'h14, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h13};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h0B;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h14};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h9a580;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FSQRT.S frs2 != 0";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0101100, 5'h15, 5'h16, 3'b011, 5'h17, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h16};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h15};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0B;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h17};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hb3595;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSGNJ.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010000, 5'h18, 5'h19, 3'b000, 5'h1A, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h19};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h18};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hc8218;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSGNJN.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010000, 5'h1B, 5'h1C, 3'b001, 5'h1D, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'he121b;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSGNJX.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010000, 5'h1E, 5'h1F, 3'b010, 5'h00, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h00};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hfa21e;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FSGNJ*.S funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010000, 5'h01, 5'h02, 3'b011, 5'h03, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h03};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h13201;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMIN.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010100, 5'h04, 5'h05, 3'b000, 5'h06, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h05};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h05;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h06};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h28284;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMAX.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010100, 5'h07, 5'h08, 3'b001, 5'h09, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h07};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h05;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h41287;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal F{MIN,MAX}.S funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010100, 5'h0A, 5'h0B, 3'b010, 5'h0C, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h05;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5a28a;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.W.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100000, 5'b00000, 5'h0D, 3'b011, 5'h0E, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6bc00;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.WU.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100000, 5'b00001, 5'h0F, 3'b100, 5'h10, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h10};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7cc01;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.L.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100000, 5'b00010, 5'h11, 3'b111, 5'h12, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h11};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h12};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h8fc02;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.LU.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100000, 5'b00011, 5'h13, 3'b000, 5'h14, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h13};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h14};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h98c03;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.*.S RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100000, 5'b00011, 5'h15, 3'b110, 5'h16, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h15};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h16};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'haec03;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.*.S rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100000, 5'b00100, 5'h17, 3'b000, 5'h18, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h17};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h18};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hb8c04;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMV.X.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110000, 5'b00000, 5'h19, 3'b000, 5'h1A, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h19};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hc8e00;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMV.X.W rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110000, 5'b10000, 5'h1B, 3'b000, 5'h1C, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h10};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hd8e10;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCLASS.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110000, 5'b00000, 5'h1D, 3'b001, 5'h1E, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'he9e00;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCLASS.S rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110000, 5'b00100, 5'h1F, 3'b001, 5'h00, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hf9e04;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMV.X.W/FCLASS.S funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110000, 5'b00000, 5'h01, 3'b100, 5'h02, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h0ce00;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FEQ.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1010000, 5'h03, 5'h04, 3'b010, 5'h05, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h22a03;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FLT.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1010000, 5'h06, 5'h07, 3'b001, 5'h08, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h07};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h06};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h39a06;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FLE.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1010000, 5'h09, 5'h0A, 3'b000, 5'h0B, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h50a09;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal F{EQ,LT,LE}.S funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1010000, 5'h0C, 5'h0D, 3'b011, 5'h0E, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h0C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6ba0c;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.S.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101000, 5'b00000, 5'h0F, 3'b100, 5'h10, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h10};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7cd00;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.S.WU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101000, 5'b00001, 5'h11, 3'b111, 5'h12, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h11};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h12};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h8fd01;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.S.L";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101000, 5'b00010, 5'h13, 3'b000, 5'h14, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h13};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h14};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h98d02;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.S.LU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101000, 5'b00011, 5'h15, 3'b001, 5'h16, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h15};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h16};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'ha9d03;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.S.* RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101000, 5'b00011, 5'h17, 3'b101, 5'h18, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h17};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h18};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hbdd03;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.S.* rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101000, 5'b11111, 5'h19, 3'b000, 5'h1A, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h19};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hc8d1f;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMV.W.X";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1111000, 5'b00000, 5'h1B, 3'b000, 5'h1C, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1E;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hd8f00;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMV.W.X funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1111000, 5'b00000, 5'h1D, 3'b001, 5'h1E, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1E;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'he9f00;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMV.W.X rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1111000, 5'b00001, 5'h1F, 3'b000, 5'h00, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1E;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h00};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hf8f01;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FLD";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h555, 5'h01, 3'b011, 5'h02, 5'b00001, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_D_U;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h15};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h0b555;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FL* funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {12'h555, 5'h01, 3'b001, 5'h02, 5'b00001, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h15};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h09555;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSD";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h2A, 5'h03, 5'h04, 3'b011, 5'h15, 5'b01001, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_D;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0A;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h23555;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FS* funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'h2A, 5'h03, 5'h04, 3'b100, 5'h15, 5'b01001, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0A;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h24555;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMADD.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h05, 2'b01, 5'h06, 5'h07, 3'b000, 5'h08, 5'b10000, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h07};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h06};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h05;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h382a6;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMSUB.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h09, 2'b01, 5'h0A, 5'h0B, 3'b001, 5'h0C, 5'b10001, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h09;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h594aa;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FNMSUB.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h0D, 2'b01, 5'h0E, 5'h0F, 3'b010, 5'h10, 5'b10010, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h0E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0D;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h10};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h7a6ae;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FNMADD.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h11, 2'b01, 5'h12, 5'h13, 3'b011, 5'h14, 5'b10011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h13};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h11;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h14};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h9b8b2;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FNMADD.D RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h15, 2'b01, 5'h16, 5'h17, 3'b110, 5'h18, 5'b10011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h17};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h16};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h15;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h18};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hbeab6;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FNMADD.* funct2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {5'h19, 2'b10, 5'h1A, 5'h1B, 3'b111, 5'h1C, 5'b10011, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h19;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hdfcda;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FADD.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000001, 5'h1D, 5'h1E, 3'b000, 5'h1F, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hf003d;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSUB.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0000101, 5'h00, 5'h01, 3'b001, 5'h02, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h01;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h090a0;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMUL.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001001, 5'h03, 5'h04, 3'b010, 5'h05, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h02;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h22123;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FDIV.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0001101, 5'h06, 5'h07, 3'b011, 5'h08, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h07};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h06};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h03;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h3b1a6;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSQRT.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0101101, 5'h00, 5'h09, 3'b100, 5'h0A, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h0B;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h4c5a0;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FSQRT.D RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0101101, 5'h00, 5'h0B, 3'b101, 5'h0C, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h0B;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h5d5a0;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FSQRT.D rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0101101, 5'h04, 5'h0D, 3'b111, 5'h0E, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h0B;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h6f5a4;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSGNJ.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010001, 5'h0F, 5'h10, 3'b000, 5'h11, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h10};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h0F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h11};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h8022f;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSGNJN.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010001, 5'h12, 5'h13, 3'b001, 5'h14, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h13};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h12};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h14};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h99232;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FSGNJX.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010001, 5'h15, 5'h16, 3'b010, 5'h17, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h16};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h15};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h17};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hb2235;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FSGNJX.D funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010001, 5'h18, 5'h19, 3'b100, 5'h1A, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h19};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h18};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h04;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hcc238;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMIN.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010101, 5'h1B, 5'h1C, 3'b000, 5'h1D, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1B};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h05;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'he02bb;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMAX.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010101, 5'h1E, 5'h1F, 3'b001, 5'h00, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h05;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h00};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hf92be;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal F{MIN,MAX}.D funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0010101, 5'h01, 5'h02, 3'b111, 5'h03, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h05;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h03};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h172a1;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.W.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100001, 5'h00, 5'h04, 3'b000, 5'h05, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h20c20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.WU.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100001, 5'h01, 5'h06, 3'b001, 5'h07, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h06};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h07};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h31c21;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.L.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100001, 5'h02, 5'h08, 3'b010, 5'h09, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h42c22;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.LU.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100001, 5'h03, 5'h0A, 3'b011, 5'h0B, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h53c23;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.*.D rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100001, 5'h04, 5'h0C, 3'b100, 5'h0D, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h04};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h64c24;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.*.D RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1100001, 5'h00, 5'h0E, 3'b101, 5'h0F, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h18;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h75c20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.S.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h01, 5'h1F, 3'b100, 5'h00, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h00};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hfc401;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.S.D RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h01, 5'h1F, 3'b101, 5'h00, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h00};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hfd401;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.S.D rs2 != 1";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100000, 5'h00, 5'h1F, 3'b111, 5'h00, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h00};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hff400;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.D.S";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100001, 5'h00, 5'h00, 3'b000, 5'h1F, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00420;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.D.S RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100001, 5'h00, 5'h00, 3'b110, 5'h1F, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h06420;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.D.S rs2 != 0";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b0100001, 5'h01, 5'h00, 3'b111, 5'h1F, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h08;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h07421;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMV.X.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110001, 5'b00000, 5'h10, 3'b000, 5'h11, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h10};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h11};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h80e20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMV.X.D rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110001, 5'b01010, 5'h12, 3'b000, 5'h13, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h12};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h13};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h90e2a;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCLASS.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110001, 5'b00000, 5'h14, 3'b001, 5'h15, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h14};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'ha1e20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCLASS.D rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110001, 5'b11111, 5'h16, 3'b001, 5'h17, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h16};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h17};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hb1e3f;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMV.X.D/FCLASS.D funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1110001, 5'b00000, 5'h18, 3'b101, 5'h19, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h18};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1C;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h19};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hc5e20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FEQ.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1010001, 5'h1A, 5'h1B, 3'b010, 5'h1C, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hdaa3a;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FLT.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1010001, 5'h1D, 5'h1E, 3'b001, 5'h1F, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h1E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h1D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hf1a3d;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FLE.D";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1010001, 5'h00, 5'h01, 3'b000, 5'h02, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h08a20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal F{EQ,LT,LE}.D funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1010001, 5'h03, 5'h04, 3'b100, 5'h05, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b1, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h14;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h24a23;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.D.W";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101001, 5'b00000, 5'h06, 3'b111, 5'h07, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h06};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h07};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h37d20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.D.WU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101001, 5'b00001, 5'h08, 3'b000, 5'h09, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h01};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h40d21;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.D.L";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101001, 5'b00010, 5'h0A, 3'b001, 5'h0B, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h02};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h51d22;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FCVT.D.LU";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101001, 5'b00011, 5'h0C, 3'b010, 5'h0D, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0C};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h62d23;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.D.* RM";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101001, 5'b00011, 5'h0E, 3'b101, 5'h0F, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0E};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h75d23;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FCVT.D.* rs2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1101001, 5'b11100, 5'h10, 3'b111, 5'h11, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h10};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1A;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h11};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h87d3c;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "FMV.D.X";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1111001, 5'b00000, 5'h12, 3'b000, 5'h13, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b1;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h12};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1E;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h13};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h90f20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMV.D.X funct3";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1111001, 5'b00000, 5'h14, 3'b111, 5'h15, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h14};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1E;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h15};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'ha7f20;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal FMV.D.X rs2 != 0";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1111001, 5'b01000, 5'h16, 3'b000, 5'h17, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h16};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1E;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h17};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hb0f28;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal F* funct7";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {7'b1111111, 5'b00000, 5'h18, 3'b000, 5'h19, 5'b10100, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h18};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h00};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b1;
	    // C operand
		expected_C_ar5 = 5'h1F;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h19};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hc0fe0;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal all 1's";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {32'hFFFF_FFFF};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h1F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h1F};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h1F;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h1F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hFFFFF;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal uncompressed opcode5";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {25'h012345, 5'b11010, 2'b11};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h03};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h09};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h05};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h1a009;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

        // ------------------------------------------------------------
        // compressed instrs:
        test_case = "compressed instrs";
        $display("\ntest %0d: %s", test_num, test_case);
        test_num++;

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.ADDI4SPN";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b000, 8'b10101001, 3'b000, 2'b00};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h002a8;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.FLD (+ btb_hit)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b001, 3'b010, 3'b001, 2'b01, 3'b010, 2'b00};
		tb_btb_hit = 1'b1;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_D_U;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b1, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00050;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.LW (+ redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b010, 3'b010, 3'b011, 2'b11, 3'b100, 2'b00};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b1;
		tb_mid_instr_redirect = 1'b0;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_W_S;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00054;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b1;
		expected_restart_pc38_offset = 2'b01;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.LD (+ mid_instr_redirect)";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b011, 3'b101, 3'b101, 2'b10, 3'b110, 2'b00};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b1;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::LDU_D_U;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0E};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h000a8;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "illegal C 00 funct2";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 3'b010, 3'b111, 2'b01, 3'b000, 2'b00};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b1;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b1;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00008;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.FSD";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b101, 3'b010, 3'b001, 2'b01, 3'b010, 2'b00};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_D;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b1;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b1, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00050;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.SW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b110, 3'b010, 3'b001, 2'b11, 3'b010, 2'b00};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_W;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00054;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.SD";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b111, 3'b101, 3'b011, 2'b10, 3'b100, 2'b00};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b1;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ST_D;
		expected_dest_write = 1'b0;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0C};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h000a8;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.NOP";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b000, 1'b1, 5'h00, 5'b01010, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h00};
		expected_dest_is_zero = 1'b1;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hfffea;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.ADDI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b000, 1'b0, 5'h01, 5'b10101, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h01};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b1;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h15};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h01};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b1;
	    // imm
		expected_imm20 = 20'h00015;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.ADDIW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b001, 1'b1, 5'h02, 5'b01010, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADDW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hfffea;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.LI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b010, 1'b0, 5'h03, 5'b10101, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h00};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b1;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h15};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h03};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00015;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.ADDI16SP";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b011, 1'b1, 5'h02, 5'b00011, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADD;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h02};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h03};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h02};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hffea0;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.LUI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b011, 1'b1, 5'h04, 5'b01010, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b1;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::BRU_LUI;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h04};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h04};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'heafff;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.SRLI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b0, 2'b00, 3'b000, 5'b10101, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRL;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h08};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h08};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00015;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.SRAI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b1, 2'b01, 3'b001, 5'b01010, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SRA;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h0002A;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.ANDI";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b0, 2'b10, 3'b010, 5'b10101, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b0;
		expected_is_alu_imm = 1'b1;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_AND;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0A};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0D};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0A};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00015;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.SUB";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b0, 2'b11, 3'b011, 2'b00, 3'b100, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SUB;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00004;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.XOR";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b0, 2'b11, 3'b101, 2'b01, 3'b110, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_XOR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h0000e;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.OR";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b0, 2'b11, 3'b111, 2'b10, 3'b000, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_OR;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0F};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h08};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0F};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h00010;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.AND";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b0, 2'b11, 3'b001, 2'b11, 3'b010, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_AND;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h09};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0A};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h09};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'h0001a;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.SUBW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b1, 2'b11, 3'b011, 2'b00, 3'b100, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_SUBW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0B};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0C};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0B};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hfffe4;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

		@(posedge CLK); #(PERIOD/10);

		// inputs
		sub_test_case = "C.ADDW";
		$display("\t- sub_test: %s", sub_test_case);

		// reset
		nRST = 1'b1;
	    // environment info
		tb_env_exec_mode = corep::EXEC_MODE_U;
		tb_env_trap_sfence = 1'b0;
		tb_env_trap_wfi = 1'b0;
		tb_env_trap_sret = 1'b0;
		tb_env_menvconfig_FIOM = 1'b0;
		tb_env_senvconfig_FIOM = 1'b0;
	    // instr info
		tb_fetch4B = {3'b100, 1'b1, 2'b11, 3'b101, 2'b01, 3'b110, 2'b01};
		tb_btb_hit = 1'b0;
		tb_redirect_taken = 1'b0;
		tb_mid_instr_redirect = 1'b1;
	    // FU select
	    // op
	    // A operand
	    // B operand
	    // C operand
	    // dest operand
	    // imm
	    // ordering
	    // yielding

		@(negedge CLK);

		// outputs:

	    // environment info
	    // instr info
	    // FU select
		expected_is_alu_reg = 1'b1;
		expected_is_alu_imm = 1'b0;
		expected_is_bru = 1'b0;
		expected_is_mdu = 1'b0;
		expected_is_fpu = 1'b0;
		expected_is_ldu = 1'b0;
		expected_is_store = 1'b0;
		expected_is_amo = 1'b0;
		expected_is_fence = 1'b0;
		expected_is_sysu = 1'b0;
		expected_is_illegal_instr = 1'b0;
	    // op
		expected_op = instrp::ALU_ADDW;
		expected_dest_write = 1'b1;
		expected_has_freg = 1'b0;
		expected_trigger_wfr = 1'b0;
		expected_strong_want_checkpoint = 1'b0;
		expected_weak_want_checkpoint = 1'b0;
	    // A operand
		expected_A_ar6 = {1'b0, 5'h0D};
		expected_A_unneeded = 1'b1;
		expected_A_is_zero = 1'b0;
		expected_A_is_ret_ra = 1'b0;
	    // B operand
		expected_B_ar6 = {1'b0, 5'h0E};
		expected_B_unneeded = 1'b1;
		expected_B_is_zero = 1'b0;
	    // C operand
		expected_C_ar5 = 5'h00;
	    // dest operand
		expected_dest_ar6 = {1'b0, 5'h0D};
		expected_dest_is_zero = 1'b0;
		expected_dest_is_link_ra = 1'b0;
	    // imm
		expected_imm20 = 20'hfffee;
	    // ordering
		expected_amo_is_double = 1'b0;
		expected_mem_aq = 1'b0;
		expected_io_aq = 1'b0;
		expected_mem_rl = 1'b0;
		expected_io_rl = 1'b0;
	    // yielding
		expected_instr_yield = 1'b1;
		expected_restart_valid = 1'b0;
		expected_restart_pc38_offset = 2'b00;

		check_outputs();

        // ------------------------------------------------------------
        // finish:
        @(posedge CLK); #(PERIOD/10);
        
        test_case = "finish";
        $display("\ntest %0d: %s", test_num, test_case);
        test_num++;

        @(posedge CLK); #(PERIOD/10);

        $display();
        if (num_errors) begin
            $display("FAIL: %0d tests fail", num_errors);
        end
        else begin
            $display("SUCCESS: all tests pass");
        end
        $display();

        $finish();
    end

endmodule