import Gp8.ConsoleByte

/-!
# The console's control codes and escape sequences

One lemma per path through `con_byte`, as `conbyte_plain` is: from any
state at `con_byte` (`ConEntry`) with the console not capturing, the path
returns to `con_put` (`ConExit`), sets the console's state as the lemma
says, and changes no SRAM cell outside the console's block (56). With
`putc_wrap` each is a `k_putc` of that byte.
-/

namespace Devices

open Machine

/-- `con_newline` to the end of `con_escape`. -/
def conctlAddr : Word := 0x3A70
def conctlCode : List Byte :=
  [Op.ldx.byte, 0x00, Op.ldy.byte, 0x82, Op.wri.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x81,
   Op.wri.byte, Op.ldr.byte, 0x80, Op.ldy.byte, 0x07, Op.equ.byte, Op.ldy.byte, 0x08, Op.jz.byte,
   Op.ldy.byte, 0x01, Op.ldx.byte, 0x3D, Op.cal.byte, Op.ldx.byte, 0x05, Op.jmp.byte,
   Op.ldy.byte, 0x80, Op.rea.byte, Op.inc.byte, Op.wri.byte, Op.pll.byte, Op.ppc.byte,
   Op.ldy.byte, 0x70, Op.ldx.byte, 0x3A, Op.cal.byte, Op.ldx.byte, 0xA7, Op.jmp.byte,
   Op.ldx.byte, 0x00, Op.ldy.byte, 0x81, Op.wri.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x82,
   Op.wri.byte, Op.ldx.byte, 0x9A, Op.jmp.byte, Op.ldr.byte, 0x82, Op.ldy.byte, 0x08, Op.jz.byte,
   Op.ldx.byte, 0x00, Op.ldy.byte, 0x82, Op.wri.byte, Op.ldx.byte, 0x0A, Op.jmp.byte,
   Op.ldr.byte, 0x81, Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0x81, Op.rea.byte, Op.dec.byte,
   Op.wri.byte, Op.ldx.byte, 0x80, Op.jmp.byte, Op.ldr.byte, 0x82, Op.ldy.byte, 0x05, Op.jz.byte,
   Op.ldy.byte, 0x70, Op.ldx.byte, 0x3A, Op.cal.byte, Op.ldr.byte, 0x81, Op.ldy.byte, 0x03,
   Op.bor.byte, Op.inc.byte, Op.ldy.byte, 0x81, Op.wri.byte, Op.ldy.byte, 0x20, Op.ltu.byte,
   Op.ldy.byte, 0x05, Op.jnz.byte, Op.ldx.byte, 0x1F, Op.ldy.byte, 0x81, Op.wri.byte,
   Op.ldy.byte, 0x40, Op.ldx.byte, 0x3A, Op.gto.byte, Op.ldy.byte, 0xB0, Op.ldx.byte, 0x3C,
   Op.cal.byte, Op.ldx.byte, 0x0C, Op.out.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x80,
   Op.wri.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x81, Op.wri.byte, Op.ldx.byte, 0x00,
   Op.ldy.byte, 0x82, Op.wri.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x83, Op.wri.byte,
   Op.ldx.byte, 0x00, Op.ldy.byte, 0x84, Op.wri.byte, Op.pll.byte, Op.ppc.byte, Op.ldr.byte,
   0x85, Op.ldy.byte, 0x01, Op.equ.byte, Op.ldy.byte, 0x6B, Op.jz.byte, Op.ldx.byte, 0x00,
   Op.ldy.byte, 0x85, Op.wri.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x59, Op.equ.byte,
   Op.ldy.byte, 0x07, Op.jz.byte, Op.ldx.byte, 0x02, Op.ldy.byte, 0x85, Op.wri.byte, Op.pll.byte,
   Op.ppc.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x4B, Op.equ.byte, Op.ldy.byte, 0x21, Op.jz.byte,
   Op.ldr.byte, 0x82, Op.ldy.byte, 0x1A, Op.jnz.byte, Op.ldy.byte, 0x40, Op.ldx.byte, 0x3A,
   Op.cal.byte, Op.ldx.byte, 0x1B, Op.out.byte, Op.ldx.byte, 0x4B, Op.out.byte, Op.ldr.byte,
   0x80, Op.ldy.byte, 0x91, Op.wri.byte, Op.ldr.byte, 0x81, Op.ldy.byte, 0x92, Op.wri.byte,
   Op.ldy.byte, 0x8F, Op.ldx.byte, 0x3C, Op.cal.byte, Op.pll.byte, Op.ppc.byte, Op.ldr.byte,
   0x89, Op.ldy.byte, 0x44, Op.equ.byte, Op.ldy.byte, 0x12, Op.jz.byte, Op.ldx.byte, 0x1B,
   Op.out.byte, Op.ldx.byte, 0x44, Op.out.byte, Op.ldx.byte, 0x09, Op.ldy.byte, 0x86,
   Op.wri.byte, Op.ldx.byte, 0x04, Op.ldy.byte, 0x85, Op.wri.byte, Op.pll.byte, Op.ppc.byte,
   Op.ldr.byte, 0x89, Op.ldy.byte, 0x43, Op.equ.byte, Op.ldy.byte, 0x07, Op.jz.byte, Op.ldx.byte,
   0x05, Op.ldy.byte, 0x85, Op.wri.byte, Op.pll.byte, Op.ppc.byte, Op.ldy.byte, 0x7E,
   Op.ldx.byte, 0x39, Op.gto.byte, Op.ldr.byte, 0x85, Op.ldy.byte, 0x02, Op.equ.byte,
   Op.ldy.byte, 0x0C, Op.jz.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x87, Op.wri.byte, Op.ldx.byte,
   0x03, Op.ldy.byte, 0x85, Op.wri.byte, Op.pll.byte, Op.ppc.byte, Op.ldr.byte, 0x85,
   Op.ldy.byte, 0x03, Op.equ.byte, Op.ldy.byte, 0x36, Op.jz.byte, Op.ldx.byte, 0x00, Op.ldy.byte,
   0x85, Op.wri.byte, Op.ldr.byte, 0x87, Op.ldy.byte, 0x08, Op.ltu.byte, Op.ldy.byte, 0x05,
   Op.jnz.byte, Op.ldx.byte, 0x07, Op.ldy.byte, 0x87, Op.wri.byte, Op.ldr.byte, 0x87,
   Op.ldy.byte, 0x80, Op.wri.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x81, Op.wri.byte,
   Op.ldy.byte, 0x20, Op.ltu.byte, Op.ldy.byte, 0x05, Op.jnz.byte, Op.ldx.byte, 0x1F,
   Op.ldy.byte, 0x81, Op.wri.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x82, Op.wri.byte,
   Op.ldx.byte, 0xFF, Op.ldy.byte, 0x83, Op.wri.byte, Op.ldy.byte, 0x40, Op.ldx.byte, 0x3A,
   Op.gto.byte, Op.ldr.byte, 0x85, Op.ldy.byte, 0x04, Op.equ.byte, Op.ldy.byte, 0x12, Op.jz.byte,
   Op.ldr.byte, 0x89, Op.out.byte, Op.ldy.byte, 0x86, Op.rea.byte, Op.dec.byte, Op.wri.byte,
   Op.ldy.byte, 0x05, Op.jnz.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x85, Op.wri.byte,
   Op.pll.byte, Op.ppc.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x85, Op.wri.byte, Op.ldr.byte,
   0x89, Op.ldy.byte, 0x88, Op.wri.byte, Op.ldx.byte, 0x1B, Op.out.byte, Op.ldx.byte, 0x43,
   Op.out.byte, Op.ldr.byte, 0x88, Op.out.byte, Op.pll.byte, Op.ppc.byte]

macro "ctl_run" : tactic => `(tactic|
  simp (config := { maxSteps := 16000000, decide := true, maxDischargeDepth := 1000 }) [run,
    cycle_noirq, exec_sel, exec_clr, exec_ldr, exec_ldx, exec_ldy, exec_wri, exec_gbk, exec_sbk,
    Machine.Ustart.exec_spg, exec_equ, exec_jnz, exec_jz, exec_jmp, exec_pll, exec_ppc, exec_psh,
    exec_pop, exec_gto, exec_rte, exec_inc, exec_and, exec_add, exec_bor, exec_dbl, exec_shr, exec_dec, exec_ltu,
    exec_swn, exec_rea, exec_cal, Machine.ramRead, Machine.ramLoad, Machine.ramOk,
    x, y, setX, setY, jumpBy, Byte.ofBool, switchMode, q_cycle_sram, q_cycle_flash, q_cycle_xram,
    q_cycle_fb, q_ramRead, q_write_sram, q_write_other, q_winRead, q_winWrite_sram,
    q_winWrite_other, po_sram, po_flash, po_xram, po_fb, or80_w7, or80_ge, or80_ge', q_exec_out',
    Room.cycle, Room.push, Room.lo, Room.win, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    add_lit_cancel, rw_blk, rw_scr, rw_scr2, scrIdx, *])

/-- The frame of a path that writes only the console's block. -/
macro "ctl_frame" : tactic => `(tactic|
  (intro i h2
   repeat (rw [Mem.read_write_ne _ _ (by intro e; subst e; exact h2 (by decide))])))

macro "ctl_case" n:num : tactic => `(tactic|
  (refine ⟨$n, ?_⟩
   rw [conExit_iff]
   ctl_run
   all_goals first
     | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) | (ctl_frame; done))
     | (below_close; done)
     | (ctl_frame; done)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **NUL**: `con_byte` returns at once. -/
theorem conbyte_nul (s : Machine Devices) (h : ConEntry s)
    (hch : s.dev.sram.read 7177 = 0)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0) :
    ∃ n, ConExit s (run quiet n s) ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr] at h5 h6
  simp at h5 h6
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap
  cases hsel : s.sel <;> ctl_case 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **ESC**: an escape sequence begins (`con_esc` = 1). -/
theorem conbyte_esc (s : Machine Devices) (h : ConEntry s)
    (hch : s.dev.sram.read 7177 = 27)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7173 = 1 ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr] at h5 h6
  simp at h5 h6
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap
  cases hsel : s.sel <;> ctl_case 43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **BEL**: sent to the display as it is. -/
theorem conbyte_bel (s : Machine Devices) (h : ConEntry s)
    (hch : s.dev.sram.read 7177 = 7)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0)
    (hroom : Room 1 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr] at h5 h6
  simp at h5 h6
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap
  have r0 : Room 0 s.dev := Room.down hroom
  cases hsel : s.sel <;> ctl_case 47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **ESC Y**: the row comes next (`con_esc` = 2). -/
theorem conbyte_esc_y (s : Machine Devices) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = 89)
    (hesc : s.dev.sram.read 7173 = 1)
    (hcap : s.dev.sram.read 7181 = 0) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7173 = 2 ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap
  cases hsel : s.sel <;> ctl_case 27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **ESC C**: the cursor flags come next (`con_esc` = 5). -/
theorem conbyte_esc_c (s : Machine Devices) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = 67)
    (hesc : s.dev.sram.read 7173 = 1)
    (hcap : s.dev.sram.read 7181 = 0) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7173 = 5 ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap
  cases hsel : s.sel <;> ctl_case 42

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **ESC D**: passed to the display, and its nine bytes come next (`con_esc` = 4, `con_escn` = 9). -/
theorem conbyte_esc_d (s : Machine Devices) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = 68)
    (hesc : s.dev.sram.read 7173 = 1)
    (hcap : s.dev.sram.read 7181 = 0)
    (hroom : Room 2 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7173 = 4 ∧
      (run quiet n s).dev.sram.read 7174 = 9 ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap
  have r1 : Room 1 s.dev := Room.down hroom
  have r0 : Room 0 s.dev := Room.down r1
  cases hsel : s.sel <;> ctl_case 44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **The row of ESC Y**: kept in `con_yrow`; the column comes next (`con_esc` = 3). -/
theorem conbyte_esc_row (s : Machine Devices) (y : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = y)
    (hesc : s.dev.sram.read 7173 = 2)
    (hcap : s.dev.sram.read 7181 = 0) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7175 = y ∧
      (run quiet n s).dev.sram.read 7173 = 3 ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap
  cases hsel : s.sel <;> ctl_case 27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **A byte of ESC D**: passed to the display; after the ninth the sequence ends. -/
theorem conbyte_esc_glyph (s : Machine Devices) (x k : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = x)
    (hesc : s.dev.sram.read 7173 = 4)
    (hcap : s.dev.sram.read 7181 = 0)
    (hk9 : s.dev.sram.read 7174 = k)
    (hroom : Room 1 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7174 = k - 1 ∧
      (run quiet n s).dev.sram.read 7173 = (if k - 1 = 0 then 0 else 4) ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap hk9
  have r0 : Room 0 s.dev := Room.down hroom
  by_cases z : k + 255#8 = 0#8
  · cases hsel : s.sel <;> ctl_case 42
  · cases hsel : s.sel <;> ctl_case 39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **The flags of ESC C**: kept in `con_curs` and sent to the display; the sequence ends. -/
theorem conbyte_esc_flags (s : Machine Devices) (x : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = x)
    (hesc : s.dev.sram.read 7173 = 5)
    (hcap : s.dev.sram.read 7181 = 0)
    (hroom : Room 3 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7176 = x ∧
      (run quiet n s).dev.sram.read 7173 = 0 ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap
  have r2 : Room 2 s.dev := Room.down hroom
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  cases hsel : s.sel <;> ctl_case 43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **CR**: the cursor goes to column 0 of its row, no wrap pending, and the display's cursor with it. -/
theorem conbyte_cr (s : Machine Devices) (row lrow lcol : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = 13)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0)
    (hrow : s.dev.sram.read 7168 = row)
    (hlrow : s.dev.sram.read 7171 = lrow)
    (hlcol : s.dev.sram.read 7172 = lcol)
    (hroom : Room 4 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7168 = row ∧
      (run quiet n s).dev.sram.read 7169 = 0 ∧
      (run quiet n s).dev.sram.read 7170 = 0 ∧
      (run quiet n s).dev.sram.read 7171 = row ∧
      (run quiet n s).dev.sram.read 7172 = 0 ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap hrow hlrow hlcol
  have r3 : Room 3 s.dev := Room.down hroom
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  by_cases y1 : lrow = row
  · by_cases y2 : lcol = 0#8
    · cases hsel : s.sel <;> ctl_case 48
    · cases hsel : s.sel <;> ctl_case 62
  · cases hsel : s.sel <;> ctl_case 62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **BS**: a pending wrap is cancelled, or the cursor moves back one column (not past 0); nothing is erased. -/
theorem conbyte_bs (s : Machine Devices) (row col p lrow lcol : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = 8)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0)
    (hrow : s.dev.sram.read 7168 = row)
    (hcol : s.dev.sram.read 7169 = col)
    (hpend : s.dev.sram.read 7170 = p)
    (hlrow : s.dev.sram.read 7171 = lrow)
    (hlcol : s.dev.sram.read 7172 = lcol)
    (hroom : Room 4 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7168 = row ∧
      (run quiet n s).dev.sram.read 7169 = (if p = 0 then (if col = 0 then 0 else col - 1) else col) ∧
      (run quiet n s).dev.sram.read 7170 = 0 ∧
      (run quiet n s).dev.sram.read 7171 = row ∧
      (run quiet n s).dev.sram.read 7172 = (if p = 0 then (if col = 0 then 0 else col - 1) else col) ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap hrow hcol hpend hlrow hlcol
  have r3 : Room 3 s.dev := Room.down hroom
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  by_cases hp : p = 0#8
  · by_cases hc : col = 0#8
    · subst hc
      by_cases y1 : lrow = row
      · by_cases y2 : lcol = 0#8
        · cases hsel : s.sel <;> ctl_case 53
        · cases hsel : s.sel <;> ctl_case 67
      · cases hsel : s.sel <;> ctl_case 67
    · by_cases y1 : lrow = row
      · by_cases y2 : lcol = col + 255#8
        · cases hsel : s.sel <;> ctl_case 57
        · cases hsel : s.sel <;> ctl_case 71
      · cases hsel : s.sel <;> ctl_case 71
  · by_cases y1 : lrow = row
    · by_cases y2 : lcol = col
      · cases hsel : s.sel <;> ctl_case 55
      · cases hsel : s.sel <;> ctl_case 69
    · cases hsel : s.sel <;> ctl_case 69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **TAB**, with no wrap pending: the cursor goes to the next multiple of 4, not past column 31. -/
theorem conbyte_tab (s : Machine Devices) (row col lrow lcol : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = 9)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0)
    (hrow : s.dev.sram.read 7168 = row)
    (hcol : s.dev.sram.read 7169 = col)
    (hpend : s.dev.sram.read 7170 = 0)
    (hlrow : s.dev.sram.read 7171 = lrow)
    (hlcol : s.dev.sram.read 7172 = lcol)
    (hroom : Room 4 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7168 = row ∧
      (run quiet n s).dev.sram.read 7169 = (if (col ||| 3) + 1 < 32 then (col ||| 3) + 1 else 31) ∧
      (run quiet n s).dev.sram.read 7171 = row ∧
      (run quiet n s).dev.sram.read 7172 = (if (col ||| 3) + 1 < 32 then (col ||| 3) + 1 else 31) ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap hrow hcol hpend hlrow hlcol
  have r3 : Room 3 s.dev := Room.down hroom
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  by_cases w : (col ||| 3#8) + 1#8 < 32#8
  · by_cases y1 : lrow = row
    · by_cases y2 : lcol = (col ||| 3#8) + 1#8
      · cases hsel : s.sel <;> ctl_case 66
      · cases hsel : s.sel <;> ctl_case 80
    · cases hsel : s.sel <;> ctl_case 80
  · by_cases y1 : lrow = row
    · by_cases y2 : lcol = 31#8
      · cases hsel : s.sel <;> ctl_case 69
      · cases hsel : s.sel <;> ctl_case 83
    · cases hsel : s.sel <;> ctl_case 83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **The column of ESC Y**: the cursor goes to the row and column given, each clamped to the screen (row 7, column 31 at most); no wrap pending; the sequence ends, and the display's cursor is moved there. -/
theorem conbyte_esc_col (s : Machine Devices) (y x : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = x)
    (hesc : s.dev.sram.read 7173 = 3)
    (hcap : s.dev.sram.read 7181 = 0)
    (hy : s.dev.sram.read 7175 = y)
    (hroom : Room 4 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7168 = (if y < 8 then y else 7) ∧
      (run quiet n s).dev.sram.read 7169 = (if x < 32 then x else 31) ∧
      (run quiet n s).dev.sram.read 7170 = 0 ∧
      (run quiet n s).dev.sram.read 7173 = 0 ∧
      (run quiet n s).dev.sram.read 7171 = (if y < 8 then y else 7) ∧
      (run quiet n s).dev.sram.read 7172 = (if x < 32 then x else 31) ∧
      (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr] at h5 h6 hctl
  simp at h5 h6 hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hesc hcap hy
  have r3 : Room 3 s.dev := Room.down hroom
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  by_cases c1 : y < 8#8 <;> by_cases c2 : x < 32#8
  · have yne : ¬ (255#8 = y) := by bv_omega
    cases hsel : s.sel <;> ctl_case 84
  · have yne : ¬ (255#8 = y) := by bv_omega
    cases hsel : s.sel <;> ctl_case 87
  · cases hsel : s.sel <;> ctl_case 87
  · cases hsel : s.sel <;> ctl_case 90

end Devices
