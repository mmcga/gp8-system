import Gp8.ConsoleCtl

/-!
# The console's newline, on rows 0-6

`con_newline` moves the cursor to the next row, or on the last row scrolls
the screen (`con_scroll`, a loop over the screen copy, not covered here).
These are the paths through `con_byte` that take the newline above the
last row: LF, and TAB or a printable character with a wrap pending.
-/

namespace Devices

open Machine


/-- `scrIdx r 0` in the form `simp` leaves it in. -/
theorem scr0_eq (r : Byte) :
    ((BitVec.setWidth 6 (r >>> 2 + 58#8) ^^^ 1#6) ++
      BitVec.setWidth 7 (BitVec.rotateLeft (r &&& 3#8) 4) <<< 1 : BitVec 13) = scrIdx r 0 := by
  simp [scrIdx]

theorem rw_scr0 (mem : Mem 13) (r v : Byte) (n : BitVec 13) (hr : r < 8)
    (hn : n >>> 7 = 56#13 ∨ n >>> 7 = 0#13) :
    (mem.write ((BitVec.setWidth 6 (r >>> 2 + 58#8) ^^^ 1#6) ++
      BitVec.setWidth 7 (BitVec.rotateLeft (r &&& 3#8) 4) <<< 1) v).read n = mem.read n := by
  rw [scr0_eq]; exact Mem.read_write_ne _ _ (scr_ne r 0 n hr hn)

theorem rw_scr02 (mem : Mem 13) (r v : Byte) (n : BitVec 13) (hr : r < 8)
    (hn : n >>> 7 = 56#13 ∨ n >>> 7 = 0#13) :
    (mem.write n v).read ((BitVec.setWidth 6 (r >>> 2 + 58#8) ^^^ 1#6) ++
      BitVec.setWidth 7 (BitVec.rotateLeft (r &&& 3#8) 4) <<< 1) =
      mem.read ((BitVec.setWidth 6 (r >>> 2 + 58#8) ^^^ 1#6) ++
      BitVec.setWidth 7 (BitVec.rotateLeft (r &&& 3#8) 4) <<< 1) := by
  rw [scr0_eq]; exact Mem.read_write_ne _ _ (fun e => scr_ne r 0 n hr hn e.symm)

macro "nl_run" : tactic => `(tactic|
  simp (config := { maxSteps := 16000000, decide := true, maxDischargeDepth := 1000 }) [run,
    cycle_noirq, exec_sel, exec_clr, exec_ldr, exec_ldx, exec_ldy, exec_wri, exec_gbk, exec_sbk,
    Machine.Ustart.exec_spg, exec_equ, exec_jnz, exec_jz, exec_jmp, exec_pll, exec_ppc, exec_psh,
    exec_pop, exec_gto, exec_rte, exec_inc, exec_and, exec_add, exec_bor, exec_dbl, exec_shr, exec_dec, exec_ltu,
    exec_swn, exec_rea, exec_cal, Machine.ramRead, Machine.ramLoad, Machine.ramOk,
    x, y, setX, setY, jumpBy, Byte.ofBool, switchMode, q_cycle_sram, q_cycle_flash, q_cycle_xram,
    q_cycle_fb, q_ramRead, q_write_sram, q_write_other, q_winRead, q_winWrite_sram,
    q_winWrite_other, po_sram, po_flash, po_xram, po_fb, or80_w7, or80_ge, or80_ge', q_exec_out',
    Room.cycle, Room.push, Room.lo, Room.win, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    add_lit_cancel, rw_blk, rw_scr, rw_scr2, rw_scr0, rw_scr02, scrIdx, *])

/-- The frame of a path that writes the screen cell of the new row's
column 0 and the console's block. -/
macro "nl_frame" : tactic => `(tactic|
  (intro i h1 h2
   repeat (rw [Mem.read_write_ne _ _ (by
     intro e; subst e
     first | exact h1 rfl | exact h2 (by decide))])))

macro "nl_case" n:num : tactic => `(tactic|
  (refine ⟨$n, ?_⟩
   rw [conExit_iff]
   nl_run
   all_goals first
     | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) | (nl_frame; done))
     | (below_close; done)
     | (nl_frame; done)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **LF** on rows 0-6: the cursor goes to column 0 of the next row, no wrap pending, and the display's cursor with it. (On row 7 the screen scrolls: not covered here.) -/
theorem conbyte_lf (s : Machine Devices) (row lrow lcol : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = 10)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0)
    (hrow : s.dev.sram.read 7168 = row)
    (hr7 : row < 7)
    (hlrow : s.dev.sram.read 7171 = lrow)
    (hlcol : s.dev.sram.read 7172 = lcol)
    (hroom : Room 4 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7168 = row + 1 ∧
      (run quiet n s).dev.sram.read 7169 = 0 ∧
      (run quiet n s).dev.sram.read 7170 = 0 ∧
      (run quiet n s).dev.sram.read 7171 = row + 1 ∧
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
  simp at hret0 hret1 hch hesc hcap hrow hr7 hlrow hlcol
  have hr7' : ¬ row = 7#8 := by bv_omega
  have r3 : Room 3 s.dev := Room.down hroom
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  by_cases y1 : lrow = row + 1#8
  · by_cases y2 : lcol = 0#8
    · cases hsel : s.sel <;> ctl_case 57
    · cases hsel : s.sel <;> ctl_case 71
  · cases hsel : s.sel <;> ctl_case 71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **TAB with a wrap pending**, on rows 0-6: the pending newline first, then the cursor to column 4 of the next row. -/
theorem conbyte_tab_wrap (s : Machine Devices) (row lrow lcol : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = 9)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0)
    (hrow : s.dev.sram.read 7168 = row)
    (hr7 : row < 7)
    (hpend : s.dev.sram.read 7170 ≠ 0)
    (hlrow : s.dev.sram.read 7171 = lrow)
    (hlcol : s.dev.sram.read 7172 = lcol)
    (hroom : Room 4 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read 7168 = row + 1 ∧
      (run quiet n s).dev.sram.read 7169 = 4 ∧
      (run quiet n s).dev.sram.read 7170 = 0 ∧
      (run quiet n s).dev.sram.read 7171 = row + 1 ∧
      (run quiet n s).dev.sram.read 7172 = 4 ∧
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
  simp at hret0 hret1 hch hesc hcap hrow hr7 hpend hlrow hlcol
  have hr7' : ¬ row = 7#8 := by bv_omega
  have r3 : Room 3 s.dev := Room.down hroom
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  by_cases y1 : lrow = row + 1#8
  · by_cases y2 : lcol = 4#8
    · cases hsel : s.sel <;> ctl_case 86
    · cases hsel : s.sel <;> ctl_case 100
  · cases hsel : s.sel <;> ctl_case 100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **A printable character with a wrap pending**, on rows 0-6: the pending newline first, then the character at column 0 of the next row, and the cursor to column 1. -/
theorem conbyte_plain_wrap (s : Machine Devices) (c row lrow lcol : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode)
    (hch : s.dev.sram.read 7177 = c)
    (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0)
    (hrow : s.dev.sram.read 7168 = row)
    (hr7 : row < 7)
    (hpend : s.dev.sram.read 7170 ≠ 0)
    (hlrow : s.dev.sram.read 7171 = lrow)
    (hlcol : s.dev.sram.read 7172 = lcol)
    (hc : c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 8 ∧ c ≠ 9 ∧ c ≠ 12 ∧ c ≠ 27 ∧ c ≠ 7)
    (hroom : Room 5 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read (scrIdx (row + 1) 0) = c ∧
      (run quiet n s).dev.sram.read 7168 = row + 1 ∧
      (run quiet n s).dev.sram.read 7169 = 1 ∧
      (run quiet n s).dev.sram.read 7170 = 0 ∧
      (∀ i : BitVec 13, i ≠ scrIdx (row + 1) 0 → i >>> 7 ≠ 56 → (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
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
  simp at hret0 hret1 hch hesc hcap hrow hr7 hpend hlrow hlcol hc
  have hr7' : ¬ row = 7#8 := by bv_omega
  have r4 : Room 4 s.dev := Room.down hroom
  have r3 : Room 3 s.dev := Room.down r4
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := hc
  have hr8' : row + 1#8 < 8#8 := by bv_omega
  have hb1 : ((row + 1#8) >>> 1 >>> 1) + 58#8 < 64#8 := by bv_omega
  have hb2 : ((row + 1#8) >>> 2) + 58#8 < 64#8 := by bv_omega
  by_cases y1 : lrow = row + 1#8
  · by_cases y2 : lcol = 0#8
    · cases hsel : s.sel <;> nl_case 159
    · cases hsel : s.sel <;> nl_case 173
  · cases hsel : s.sel <;> nl_case 173

end Devices
