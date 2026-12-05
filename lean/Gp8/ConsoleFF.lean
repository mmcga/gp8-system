import Gp8.ConsoleLoop

/-!
# FF: the console's clear screen

FF (`con_ff`) calls `scr_clear`, which clears the screen copy row by row
(`ClearRows.loop` and `clear_last`, by induction), then sends FF to the
display and puts the cursor and the display's cursor at row 0, column 0.
The path is put together from three runs: the prefix from `con_byte` to
`scr_clear`'s loop (`ff_head`, with the output queue's room carried apart
from it by `ff_head_room`), the loop, and the tail from `scr_clear`'s
return to `con_put` (`ff_tail`).
-/

namespace Devices

open Machine

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- FF's prefix: from `con_byte` to the top of `scr_clear`'s loop, `con_i` = 0,
with the return into `con_ff` (`0x3AE8`) pushed. -/
theorem ff_head (s : Machine Devices) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode) (hl : CodeAt s.code scrloopAddr scrloopCode)
    (hch : s.dev.sram.read 7177 = 12) (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0) :
    (run quiet 42 s).mode = false ∧
    (run quiet 42 s).state = .fetch ∧
    (run quiet 42 s).pc = 0x3CB5 ∧
    (run quiet 42 s).bank = 57 ∧
    (run quiet 42 s).code = s.code ∧
    (run quiet 42 s).sp = s.sp + 2 ∧
    (run quiet 42 s).stack.read s.sp = 0x3A ∧
    (run quiet 42 s).stack.read (s.sp + 1) = 0xE8 ∧
    (∀ i, i < s.sp → (run quiet 42 s).stack.read i = s.stack.read i) ∧
    (run quiet 42 s).sel = s.sel ∧
    (run quiet 42 s).page = s.page ∧
    (run quiet 42 s).epc = s.epc ∧
    (run quiet 42 s).smode = s.smode ∧
    (run quiet 42 s).osp = s.osp ∧
    (run quiet 42 s).ostack = s.ostack ∧
    (run quiet 42 s).dev.flash = s.dev.flash ∧
    (run quiet 42 s).dev.xram = s.dev.xram ∧
    (run quiet 42 s).dev.fb = s.dev.fb ∧
    (run quiet 42 s).dev.sram.read 7185 = 0 ∧
    (∀ i : BitVec 13, i ≠ 7185 → (run quiet 42 s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr,
    scrloopCode, scrloopAddr] at h5 h6 hctl hl
  simp at h5 h6 hctl hl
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
  cases hsel : s.sel <;> ctl_run
  all_goals first
    | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) |
        (intro j h1; repeat (rw [Mem.read_write_ne _ _ (by intro e; subst e; exact h1 rfl)]); done))
    | (below_close; done)
    | (intro j h1; repeat (rw [Mem.read_write_ne _ _ (by intro e; subst e; exact h1 rfl)]); done)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- FF's prefix sends nothing: the output queue's room is kept. -/
theorem ff_head_room (s : Machine Devices) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode) (hl : CodeAt s.code scrloopAddr scrloopCode)
    (hch : s.dev.sram.read 7177 = 12) (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0) :
    ∀ k, Room k s.dev → Room k (run quiet 42 s).dev := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr, conctlCode, conctlAddr,
    scrloopCode, scrloopAddr] at h5 h6 hctl hl
  simp at h5 h6 hctl hl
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
  intro _ hk
  cases hsel : s.sel <;> ctl_run

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- FF's tail: back in `con_ff` from `scr_clear`, it sends FF, zeroes the
cursor, the pending wrap and the display's cursor, and returns from
`con_byte` to `con_put`. -/
theorem ff_tail (t : Machine Devices)
    (hk : t.mode = false) (hs : t.state = .fetch) (hpc : t.pc = 0x3AE8) (hb : t.bank = 57)
    (hctl : CodeAt t.code conctlAddr conctlCode)
    (hsp : 2 ≤ t.sp.toNat) (hdeep : t.sp.toNat ≤ 8178)
    (hret0 : t.stack.read (t.sp - 2) = 0x39) (hret1 : t.stack.read (t.sp - 1) = 0x73)
    (hroom : Room 0 t.dev) :
    (run quiet 19 t).mode = false ∧ (run quiet 19 t).state = .fetch ∧
      (run quiet 19 t).pc = 0x3973 ∧ (run quiet 19 t).bank = 57 ∧
      (run quiet 19 t).code = t.code ∧ (run quiet 19 t).sp = t.sp - 2 ∧
      (run quiet 19 t).sel = t.sel ∧ (run quiet 19 t).page = t.page ∧
      (run quiet 19 t).epc = t.epc ∧ (run quiet 19 t).smode = t.smode ∧
      (run quiet 19 t).osp = t.osp ∧ (run quiet 19 t).ostack = t.ostack ∧
      (run quiet 19 t).dev.flash = t.dev.flash ∧ (run quiet 19 t).dev.xram = t.dev.xram ∧
      (run quiet 19 t).dev.fb = t.dev.fb ∧
      (∀ j, j < t.sp - 2 → (run quiet 19 t).stack.read j = t.stack.read j) ∧
      (run quiet 19 t).dev.sram.read 7168 = 0 ∧ (run quiet 19 t).dev.sram.read 7169 = 0 ∧
      (run quiet 19 t).dev.sram.read 7170 = 0 ∧ (run quiet 19 t).dev.sram.read 7171 = 0 ∧
      (run quiet 19 t).dev.sram.read 7172 = 0 ∧
      (∀ j : BitVec 13, j ≠ 7168 → j ≠ 7169 → j ≠ 7170 → j ≠ 7171 → j ≠ 7172 →
        (run quiet 19 t).dev.sram.read j = t.dev.sram.read j) := by
  simp only [CodeAt, conctlCode, conctlAddr] at hctl
  simp at hctl
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (t.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < t.sp + 0#13) = False := by simp; bv_omega
  have q0c : (t.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (t.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (t.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < t.sp + 1#13) = False := by simp; bv_omega
  have q1c : (t.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (t.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (t.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < t.sp + 2#13) = False := by simp; bv_omega
  have q2c : (t.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (t.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (t.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < t.sp + 3#13) = False := by simp; bv_omega
  have q3c : (t.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (t.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (t.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < t.sp + 4#13) = False := by simp; bv_omega
  have q4c : (t.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (t.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (t.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < t.sp + 5#13) = False := by simp; bv_omega
  have q5c : (t.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (t.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (t.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < t.sp + 6#13) = False := by simp; bv_omega
  have q6c : (t.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (t.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (t.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < t.sp + 7#13) = False := by simp; bv_omega
  have q7c : (t.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (t.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (t.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < t.sp + 8#13) = False := by simp; bv_omega
  have q8c : (t.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (t.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (t.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < t.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (t.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < t.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (t.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (t.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < t.sp) = False := by simp; bv_omega
  have z2 : (t.sp = 0#13) = False := by simp; bv_omega
  have z3 : (t.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1
  cases hsel : t.sel <;> ctl_run
  all_goals first
    | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) |
        (intro j a0 a1 a2 a3 a4; rw [Mem.read_write_ne _ _ (Ne.symm a4), Mem.read_write_ne _ _ (Ne.symm a3), Mem.read_write_ne _ _ (Ne.symm a2), Mem.read_write_ne _ _ (Ne.symm a1), Mem.read_write_ne _ _ (Ne.symm a0)]; done))
    | (below_close; done)
    | (intro j a0 a1 a2 a3 a4; rw [Mem.read_write_ne _ _ (Ne.symm a4), Mem.read_write_ne _ _ (Ne.symm a3), Mem.read_write_ne _ _ (Ne.symm a2), Mem.read_write_ne _ _ (Ne.symm a1), Mem.read_write_ne _ _ (Ne.symm a0)]; done)

/-- **FF**: the screen copy is cleared (`scr_clear`, 8 rows by 32 columns, by
induction), the display gets FF, the cursor and the display's cursor go to
row 0, column 0, and no wrap is pending. No SRAM cell changes outside the
console's block but the screen copy's. FF calls two levels deeper than the
other paths, so it asks for four more bytes of stack (`s.sp` ≤ 8174). -/
theorem conbyte_ff (s : Machine Devices) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode) (hl : CodeAt s.code scrloopAddr scrloopCode)
    (hch : s.dev.sram.read 7177 = 12) (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0) (hdeep' : s.sp.toNat ≤ 8174) (hroom : Room 0 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (∀ r k, r < 8 → k < 32 → (run quiet n s).dev.sram.read (scrIdx r k) = 32) ∧
      (run quiet n s).dev.sram.read 7168 = 0 ∧ (run quiet n s).dev.sram.read 7169 = 0 ∧
      (run quiet n s).dev.sram.read 7170 = 0 ∧ (run quiet n s).dev.sram.read 7171 = 0 ∧
      (run quiet n s).dev.sram.read 7172 = 0 ∧
      (∀ i : BitVec 13, (∀ r k, r < 8 → k < 32 → i ≠ scrIdx r k) → i >>> 7 ≠ 56 →
        (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
    p20⟩ := ff_head s h hctl hl hch hesc hcap
  have p21 := ff_head_room s h hctl hl hch hesc hcap 0 hroom
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  -- rows 0 to 6
  have st : ClearRows (run quiet 42 s) (run quiet 42 s) 0 :=
    ⟨p1, p2, p3, p4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, p19,
      fun r k hr _ => absurd hr (by bv_omega), fun _ _ _ _ _ _ _ => rfl, fun _ h => h⟩
  have hW := ClearRows.loop (w0 := run quiet 42 s) (by rw [p5]; exact h6) (by rw [p5]; exact hl)
    (by rw [p6]; bv_omega) (by rw [p6]; bv_omega) 7 _ 0 st (by simp)
  refine ⟨42 + (6 + 59 * 32 + 15) * 7 + (6 + 59 * 32 + 17) + 19, ?_⟩
  rw [run_add' quiet (42 + (6 + 59 * 32 + 15) * 7 + (6 + 59 * 32 + 17)) 19,
    run_add' quiet (42 + (6 + 59 * 32 + 15) * 7) (6 + 59 * 32 + 17),
    run_add' quiet 42 ((6 + 59 * 32 + 15) * 7)]
  generalize run quiet 42 s = W0 at *
  generalize run quiet ((6 + 59 * 32 + 15) * 7) W0 = W7 at hW ⊢
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19,
    k20⟩ := hW
  have b0 : s.sp < W0.sp := by rw [p6]; bv_omega
  have b1 : s.sp + 1 < W0.sp := by rw [p6]; bv_omega
  -- row 7, and scr_clear's return
  obtain ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19⟩,
    x20⟩ := clear_last W7 k1 k2 k3 k4 (by rw [k5, p5]; exact h6) (by rw [k5, p5]; exact hl)
      (by rw [k6, p6]; bv_omega) (by rw [k6, p6]; bv_omega) k17
      (by rw [k6, p6, show s.sp + 2 - 2 = s.sp by bv_omega, k16 _ b0]; exact p7)
      (by rw [k6, p6, show s.sp + 2 - 1 = s.sp + 1 by bv_omega, k16 _ b1]; exact p8)
  generalize run quiet (6 + 59 * 32 + 17) W7 = X at *
  have xsp : X.sp = s.sp := by rw [x6, k6, p6]; bv_omega
  have xcode : X.code = s.code := by rw [x5, k5, p5]
  have xs : ∀ j, j < s.sp → X.stack.read j = s.stack.read j := fun j hj =>
    (x16 j (by rw [k6, p6]; bv_omega)).trans ((k16 j (by rw [p6]; bv_omega)).trans (p9 j hj))
  have xR : Room 0 X.dev := x20 0 (k20 0 p21)
  have xcell : ∀ r k, r < 8 → k < 32 → X.dev.sram.read (scrIdx r k) = 32 := by
    intro r k hr hk
    by_cases e : r = 7
    · subst e; exact x18 k hk
    · have hr' : r < 7 := by bv_omega
      rw [x19 _ (fun k' hk' e' => e (scr_inj2 r 7 k k' hr (by decide) hk hk' e'))
        (scr_ne r k _ hr (Or.inl (by decide))) (scr_ne r k _ hr (Or.inl (by decide)))
        (scr_ne r k _ hr (Or.inl (by decide))) (scr_ne r k _ hr (Or.inl (by decide)))
        (scr_ne r k _ hr (Or.inl (by decide)))]
      exact k18 r k hr' hk
  have xframe : ∀ i : BitVec 13, (∀ r k, r < 8 → k < 32 → i ≠ scrIdx r k) → i >>> 7 ≠ 56 →
      X.dev.sram.read i = s.dev.sram.read i := by
    intro i hi hb
    have n : ∀ c : BitVec 13, c >>> 7 = 56 → i ≠ c := fun c hc e => hb (e ▸ hc)
    rw [x19 i (fun k hk => hi 7 k (by decide) hk) (n _ (by decide)) (n _ (by decide))
      (n _ (by decide)) (n _ (by decide)) (n _ (by decide)),
      k19 i (fun r k hr hk => hi r k (by bv_omega) hk) (n _ (by decide)) (n _ (by decide))
      (n _ (by decide)) (n _ (by decide)) (n _ (by decide))]
    exact p20 i (n _ (by decide))
  have xk : ∀ c : BitVec 13, c >>> 7 = 0 ∨ c >>> 7 = 56 → c ≠ 7185 → c ≠ 7186 → c ≠ 7188 →
      c ≠ 7189 → c ≠ 7190 → X.dev.sram.read c = s.dev.sram.read c := fun c hc a0 a1 a2 a3 a4 => by
    rw [x19 c (fun k hk e => scr_ne 7 k c (by decide) (hc.elim Or.inr Or.inl) e.symm) a0 a1 a2 a3 a4,
      k19 c (fun r k hr hk e => scr_ne r k c (by bv_omega) (hc.elim Or.inr Or.inl) e.symm)
        a0 a1 a2 a3 a4]
    exact p20 c a0
  -- FF to the display, the cursor zeroed, and the return to con_put
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19,
    y20, y21, y22⟩ := ff_tail X x1 x2 x3 x4 (by rw [xcode]; exact hctl)
      (by rw [xsp]; exact hsp) (by rw [xsp]; bv_omega)
      (by rw [xsp, xs _ (by bv_omega)]; exact hret0)
      (by rw [xsp, xs _ (by bv_omega)]; exact hret1) xR
  generalize run quiet 19 X = Y at *
  have yk : ∀ c : BitVec 13, c >>> 7 = 0 ∨ c >>> 7 = 56 → c ≠ 7168 → c ≠ 7169 → c ≠ 7170 →
      c ≠ 7171 → c ≠ 7172 → c ≠ 7185 → c ≠ 7186 → c ≠ 7188 → c ≠ 7189 → c ≠ 7190 →
      Y.dev.sram.read c = s.dev.sram.read c := fun c hc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    (y22 c a0 a1 a2 a3 a4).trans (xk c hc a5 a6 a7 a8 a9)
  refine ⟨⟨y1, y2, y3, by rw [y6, xsp], y4, y8.trans (x8.trans (k8.trans p11)),
    y7.trans (x7.trans (k7.trans p10)), y5.trans xcode,
    fun i hi => (y16 i (by rw [xsp]; exact hi)).trans (xs i (by bv_omega)),
    y9.trans (x9.trans (k9.trans p12)), y10.trans (x10.trans (k10.trans p13)),
    y11.trans (x11.trans (k11.trans p14)), y12.trans (x12.trans (k12.trans p15)),
    y13.trans (x13.trans (k13.trans p16)), y14.trans (x14.trans (k14.trans p17)),
    y15.trans (x15.trans (k15.trans p18)),
    yk 112 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    yk 118 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    yk 7178 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    yk 7179 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    yk 7180 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    fun r k hr hk => ?_, y17, y18, y19, y20, y21, fun i hi hb => ?_⟩
  · rw [y22 _ (scr_ne r k _ hr (Or.inl (by decide))) (scr_ne r k _ hr (Or.inl (by decide)))
      (scr_ne r k _ hr (Or.inl (by decide))) (scr_ne r k _ hr (Or.inl (by decide)))
      (scr_ne r k _ hr (Or.inl (by decide)))]
    exact xcell r k hr hk
  · have n : ∀ c : BitVec 13, c >>> 7 = 56 → i ≠ c := fun c hc e => hb (e ▸ hc)
    rw [y22 i (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide))
      (n _ (by decide))]
    exact xframe i hi hb

end Devices
