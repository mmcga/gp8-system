import Gp8.ConsoleCtl

/-!
# The console's loops over the screen copy

`scr_clreol` clears a row of the screen copy from column `con_j` to its end,
one column per pass of its loop. `clreol_step` is one pass, from any state
at the loop's head; `clreol_loop` puts the passes together by induction on
the columns left.
-/

namespace Devices

open Machine

/-- `scr_get`, `scr_clreol` and `scr_clear`. -/
def scrloopAddr : Word := 0x3C80
def scrloopCode : List Byte :=
  [Op.ldr.byte, 0x94, Op.psh.byte, Op.ldr.byte, 0x95, Op.sbk.byte, Op.pop.byte, Op.rdx.byte,
   Op.psh.byte, Op.ldx.byte, 0x39, Op.sbk.byte, Op.pop.byte, Op.pll.byte, Op.ppc.byte,
   Op.ldr.byte, 0x92, Op.ldy.byte, 0x20, Op.equ.byte, Op.ldy.byte, 0x17, Op.jnz.byte,
   Op.ldy.byte, 0x4D, Op.ldx.byte, 0x3C, Op.cal.byte, Op.ldx.byte, 0x20, Op.ldy.byte, 0x96,
   Op.wri.byte, Op.ldy.byte, 0x6D, Op.ldx.byte, 0x3C, Op.cal.byte, Op.ldy.byte, 0x92,
   Op.rea.byte, Op.inc.byte, Op.wri.byte, Op.ldx.byte, 0xE1, Op.jmp.byte, Op.pll.byte,
   Op.ppc.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x91, Op.wri.byte, Op.ldx.byte, 0x00,
   Op.ldy.byte, 0x92, Op.wri.byte, Op.ldy.byte, 0x8F, Op.ldx.byte, 0x3C, Op.cal.byte,
   Op.ldy.byte, 0x91, Op.rea.byte, Op.inc.byte, Op.wri.byte, Op.ldy.byte, 0x08, Op.equ.byte,
   Op.ldy.byte, 0xEB, Op.jz.byte, Op.pll.byte, Op.ppc.byte]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **One pass of `scr_clreol`'s loop.** At the loop's head (`0x3C8F`) in
bank 57, with `con_i` = `r` (a row) and `con_j` = `j` < 32: after 59
instructions the machine is at the head again with `con_j` = `j + 1`, a
space in the screen copy at row `r`, column `j`, and nothing else changed
but `con_j`, `con_a`, `con_b` and `con_v`. -/
theorem clreol_step (u : Machine Devices) (r j : Byte)
    (hk : u.mode = false) (hs : u.state = .fetch) (hpc : u.pc = 0x3C8F) (hb : u.bank = 57)
    (hc1 : CodeAt u.code scrAddr scrCode) (hc2 : CodeAt u.code scrloopAddr scrloopCode)
    (hsp : 2 ≤ u.sp.toNat) (hdeep : u.sp.toNat ≤ 8180)
    (hi : u.dev.sram.read 7185 = r) (hj : u.dev.sram.read 7186 = j) (hr : r < 8) (hj32 : j < 32) :
    (run quiet 59 u).mode = false ∧ (run quiet 59 u).state = .fetch ∧
      (run quiet 59 u).pc = 0x3C8F ∧ (run quiet 59 u).bank = 57 ∧
      (run quiet 59 u).code = u.code ∧ (run quiet 59 u).sp = u.sp ∧
      (run quiet 59 u).sel = u.sel ∧ (run quiet 59 u).page = u.page ∧
      (run quiet 59 u).epc = u.epc ∧ (run quiet 59 u).smode = u.smode ∧
      (run quiet 59 u).osp = u.osp ∧ (run quiet 59 u).ostack = u.ostack ∧
      (run quiet 59 u).dev.flash = u.dev.flash ∧ (run quiet 59 u).dev.xram = u.dev.xram ∧
      (run quiet 59 u).dev.fb = u.dev.fb ∧
      (∀ i, i < u.sp → (run quiet 59 u).stack.read i = u.stack.read i) ∧
      (run quiet 59 u).dev.sram.read (scrIdx r j) = 32 ∧
      (run quiet 59 u).dev.sram.read 7185 = r ∧ (run quiet 59 u).dev.sram.read 7186 = j + 1 ∧
      (∀ i : BitVec 13, i ≠ scrIdx r j → i ≠ 7186 → i ≠ 7188 → i ≠ 7189 → i ≠ 7190 →
        (run quiet 59 u).dev.sram.read i = u.dev.sram.read i) := by
  simp only [CodeAt, scrCode, scrAddr, scrloopCode, scrloopAddr] at hc1 hc2
  simp at hc1 hc2
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (u.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < u.sp + 0#13) = False := by simp; bv_omega
  have q0c : (u.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (u.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (u.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < u.sp + 1#13) = False := by simp; bv_omega
  have q1c : (u.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (u.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (u.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < u.sp + 2#13) = False := by simp; bv_omega
  have q2c : (u.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (u.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (u.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < u.sp + 3#13) = False := by simp; bv_omega
  have q3c : (u.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (u.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (u.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < u.sp + 4#13) = False := by simp; bv_omega
  have q4c : (u.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (u.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (u.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < u.sp + 5#13) = False := by simp; bv_omega
  have q5c : (u.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (u.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (u.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < u.sp + 6#13) = False := by simp; bv_omega
  have q6c : (u.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (u.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (u.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < u.sp + 7#13) = False := by simp; bv_omega
  have q7c : (u.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (u.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (u.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < u.sp + 8#13) = False := by simp; bv_omega
  have q8c : (u.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (u.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (u.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < u.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (u.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < u.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (u.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (u.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < u.sp) = False := by simp; bv_omega
  have z2 : (u.sp = 0#13) = False := by simp; bv_omega
  have z3 : (u.sp < 2#13) = False := by simp; bv_omega
  simp at hi hj
  have hr8' : r < 8#8 := hr
  have hb1 : (r >>> 1 >>> 1) + 58#8 < 64#8 := by bv_omega
  have hb2 : (r >>> 2) + 58#8 < 64#8 := by bv_omega
  have hj' : ¬ j = 32#8 := by bv_omega
  cases hsel : u.sel <;> ctl_run <;> refine ⟨?_, ?_⟩
  all_goals first
    | (below_close; done)
    | (intro i h1 h2 h3 h4 h5
       repeat (rw [Mem.read_write_ne _ _ (by
         intro e; subst e
         first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl)]))

/-- Distinct columns of a row are distinct cells of the screen copy. -/
theorem scr_inj (r k j : Byte) (hr : r < 8) (hk : k < 32) (hj : j < 32) (h : scrIdx r k = scrIdx r j) : k = j := by
  unfold scrIdx at h
  have h2 := congrArg (fun x : BitVec 13 => x.setWidth 7) h
  have e : ∀ (p : BitVec 6) (x : BitVec 7), ((p ++ x : BitVec 13)).setWidth 7 = x := by
    intro p x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]
  rw [e, e] at h2
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by bv_omega
  rcases this with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> subst h0 <;> simp at h2 <;> bv_omega

/-- `scr_clreol`'s loop at its head, from `u0` (where it began at column
`j0`) to `u` (at column `j`): columns `j0` to `j - 1` of row `r` cleared,
nothing else changed but `con_j`, `con_a`, `con_b` and `con_v`. -/
structure ClrInv (u0 u : Machine Devices) (r j0 j : Byte) : Prop where
  kernel : u.mode = false
  fetch : u.state = .fetch
  pc : u.pc = 0x3C8F
  bank : u.bank = 57
  code : u.code = u0.code
  sp : u.sp = u0.sp
  sel : u.sel = u0.sel
  page : u.page = u0.page
  epc : u.epc = u0.epc
  smode : u.smode = u0.smode
  osp : u.osp = u0.osp
  ostack : u.ostack = u0.ostack
  flash : u.dev.flash = u0.dev.flash
  xram : u.dev.xram = u0.dev.xram
  fb : u.dev.fb = u0.dev.fb
  stack : ∀ i, i < u0.sp → u.stack.read i = u0.stack.read i
  row : u.dev.sram.read 7185 = r
  col : u.dev.sram.read 7186 = j
  cells : ∀ k, j0 ≤ k → k < j → u.dev.sram.read (scrIdx r k) = 32
  frame : ∀ i, (∀ k, j0 ≤ k → k < j → i ≠ scrIdx r k) → i ≠ 7186 → i ≠ 7188 → i ≠ 7189 →
    i ≠ 7190 → u.dev.sram.read i = u0.dev.sram.read i

theorem ClrInv.start (u0 : Machine Devices) (r j0 : Byte) (hk : u0.mode = false)
    (hs : u0.state = .fetch) (hpc : u0.pc = 0x3C8F) (hb : u0.bank = 57)
    (hi : u0.dev.sram.read 7185 = r) (hj : u0.dev.sram.read 7186 = j0) : ClrInv u0 u0 r j0 j0 :=
  ⟨hk, hs, hpc, hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hi, hj,
    fun k h1 h2 => absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _), fun _ _ _ _ _ _ => rfl⟩

/-- One pass keeps the invariant, one column further. -/
theorem ClrInv.step {u0 u : Machine Devices} {r j0 j : Byte} (h : ClrInv u0 u r j0 j)
    (hc1 : CodeAt u0.code scrAddr scrCode) (hc2 : CodeAt u0.code scrloopAddr scrloopCode)
    (hsp : 2 ≤ u0.sp.toNat) (hdeep : u0.sp.toNat ≤ 8180) (hr : r < 8) (hj : j < 32)
    (hj0 : j0 ≤ j) : ClrInv u0 (run quiet 59 u) r j0 (j + 1) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
    t20⟩ :=
    clreol_step u r j h.kernel h.fetch h.pc h.bank (h.code ▸ hc1) (h.code ▸ hc2)
      (h.sp ▸ hsp) (h.sp ▸ hdeep) h.row h.col hr hj
  have hne : ∀ k, j0 ≤ k → k < j → scrIdx r k ≠ scrIdx r j := fun k _ hk e =>
    absurd (scr_inj r k j hr (by bv_omega) hj e) (by bv_omega)
  have b56 : ∀ k, scrIdx r k ≠ 7186 ∧ scrIdx r k ≠ 7188 ∧ scrIdx r k ≠ 7189 ∧ scrIdx r k ≠ 7190 :=
    fun k => ⟨scr_ne r k _ hr (Or.inl (by decide)), scr_ne r k _ hr (Or.inl (by decide)),
      scr_ne r k _ hr (Or.inl (by decide)), scr_ne r k _ hr (Or.inl (by decide))⟩
  refine ⟨t1, t2, t3, t4, t5.trans h.code, t6.trans h.sp, t7.trans h.sel, t8.trans h.page,
    t9.trans h.epc, t10.trans h.smode, t11.trans h.osp, t12.trans h.ostack, t13.trans h.flash,
    t14.trans h.xram, t15.trans h.fb, fun i hi => ?_, t18, t19, fun k hk1 hk2 => ?_,
    fun i hi a1 a2 a3 a4 => ?_⟩
  · rw [t16 i (h.sp ▸ hi)]; exact h.stack i hi
  · by_cases e : k = j
    · subst e; exact t17
    · have hk : k < j := by bv_omega
      obtain ⟨n1, n2, n3, n4⟩ := b56 k
      rw [t20 _ (hne k hk1 hk) n1 n2 n3 n4]
      exact h.cells k hk1 hk
  · have hj' : i ≠ scrIdx r j := hi j hj0 (by bv_omega)
    rw [t20 i hj' a1 a2 a3 a4]
    exact h.frame i (fun k hk1 hk2 => hi k hk1 (by bv_omega)) a1 a2 a3 a4

/-- **`scr_clreol`'s loop**, from column `j` to the end of the row: after
`59 * (32 - j)` instructions the machine is at the loop's head with every
column from `j0` cleared. -/
theorem ClrInv.loop {u0 : Machine Devices} {r j0 : Byte}
    (hc1 : CodeAt u0.code scrAddr scrCode) (hc2 : CodeAt u0.code scrloopAddr scrloopCode)
    (hsp : 2 ≤ u0.sp.toNat) (hdeep : u0.sp.toNat ≤ 8180) (hr : r < 8) :
    ∀ (m : Nat) (u : Machine Devices) (j : Byte), ClrInv u0 u r j0 j → j0 ≤ j →
      j.toNat + m = 32 → ClrInv u0 (run quiet (59 * m) u) r j0 32
  | 0, u, j, h, _, hm => by
    have : j = 32 := by apply BitVec.eq_of_toNat_eq; simp; omega
    subst this; simpa [run] using h
  | m + 1, u, j, h, hj0, hm => by
    have hj : j < 32 := by
      have : j.toNat < 32 := by omega
      exact (BitVec.lt_def).2 (by simpa using this)
    have h' := h.step hc1 hc2 hsp hdeep hr hj hj0
    have e : 59 * (m + 1) = 59 + 59 * m := by omega
    rw [e, run_add' quiet 59 (59 * m)]
    exact ClrInv.loop hc1 hc2 hsp hdeep hr m _ (j + 1) h' (by bv_omega)
      (by have := j.isLt; simp [BitVec.toNat_add]; omega)

end Devices
