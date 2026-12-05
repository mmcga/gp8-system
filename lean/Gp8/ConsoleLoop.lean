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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **`scr_clreol` called from ESC K, to `con_byte`'s return.** From the loop's
head `U0`, entered from ESC K (the return into `con_escape` on the stack
above `con_byte`'s), the loop clears row `r` from column `col` and the two
returns bring the machine back to `con_put` (`ConExit`). -/
theorem esck_finish (s U0 : Machine Devices) (r col : Byte) (hr : r < 8) (hc : col < 32)
    (hE : ConEntry s) (hctl : CodeAt s.code conctlAddr conctlCode)
    (hl : CodeAt s.code scrloopAddr scrloopCode)
    (f1 : U0.mode = false) (f2 : U0.state = .fetch) (f3 : U0.pc = 0x3C8F) (f4 : U0.bank = 57)
    (f5 : U0.code = s.code) (f6 : U0.sp = s.sp + 2) (f7 : U0.stack.read s.sp = 0x3B)
    (f8 : U0.stack.read (s.sp + 1) = 0x49) (f9 : ∀ i, i < s.sp → U0.stack.read i = s.stack.read i)
    (f10 : U0.sel = s.sel) (f11 : U0.page = s.page) (f12 : U0.epc = s.epc)
    (f13 : U0.smode = s.smode) (f14 : U0.osp = s.osp) (f15 : U0.ostack = s.ostack)
    (f16 : U0.dev.flash = s.dev.flash) (f17 : U0.dev.xram = s.dev.xram) (f18 : U0.dev.fb = s.dev.fb)
    (f20 : U0.dev.sram.read 7185 = r) (f21 : U0.dev.sram.read 7186 = col)
    (f22 : ∀ i : BitVec 13, i >>> 7 ≠ 56 → U0.dev.sram.read i = s.dev.sram.read i)
    (f23 : U0.dev.sram.read 7178 = s.dev.sram.read 7178)
    (f24 : U0.dev.sram.read 7179 = s.dev.sram.read 7179)
    (f25 : U0.dev.sram.read 7180 = s.dev.sram.read 7180) :
    ConExit s (run quiet 9 (run quiet (59 * (32 - col.toNat)) U0)) ∧
      (∀ k, col ≤ k → k < 32 →
        (run quiet 9 (run quiet (59 * (32 - col.toNat)) U0)).dev.sram.read (scrIdx r k) = 32) ∧
      (∀ i, (∀ k, col ≤ k → k < 32 → i ≠ scrIdx r k) → i ≠ 7186 → i ≠ 7188 → i ≠ 7189 →
        i ≠ 7190 →
        (run quiet 9 (run quiet (59 * (32 - col.toNat)) U0)).dev.sram.read i = U0.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := hE
  have hV := ClrInv.loop (u0 := U0) (r := r) (j0 := col) (f5 ▸ h6) (f5 ▸ hl)
    (by rw [f6]; bv_omega) (by rw [f6]; bv_omega) hr (32 - col.toNat) U0 col
    (ClrInv.start U0 r col f1 f2 f3 f4 f20 f21) (BitVec.le_refl _)
    (by have : col.toNat < 32 := by bv_omega
        omega)
  generalize run quiet (59 * (32 - col.toNat)) U0 = V at hV ⊢
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19,
    v20⟩ := hV
  rw [f5] at v5
  rw [f6] at v6
  have l0 : s.sp + 1 < s.sp + 2 := by bv_omega
  have l1 : s.sp < s.sp + 2 := by bv_omega
  have l2 : s.sp - 1 < s.sp := by bv_omega
  have l3 : s.sp - 2 < s.sp := by bv_omega
  have w0 : V.stack.read (s.sp + 1) = 0x49 := by rw [v16 _ (f6 ▸ l0)]; exact f8
  have w1 : V.stack.read s.sp = 0x3B := by rw [v16 _ (f6 ▸ l1)]; exact f7
  have w2 : V.stack.read (s.sp - 1) = 0x73 := by
    rw [v16 _ (f6 ▸ (Nat.lt_trans l2 l1 |> fun h => h)), f9 _ l2]; exact hret1
  have w3 : V.stack.read (s.sp - 2) = 0x39 := by
    rw [v16 _ (f6 ▸ (Nat.lt_trans l3 l1 |> fun h => h)), f9 _ l3]; exact hret0
  have keep : ∀ i : BitVec 13, (i >>> 7 = 56#13 ∨ i >>> 7 = 0#13) → i ≠ 7186 → i ≠ 7188 →
      i ≠ 7189 → i ≠ 7190 → V.dev.sram.read i = U0.dev.sram.read i :=
    fun i hb a1 a2 a3 a4 => v20 i (fun k _ _ e => scr_ne r k i hr hb e.symm) a1 a2 a3 a4
  have g112 : V.dev.sram.read 112 = s.dev.sram.read 112 := by
    rw [keep 112 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)]
    exact f22 112 (by decide)
  have g118 : V.dev.sram.read 118 = s.dev.sram.read 118 := by
    rw [keep 118 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)]
    exact f22 118 (by decide)
  have g7178 : V.dev.sram.read 7178 = s.dev.sram.read 7178 := by
    rw [keep 7178 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)]; exact f23
  have g7179 : V.dev.sram.read 7179 = s.dev.sram.read 7179 := by
    rw [keep 7179 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)]; exact f24
  have g7180 : V.dev.sram.read 7180 = s.dev.sram.read 7180 := by
    rw [keep 7180 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)]; exact f25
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
  simp only [BitVec.sub_eq_add_neg] at w2 w3
  simp at w0 w1 w2 w3 v18
  have vs : ∀ i, i < s.sp → V.stack.read i = s.stack.read i := fun i hi =>
    (v16 i (f6 ▸ (Nat.lt_trans hi l1 |> fun h => h))).trans (f9 i hi)
  clear f7 f8 f9 v16 keep
  rw [conExit_iff]
  cases hsel : s.sel <;> ctl_run <;>
  exact ⟨⟨⟨g112, g118, g7178, g7179, g7180⟩, fun i hi => vs i (by bv_omega)⟩,
    fun k a b => v19 k a b, fun i hi a1 a2 a3 a4 => v20 i hi a1 a2 a3 a4⟩


/-- ESC K put together from its prefix (`P` instructions to the loop's head,
whatever they were) and `esck_finish`. -/
theorem esck_assemble (s : Machine Devices) (P : Nat) (r col : Byte) (hr : r < 8) (hc : col < 32)
    (hE : ConEntry s) (hctl : CodeAt s.code conctlAddr conctlCode)
    (hl : CodeAt s.code scrloopAddr scrloopCode)
    (f1 : (run quiet P s).mode = false) (f2 : (run quiet P s).state = .fetch)
    (f3 : (run quiet P s).pc = 0x3C8F) (f4 : (run quiet P s).bank = 57)
    (f5 : (run quiet P s).code = s.code) (f6 : (run quiet P s).sp = s.sp + 2)
    (f7 : (run quiet P s).stack.read s.sp = 0x3B) (f8 : (run quiet P s).stack.read (s.sp + 1) = 0x49)
    (f9 : ∀ i, i < s.sp → (run quiet P s).stack.read i = s.stack.read i)
    (f10 : (run quiet P s).sel = s.sel) (f11 : (run quiet P s).page = s.page)
    (f12 : (run quiet P s).epc = s.epc) (f13 : (run quiet P s).smode = s.smode)
    (f14 : (run quiet P s).osp = s.osp) (f15 : (run quiet P s).ostack = s.ostack)
    (f16 : (run quiet P s).dev.flash = s.dev.flash) (f17 : (run quiet P s).dev.xram = s.dev.xram)
    (f18 : (run quiet P s).dev.fb = s.dev.fb)
    (f20 : (run quiet P s).dev.sram.read 7185 = r) (f21 : (run quiet P s).dev.sram.read 7186 = col)
    (f22 : ∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet P s).dev.sram.read i = s.dev.sram.read i)
    (f23 : (run quiet P s).dev.sram.read 7178 = s.dev.sram.read 7178)
    (f24 : (run quiet P s).dev.sram.read 7179 = s.dev.sram.read 7179)
    (f25 : (run quiet P s).dev.sram.read 7180 = s.dev.sram.read 7180)
    (e0 : (run quiet P s).dev.sram.read 7173 = 0) (e1 : (run quiet P s).dev.sram.read 7171 = r)
    (e2 : (run quiet P s).dev.sram.read 7172 = col) :
    ∃ n, ConExit s (run quiet n s) ∧
      (∀ k, col ≤ k → k < 32 → (run quiet n s).dev.sram.read (scrIdx r k) = 32) ∧
      (run quiet n s).dev.sram.read 7173 = 0 ∧ (run quiet n s).dev.sram.read 7171 = r ∧
      (run quiet n s).dev.sram.read 7172 = col ∧
      (∀ i : BitVec 13, (∀ k, col ≤ k → k < 32 → i ≠ scrIdx r k) → i >>> 7 ≠ 56 →
        (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨x1, x2, x3⟩ := esck_finish s (run quiet P s) r col hr hc hE hctl hl f1 f2 f3 f4 f5 f6 f7 f8
    f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f20 f21 f22 f23 f24 f25
  refine ⟨P + 59 * (32 - col.toNat) + 9, ?_⟩
  rw [run_add' quiet (P + 59 * (32 - col.toNat)) 9, run_add' quiet P]
  have nc : ∀ i : BitVec 13, (i >>> 7 = 56#13 ∨ i >>> 7 = 0#13) →
      ∀ k, col ≤ k → k < 32 → i ≠ scrIdx r k := fun i hb k _ _ e => scr_ne r k i hr hb e.symm
  refine ⟨x1, x2, ?_, ?_, ?_, fun i hi hb => ?_⟩
  · rw [x3 7173 (nc _ (Or.inl (by decide))) (by decide) (by decide) (by decide) (by decide)]; exact e0
  · rw [x3 7171 (nc _ (Or.inl (by decide))) (by decide) (by decide) (by decide) (by decide)]; exact e1
  · rw [x3 7172 (nc _ (Or.inl (by decide))) (by decide) (by decide) (by decide) (by decide)]; exact e2
  · rw [x3 i hi (fun e => hb (by subst e; decide)) (fun e => hb (by subst e; decide))
      (fun e => hb (by subst e; decide)) (fun e => hb (by subst e; decide))]
    exact f22 i hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **ESC K**, with no wrap pending: the display gets ESC K (after its cursor is
put at the console's), the screen copy's row is cleared from the cursor to its
end, and the sequence ends. No SRAM cell outside the console's block changes
but those cells. (With a wrap pending, ESC K does nothing but end the
sequence.) -/
theorem conbyte_esc_k (s : Machine Devices) (r col lrow lcol : Byte) (h : ConEntry s)
    (hctl : CodeAt s.code conctlAddr conctlCode) (hl : CodeAt s.code scrloopAddr scrloopCode)
    (hch : s.dev.sram.read 7177 = 75) (hesc : s.dev.sram.read 7173 = 1)
    (hcap : s.dev.sram.read 7181 = 0) (hpend : s.dev.sram.read 7170 = 0)
    (hrow : s.dev.sram.read 7168 = r) (hcol : s.dev.sram.read 7169 = col)
    (hlrow : s.dev.sram.read 7171 = lrow) (hlcol : s.dev.sram.read 7172 = lcol)
    (hr8 : r < 8) (hc32 : col < 32) (hroom : Room 6 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (∀ k, col ≤ k → k < 32 → (run quiet n s).dev.sram.read (scrIdx r k) = 32) ∧
      (run quiet n s).dev.sram.read 7173 = 0 ∧ (run quiet n s).dev.sram.read 7171 = r ∧
      (run quiet n s).dev.sram.read 7172 = col ∧
      (∀ i : BitVec 13, (∀ k, col ≤ k → k < 32 → i ≠ scrIdx r k) → i >>> 7 ≠ 56 →
        (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  have hE := h
  have hctl' := hctl
  have hl' := hl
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
  simp at hret0 hret1 hch hesc hcap hpend hrow hcol hlrow hlcol
  have r5 : Room 5 s.dev := Room.down hroom
  have r4 : Room 4 s.dev := Room.down r5
  have r3 : Room 3 s.dev := Room.down r4
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  by_cases y1 : lrow = r
  · by_cases y2 : lcol = col
    · cases hsel : s.sel
      · have F : (run quiet 65 s).mode = false ∧
            (run quiet 65 s).state = .fetch ∧
            (run quiet 65 s).pc = 0x3C8F ∧
            (run quiet 65 s).bank = 57 ∧
            (run quiet 65 s).code = s.code ∧
            (run quiet 65 s).sp = s.sp + 2 ∧
            (run quiet 65 s).stack.read s.sp = 0x3B ∧
            (run quiet 65 s).stack.read (s.sp + 1) = 0x49 ∧
            (∀ i, i < s.sp → (run quiet 65 s).stack.read i = s.stack.read i) ∧
            (run quiet 65 s).sel = s.sel ∧
            (run quiet 65 s).page = s.page ∧
            (run quiet 65 s).epc = s.epc ∧
            (run quiet 65 s).smode = s.smode ∧
            (run quiet 65 s).osp = s.osp ∧
            (run quiet 65 s).ostack = s.ostack ∧
            (run quiet 65 s).dev.flash = s.dev.flash ∧
            (run quiet 65 s).dev.xram = s.dev.xram ∧
            (run quiet 65 s).dev.fb = s.dev.fb ∧
            (run quiet 65 s).dev.sram.read 7185 = r ∧
            (run quiet 65 s).dev.sram.read 7186 = col ∧
            (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet 65 s).dev.sram.read i = s.dev.sram.read i) ∧
            (run quiet 65 s).dev.sram.read 7178 = s.dev.sram.read 7178 ∧
            (run quiet 65 s).dev.sram.read 7179 = s.dev.sram.read 7179 ∧
            (run quiet 65 s).dev.sram.read 7180 = s.dev.sram.read 7180 ∧
            (run quiet 65 s).dev.sram.read 7173 = 0 ∧
            (run quiet 65 s).dev.sram.read 7171 = r ∧
            (run quiet 65 s).dev.sram.read 7172 = col := by
          ctl_run
          all_goals first
            | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) | (ctl_frame; done))
            | (below_close; done)
            | (ctl_frame; done)
        obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26⟩ := F
        exact esck_assemble s 65 r col hr8 hc32 hE hctl' hl' f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
      · have F : (run quiet 65 s).mode = false ∧
            (run quiet 65 s).state = .fetch ∧
            (run quiet 65 s).pc = 0x3C8F ∧
            (run quiet 65 s).bank = 57 ∧
            (run quiet 65 s).code = s.code ∧
            (run quiet 65 s).sp = s.sp + 2 ∧
            (run quiet 65 s).stack.read s.sp = 0x3B ∧
            (run quiet 65 s).stack.read (s.sp + 1) = 0x49 ∧
            (∀ i, i < s.sp → (run quiet 65 s).stack.read i = s.stack.read i) ∧
            (run quiet 65 s).sel = s.sel ∧
            (run quiet 65 s).page = s.page ∧
            (run quiet 65 s).epc = s.epc ∧
            (run quiet 65 s).smode = s.smode ∧
            (run quiet 65 s).osp = s.osp ∧
            (run quiet 65 s).ostack = s.ostack ∧
            (run quiet 65 s).dev.flash = s.dev.flash ∧
            (run quiet 65 s).dev.xram = s.dev.xram ∧
            (run quiet 65 s).dev.fb = s.dev.fb ∧
            (run quiet 65 s).dev.sram.read 7185 = r ∧
            (run quiet 65 s).dev.sram.read 7186 = col ∧
            (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet 65 s).dev.sram.read i = s.dev.sram.read i) ∧
            (run quiet 65 s).dev.sram.read 7178 = s.dev.sram.read 7178 ∧
            (run quiet 65 s).dev.sram.read 7179 = s.dev.sram.read 7179 ∧
            (run quiet 65 s).dev.sram.read 7180 = s.dev.sram.read 7180 ∧
            (run quiet 65 s).dev.sram.read 7173 = 0 ∧
            (run quiet 65 s).dev.sram.read 7171 = r ∧
            (run quiet 65 s).dev.sram.read 7172 = col := by
          ctl_run
          all_goals first
            | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) | (ctl_frame; done))
            | (below_close; done)
            | (ctl_frame; done)
        obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26⟩ := F
        exact esck_assemble s 65 r col hr8 hc32 hE hctl' hl' f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
    · cases hsel : s.sel
      · have F : (run quiet 79 s).mode = false ∧
            (run quiet 79 s).state = .fetch ∧
            (run quiet 79 s).pc = 0x3C8F ∧
            (run quiet 79 s).bank = 57 ∧
            (run quiet 79 s).code = s.code ∧
            (run quiet 79 s).sp = s.sp + 2 ∧
            (run quiet 79 s).stack.read s.sp = 0x3B ∧
            (run quiet 79 s).stack.read (s.sp + 1) = 0x49 ∧
            (∀ i, i < s.sp → (run quiet 79 s).stack.read i = s.stack.read i) ∧
            (run quiet 79 s).sel = s.sel ∧
            (run quiet 79 s).page = s.page ∧
            (run quiet 79 s).epc = s.epc ∧
            (run quiet 79 s).smode = s.smode ∧
            (run quiet 79 s).osp = s.osp ∧
            (run quiet 79 s).ostack = s.ostack ∧
            (run quiet 79 s).dev.flash = s.dev.flash ∧
            (run quiet 79 s).dev.xram = s.dev.xram ∧
            (run quiet 79 s).dev.fb = s.dev.fb ∧
            (run quiet 79 s).dev.sram.read 7185 = r ∧
            (run quiet 79 s).dev.sram.read 7186 = col ∧
            (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet 79 s).dev.sram.read i = s.dev.sram.read i) ∧
            (run quiet 79 s).dev.sram.read 7178 = s.dev.sram.read 7178 ∧
            (run quiet 79 s).dev.sram.read 7179 = s.dev.sram.read 7179 ∧
            (run quiet 79 s).dev.sram.read 7180 = s.dev.sram.read 7180 ∧
            (run quiet 79 s).dev.sram.read 7173 = 0 ∧
            (run quiet 79 s).dev.sram.read 7171 = r ∧
            (run quiet 79 s).dev.sram.read 7172 = col := by
          ctl_run
          all_goals first
            | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) | (ctl_frame; done))
            | (below_close; done)
            | (ctl_frame; done)
        obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26⟩ := F
        exact esck_assemble s 79 r col hr8 hc32 hE hctl' hl' f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
      · have F : (run quiet 79 s).mode = false ∧
            (run quiet 79 s).state = .fetch ∧
            (run quiet 79 s).pc = 0x3C8F ∧
            (run quiet 79 s).bank = 57 ∧
            (run quiet 79 s).code = s.code ∧
            (run quiet 79 s).sp = s.sp + 2 ∧
            (run quiet 79 s).stack.read s.sp = 0x3B ∧
            (run quiet 79 s).stack.read (s.sp + 1) = 0x49 ∧
            (∀ i, i < s.sp → (run quiet 79 s).stack.read i = s.stack.read i) ∧
            (run quiet 79 s).sel = s.sel ∧
            (run quiet 79 s).page = s.page ∧
            (run quiet 79 s).epc = s.epc ∧
            (run quiet 79 s).smode = s.smode ∧
            (run quiet 79 s).osp = s.osp ∧
            (run quiet 79 s).ostack = s.ostack ∧
            (run quiet 79 s).dev.flash = s.dev.flash ∧
            (run quiet 79 s).dev.xram = s.dev.xram ∧
            (run quiet 79 s).dev.fb = s.dev.fb ∧
            (run quiet 79 s).dev.sram.read 7185 = r ∧
            (run quiet 79 s).dev.sram.read 7186 = col ∧
            (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet 79 s).dev.sram.read i = s.dev.sram.read i) ∧
            (run quiet 79 s).dev.sram.read 7178 = s.dev.sram.read 7178 ∧
            (run quiet 79 s).dev.sram.read 7179 = s.dev.sram.read 7179 ∧
            (run quiet 79 s).dev.sram.read 7180 = s.dev.sram.read 7180 ∧
            (run quiet 79 s).dev.sram.read 7173 = 0 ∧
            (run quiet 79 s).dev.sram.read 7171 = r ∧
            (run quiet 79 s).dev.sram.read 7172 = col := by
          ctl_run
          all_goals first
            | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) | (ctl_frame; done))
            | (below_close; done)
            | (ctl_frame; done)
        obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26⟩ := F
        exact esck_assemble s 79 r col hr8 hc32 hE hctl' hl' f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  · cases hsel : s.sel
    · have F : (run quiet 79 s).mode = false ∧
          (run quiet 79 s).state = .fetch ∧
          (run quiet 79 s).pc = 0x3C8F ∧
          (run quiet 79 s).bank = 57 ∧
          (run quiet 79 s).code = s.code ∧
          (run quiet 79 s).sp = s.sp + 2 ∧
          (run quiet 79 s).stack.read s.sp = 0x3B ∧
          (run quiet 79 s).stack.read (s.sp + 1) = 0x49 ∧
          (∀ i, i < s.sp → (run quiet 79 s).stack.read i = s.stack.read i) ∧
          (run quiet 79 s).sel = s.sel ∧
          (run quiet 79 s).page = s.page ∧
          (run quiet 79 s).epc = s.epc ∧
          (run quiet 79 s).smode = s.smode ∧
          (run quiet 79 s).osp = s.osp ∧
          (run quiet 79 s).ostack = s.ostack ∧
          (run quiet 79 s).dev.flash = s.dev.flash ∧
          (run quiet 79 s).dev.xram = s.dev.xram ∧
          (run quiet 79 s).dev.fb = s.dev.fb ∧
          (run quiet 79 s).dev.sram.read 7185 = r ∧
          (run quiet 79 s).dev.sram.read 7186 = col ∧
          (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet 79 s).dev.sram.read i = s.dev.sram.read i) ∧
          (run quiet 79 s).dev.sram.read 7178 = s.dev.sram.read 7178 ∧
          (run quiet 79 s).dev.sram.read 7179 = s.dev.sram.read 7179 ∧
          (run quiet 79 s).dev.sram.read 7180 = s.dev.sram.read 7180 ∧
          (run quiet 79 s).dev.sram.read 7173 = 0 ∧
          (run quiet 79 s).dev.sram.read 7171 = r ∧
          (run quiet 79 s).dev.sram.read 7172 = col := by
        ctl_run
        all_goals first
          | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) | (ctl_frame; done))
          | (below_close; done)
          | (ctl_frame; done)
      obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26⟩ := F
      exact esck_assemble s 79 r col hr8 hc32 hE hctl' hl' f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
    · have F : (run quiet 79 s).mode = false ∧
          (run quiet 79 s).state = .fetch ∧
          (run quiet 79 s).pc = 0x3C8F ∧
          (run quiet 79 s).bank = 57 ∧
          (run quiet 79 s).code = s.code ∧
          (run quiet 79 s).sp = s.sp + 2 ∧
          (run quiet 79 s).stack.read s.sp = 0x3B ∧
          (run quiet 79 s).stack.read (s.sp + 1) = 0x49 ∧
          (∀ i, i < s.sp → (run quiet 79 s).stack.read i = s.stack.read i) ∧
          (run quiet 79 s).sel = s.sel ∧
          (run quiet 79 s).page = s.page ∧
          (run quiet 79 s).epc = s.epc ∧
          (run quiet 79 s).smode = s.smode ∧
          (run quiet 79 s).osp = s.osp ∧
          (run quiet 79 s).ostack = s.ostack ∧
          (run quiet 79 s).dev.flash = s.dev.flash ∧
          (run quiet 79 s).dev.xram = s.dev.xram ∧
          (run quiet 79 s).dev.fb = s.dev.fb ∧
          (run quiet 79 s).dev.sram.read 7185 = r ∧
          (run quiet 79 s).dev.sram.read 7186 = col ∧
          (∀ i : BitVec 13, i >>> 7 ≠ 56 → (run quiet 79 s).dev.sram.read i = s.dev.sram.read i) ∧
          (run quiet 79 s).dev.sram.read 7178 = s.dev.sram.read 7178 ∧
          (run quiet 79 s).dev.sram.read 7179 = s.dev.sram.read 7179 ∧
          (run quiet 79 s).dev.sram.read 7180 = s.dev.sram.read 7180 ∧
          (run quiet 79 s).dev.sram.read 7173 = 0 ∧
          (run quiet 79 s).dev.sram.read 7171 = r ∧
          (run quiet 79 s).dev.sram.read 7172 = col := by
        ctl_run
        all_goals first
          | (refine ⟨?_, ?_⟩ <;> first | (below_close; done) | (ctl_frame; done))
          | (below_close; done)
          | (ctl_frame; done)
      obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26⟩ := F
      exact esck_assemble s 79 r col hr8 hc32 hE hctl' hl' f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
end Devices
