import Gp8.Fs.Replace

/-!
# GPFS crash safety, part 7: deleting a file

`f_delete` (`sys_fdelete` in `kernel/fscalls.asm`) kills the entry, then
erases its chain (`deleteOps`).

* `delete_atomic`: with a RESET after any number of its writes, every file
  reads as before, or the file is gone and every other file reads as
  before.
* `delete_repair`, `delete_crash`: every RESET point is repairable, and
  after the repair the file system is well formed with one of those two
  views.

The kill comes first, so from the first write on the file is gone, and the
erases touch only its own sectors, which no other file reaches.

The section on killing a slot is also used by `Fs.Rename`.
-/

namespace GpFs

/-! ## Killing a slot -/

theorem apply_kill (f : Flash) (i : Nat) :
    (apply f (.kill i)).secs = f.secs ∧
    (∀ j, j ≠ i → (apply f (.kill i)).slots j = f.slots j) ∧
    (apply f (.kill i)).slots i = { f.slots i with state := .dead } := by
  refine ⟨rfl, fun j hj => ?_, ?_⟩ <;>
    simp [apply, Prim.sec, Prim.slot, Prim.onSlot, upd, *]

theorem holds_kill {f : Flash} {i x j : Nat} :
    holds (apply f (.kill i)) x j ↔ holds f x j ∧ j ≠ i := by
  obtain ⟨-, h2, h3⟩ := apply_kill f i
  by_cases e : j = i
  · subst e; simp [holds, h3]
  · simp [holds, h2 j e, e]

/-- Killing a slot that is no file's winner changes no file. -/
theorem view_kill {g : Flash} {i : Nat} (h : ∀ y, winner g y ≠ some i) :
    view (apply g (.kill i)) = view g := by
  funext y
  have hw : winner (apply g (.kill i)) y = winner g y := by
    cases hw : winner g y with
    | some w =>
      have hwi : w ≠ i := fun e => h y (e ▸ hw)
      obtain ⟨hwn, hh⟩ := mem_of_winner hw
      apply winner_eq_of_last hwn (holds_kill.mpr ⟨hh, hwi⟩)
      intro j hj hh'
      exact winner_last hw hj (holds_kill.mp hh').1
    | none =>
      cases hw' : winner (apply g (.kill i)) y with
      | none => rfl
      | some w =>
        obtain ⟨hwn, hh⟩ := mem_of_winner hw'
        obtain ⟨v, hv⟩ := winner_isSome hwn (holds_kill.mp hh).1
        rw [hw] at hv; cases hv
  unfold view
  rw [hw]
  cases hw' : winner g y with
  | none => rfl
  | some w =>
    have hwi : w ≠ i := fun e => h y (e ▸ hw')
    obtain ⟨h1, h2, -⟩ := apply_kill g i
    simp [fileAt, contents, h1, h2 w hwi]

/-! ## Deleting -/

/-- The view without file `x`. -/
def deleted (v : Nat → Option FileV) (x : Nat) : Nat → Option FileV :=
  fun y => if y = x then none else v y

/-- **Deleting a file is atomic.** File `x`, in slot `i`, is deleted.
After any number `k` of the kernel's writes, every file reads as before,
or file `x` is gone and every other file reads as before. -/
theorem delete_atomic (f : Flash) (hinv : Inv f) (x i : Nat) (hi : i < nSlots)
    (hx : holds f x i) (k : Nat) :
    view (run f ((deleteOps i (chainOf f i)).take k)) = view f ∨
      view (run f ((deleteOps i (chainOf f i)).take k)) = deleted (view f) x := by
  cases k with
  | zero => left; rfl
  | succ k =>
    right
    simp only [deleteOps, List.take_succ_cons, run_cons, ← List.map_take]
    obtain ⟨a1, a2, a3⟩ := apply_kill f i
    generalize hf1 : apply f (.kill i) = f1 at a1 a2 a3
    have hk : ∀ y j, holds f1 y j ↔ holds f y j ∧ j ≠ i := fun y j => by
      rw [← hf1]; exact holds_kill
    -- after the kill: x has no entry, the others are as they were
    have hw1 : ∀ y, winner f1 y = if y = x then none else winner f y := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp only [ite_true]
        cases hw : winner f1 y with
        | none => rfl
        | some w =>
          obtain ⟨hwn, hh⟩ := mem_of_winner hw
          obtain ⟨hh, hwi⟩ := (hk y w).mp hh
          exact absurd (hinv.unique y w i hwn hi hh hx) hwi
      · simp only [hy, ite_false]
        apply winner_congr
        intro j
        rw [hk]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, fun e => hy ?_⟩
          subst e
          exact Option.some.inj (h.2.symm.trans hx.2)
    -- the erases: no winner's chain meets the file's
    obtain ⟨e1, e2⟩ := run_erases f1 ((chainOf f i).take k)
    have hv : view (run f1 (((chainOf f i).take k).map Prim.erase)) = view f1 := by
      apply view_frame' e1
      intro y w hw
      rw [hw1 y] at hw
      by_cases hy : y = x
      · simp [hy] at hw
      · simp only [hy, ite_false] at hw
        obtain ⟨hwn, hh⟩ := mem_of_winner hw
        have hwi : w ≠ i := by
          intro e; subst e; exact hy (Option.some.inj (hh.2.symm.trans hx.2))
        have hc : chainOf f1 w = chainOf f w := by unfold chainOf; rw [a1, a2 w hwi]
        rw [hc, a2 w hwi, a1]
        refine ⟨(hinv.chain w hwn hh.1).1, fun s hs => ?_⟩
        rw [e2 s, a1]
        have : s ∉ (chainOf f i).take k := fun hm =>
          hinv.disjoint w i hwn hi hh.1 hx.1 hwi s hs (List.mem_of_mem_take hm)
        simp [this]
    rw [hv]
    funext y
    unfold deleted view
    rw [hw1 y]
    by_cases hy : y = x
    · simp [hy]
    · simp only [hy, ite_false]
      cases hw : winner f y with
      | none => rfl
      | some w =>
        obtain ⟨-, hh⟩ := mem_of_winner hw
        have hwi : w ≠ i := by
          intro e; subst e; exact hy (Option.some.inj (hh.2.symm.trans hx.2))
        simp [fileAt, contents, a1, a2 w hwi]

/-- **The repair after a RESET in a delete.** Every RESET point of
`delete_atomic` is repairable. -/
theorem delete_repair (f : Flash) (hinv : Inv f) (x i : Nat) (hi : i < nSlots)
    (hx : holds f x i) (k : Nat) :
    Repairable (run f ((deleteOps i (chainOf f i)).take k)) := by
  cases k with
  | zero => exact hinv.repairable
  | succ k =>
    simp only [deleteOps, List.take_succ_cons, run_cons, ← List.map_take]
    obtain ⟨a1, a2, a3⟩ := apply_kill f i
    obtain ⟨e1, e2⟩ := run_erases (apply f (.kill i)) ((chainOf f i).take k)
    generalize run (apply f (.kill i)) (((chainOf f i).take k).map Prim.erase) = g at e1 e2
    have hgi : ∀ w, live g w → w ≠ i ∧ live f w ∧ g.slots w = f.slots w := by
      intro w hl
      by_cases e : w = i
      · subst e; simp [live, e1, a3] at hl
      · have hs : g.slots w = f.slots w := by rw [e1, a2 w e]
        refine ⟨e, ?_, hs⟩
        unfold live at hl ⊢
        rw [hs] at hl
        exact hl
    apply repairable_map hinv id
    · intro w hw hl _
      obtain ⟨-, h2, h3⟩ := hgi w hl
      exact ⟨hw, h2, by rw [h3]; rfl⟩
    · intro _ _ _ _ _ _ _ _ e; exact e
    · intro w hw hl _ s hs
      obtain ⟨h1, h2, -⟩ := hgi w hl
      rw [e2 s, a1]
      have : s ∉ (chainOf f i).take k := fun hm =>
        hinv.disjoint w i hw hi h2 hx.1 h1 s hs (List.mem_of_mem_take hm)
      simp [this]
    · intro s hs
      rw [e2 s, a1] at hs
      split at hs
      · simp at hs
      · exact hs

/-- **Deleting a file, with a RESET anywhere in it.** After any number `k`
of the kernel's writes and then the repair, the file system is well formed
again, and every file reads as before, or file `x` is gone and every other
file reads as before. -/
theorem delete_crash (f : Flash) (hinv : Inv f) (x i : Nat) (hi : i < nSlots)
    (hx : holds f x i) (k : Nat) :
    let g := repair (run f ((deleteOps i (chainOf f i)).take k))
    Inv g ∧ (view g = view f ∨ view g = deleted (view f) x) := by
  intro g
  obtain ⟨h1, h2⟩ := repair_ok _ (delete_repair f hinv x i hi hx k)
  exact ⟨h1, by simp only [g, h2]; exact delete_atomic f hinv x i hi hx k⟩

end GpFs
