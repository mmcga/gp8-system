import Gp8.Fs.Delete

/-!
# GPFS crash safety, part 8: renaming a file

`f_rename` (`sys_frename` in `kernel/fscalls.asm`) writes a new entry with
the old one's id, type and first sector and the new parent and name, then
kills the old entry (`renameOps`). The data stays where it is.

* `rename_atomic`: with a RESET after any number of its writes, every file
  reads as before, or the file has its new parent and name (and its old
  type and data) and every other file reads as before.
* `rename_repair`, `rename_crash`: every RESET point is repairable, and
  after the repair the file system is well formed with one of those two
  views.

Between the new entry's state and the kill, two live entries hold the
file and both reach the same chain; the later one wins (`fs_dedup`), and
the repair kills the earlier one, so the chain is not erased.
-/

namespace GpFs

/-- The view with file `x` moved to `parent` and `name`. -/
def renamed (v : Nat → Option FileV) (x parent : Nat) (name : String) : Nat → Option FileV :=
  fun y => if y = x then (v x).map fun fv => { fv with parent := parent, name := name } else v y

/-- **Renaming a file is atomic.** File `x`, in slot `i` (of type `ty`), is
renamed to `P`/`N`, its new entry going into the unused slot `j` after
`i`. After any number `k` of the kernel's writes, every file reads as
before, or file `x` reads with parent `P` and name `N`, its type and data
unchanged, and every other file as before. -/
theorem rename_atomic (f : Flash) (hinv : Inv f) (x i j P : Nat) (ty : FType) (N : String)
    (hi : i < nSlots) (hj : j < nSlots) (hij : i < j) (hx : holds f x i)
    (hty : (f.slots i).type = some ty) (hslot : f.slots j = {}) (k : Nat) :
    view (run f ((renameOps i j x P ty N (f.slots i).first).take k)) = view f ∨
      view (run f ((renameOps i j x P ty N (f.slots i).first).take k)) =
        renamed (view f) x P N := by
  unfold renameOps
  have hwin : winner f x = some i := by
    apply winner_eq_of_last hi hx
    intro i' hi' hh; have := hinv.unique x i' i hi' hi hh hx; omega
  obtain ⟨n1, n2, n3⟩ := newEntry_slot f j x P ty N (f.slots i).first hslot
  generalize hg2 : run f (newEntry j x P ty N (f.slots i).first) = g2 at n1 n2 n3
  -- the new entry is live: it wins
  have hw2 : ∀ y, winner g2 y = if y = x then some j else winner f y := by
    intro y
    by_cases hy : y = x
    · subst hy
      simp only [ite_true]
      apply winner_eq_of_last hj (by simp [holds, n1])
      intro i' hi' hh
      by_cases e : i' = j
      · omega
      · have : holds f y i' := by
          simp only [holds] at hh ⊢; rw [n2 i' e] at hh; exact hh
        rw [hinv.unique y i' i hi' hi this hx]; omega
    · simp only [hy, ite_false]
      apply winner_congr
      intro i'
      by_cases e : i' = j
      · subst e; simp [holds, n1, hslot]; exact fun h => hy h.symm
      · simp [holds, n2 i' e]
  have hv2 : view g2 = renamed (view f) x P N := by
    funext y
    unfold renamed view
    rw [hw2 y]
    by_cases hy : y = x
    · subst hy
      simp [hwin, fileAt, n1, contents, n3, hty]
    · simp only [hy, ite_false]
      cases hw : winner f y with
      | none => rfl
      | some w =>
        have e : w ≠ j := by
          intro e; subst e; have := (mem_of_winner hw).2.1; simp [hslot] at this
        simp [fileAt, contents, n2 w e, n3]
  -- the old entry killed: it is no file's winner
  have hv3 : view (apply g2 (.kill i)) = view g2 := by
    apply view_kill
    intro y hw
    rw [hw2 y] at hw
    by_cases hy : y = x
    · simp only [hy, ite_true, Option.some.injEq] at hw; omega
    · simp only [hy, ite_false] at hw
      exact hy (Option.some.inj ((mem_of_winner hw).2.2.symm.trans hx.2))
  -- the RESET point
  obtain ⟨E0, hE, hE0⟩ := newEntry_split j x P ty N (f.slots i).first
  rw [run_take_append]
  split
  · rw [hE, run_take_append]
    split
    · left
      obtain ⟨r1, r2, r3⟩ := run_fields f j (E0.take _) (fun p hp => hE0 p (List.mem_of_mem_take hp))
      apply view_slot_frame j r1 r2
      · rw [hslot]; simp
      · rw [r3, hslot]; simp
    · right
      rw [List.take_of_length_le (by simp only [List.length_singleton]; omega)]
      rw [← run_append, ← hE, hg2]
      exact hv2
  · right
    rcases Nat.eq_zero_or_pos (k - (newEntry j x P ty N (f.slots i).first).length) with h0 | h0
    · rw [h0]; simp only [List.take_zero, run_nil]; rw [hg2]; exact hv2
    · rw [List.take_of_length_le (by simp only [List.length_singleton]; omega), hg2]
      simp only [run_cons, run_nil]
      rw [hv3]; exact hv2

/-- **The repair after a RESET in a rename.** Every RESET point of
`rename_atomic` is repairable. -/
theorem rename_repair (f : Flash) (hinv : Inv f) (x i j P : Nat) (ty : FType) (N : String)
    (hi : i < nSlots) (hj : j < nSlots) (hij : i < j) (hx : holds f x i)
    (hslot : f.slots j = {}) (k : Nat) :
    Repairable (run f ((renameOps i j x P ty N (f.slots i).first).take k)) := by
  unfold renameOps
  obtain ⟨n1, n2, n3⟩ := newEntry_slot f j x P ty N (f.slots i).first hslot
  generalize hg2 : run f (newEntry j x P ty N (f.slots i).first) = g2 at n1 n2 n3
  have hji : j ≠ i := by omega
  -- after the new entry is live, with the old one live or killed
  have after : ∀ h : Flash, h.secs = f.secs → h.slots j = g2.slots j →
      (∀ w, w ≠ i → w ≠ j → h.slots w = f.slots w) →
      (h.slots i = f.slots i ∨ (h.slots i).state = .dead) → Repairable h := by
    intro h hs hsj hso hsi
    have hlj : live h j := by simp [live, hsj, n1]
    -- the old slot is not a live, unsuperseded slot
    have noti : ∀ w, live h w → superseded h w = false → w ≠ i := by
      intro w hl hsup e
      subst e
      rcases hsi with hsi | hsi
      · have := superseded_true hl hj hij hlj (by rw [hsj, n1, hsi, hx.2])
        rw [hsup] at this; cases this
      · simp [live, hsi] at hl
    apply repairable_map hinv (fun w => if w = j then i else w)
    · intro w hw hl hsup
      by_cases e : w = j
      · subst e; simp only [ite_true]; exact ⟨hi, hx.1, by rw [hsj, n1]⟩
      · simp only [e, ite_false]
        have hw' := hso w (noti w hl hsup) e
        refine ⟨hw, ?_, by rw [hw']⟩
        unfold live at hl ⊢; rw [hw'] at hl; exact hl
    · intro a b _ _ hla hlb hsa hsb e
      have na := noti a hla hsa
      have nb := noti b hlb hsb
      by_cases ea : a = j <;> by_cases eb : b = j <;> simp only [ea, eb, ite_true, ite_false] at e
      · rw [ea, eb]
      · exact absurd e.symm nb
      · exact absurd e na
      · exact e
    · intro _ _ _ _ s _; rw [hs]
    · intro s hs'; rw [hs] at hs'; exact hs'
  rw [run_take_append]
  split
  · obtain ⟨E0, hE, hE0⟩ := newEntry_split j x P ty N (f.slots i).first
    rw [hE, run_take_append]
    split
    · -- the new entry's fields: a slot that is not live
      obtain ⟨r1, r2, r3⟩ := run_fields f j (E0.take _) (fun p hp => hE0 p (List.mem_of_mem_take hp))
      generalize run f (E0.take k) = g at r1 r2 r3
      have hgl : ∀ w, live g w → w ≠ j ∧ live f w ∧ g.slots w = f.slots w := by
        intro w hl
        by_cases e : w = j
        · subst e; simp [live, r3, hslot] at hl
        · refine ⟨e, ?_, r2 w e⟩
          unfold live at hl ⊢; rw [r2 w e] at hl; exact hl
      apply repairable_map hinv id
      · intro w hw hl _
        obtain ⟨-, h2, h3⟩ := hgl w hl
        exact ⟨hw, h2, by rw [h3]; rfl⟩
      · intro _ _ _ _ _ _ _ _ e; exact e
      · intro _ _ _ _ s _; rw [r1]
      · intro s hs; rw [r1] at hs; exact hs
    · rw [List.take_of_length_le (by simp only [List.length_singleton]; omega)]
      rw [← run_append, ← hE, hg2]
      exact after g2 n3 rfl (fun w _ e => n2 w e) (Or.inl (n2 i (Ne.symm hji)))
  · rcases Nat.eq_zero_or_pos (k - (newEntry j x P ty N (f.slots i).first).length) with h0 | h0
    · rw [h0]; simp only [List.take_zero, run_nil]; rw [hg2]
      exact after g2 n3 rfl (fun w _ e => n2 w e) (Or.inl (n2 i (Ne.symm hji)))
    · rw [List.take_of_length_le (by simp only [List.length_singleton]; omega), hg2]
      simp only [run_cons, run_nil]
      obtain ⟨a1, a2, a3⟩ := apply_kill g2 i
      exact after _ (by rw [a1, n3]) (by rw [a2 j hji])
        (fun w e e' => by rw [a2 w e, n2 w e']) (Or.inr (by rw [a3]))

/-- **Renaming a file, with a RESET anywhere in it.** After any number `k`
of the kernel's writes and then the repair, the file system is well formed
again, and every file reads as before, or file `x` reads with its new
parent and name and every other file as before. -/
theorem rename_crash (f : Flash) (hinv : Inv f) (x i j P : Nat) (ty : FType) (N : String)
    (hi : i < nSlots) (hj : j < nSlots) (hij : i < j) (hx : holds f x i)
    (hty : (f.slots i).type = some ty) (hslot : f.slots j = {}) (k : Nat) :
    let g := repair (run f ((renameOps i j x P ty N (f.slots i).first).take k))
    Inv g ∧ (view g = view f ∨ view g = renamed (view f) x P N) := by
  intro g
  obtain ⟨h1, h2⟩ := repair_ok _ (rename_repair f hinv x i j P ty N hi hj hij hx hslot k)
  exact ⟨h1, by simp only [g, h2]; exact rename_atomic f hinv x i j P ty N hi hj hij hx hty hslot k⟩

end GpFs
