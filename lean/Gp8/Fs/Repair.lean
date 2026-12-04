import Gp8.Fs.Ops

/-!
# GPFS crash safety, part 6: the repair

What a RESET leaves, the first write after mounting repairs (`fs_prepare`,
`fs_repair` in `kernel/fs.asm`): it kills each live slot that a later live
slot of the same file supersedes (`fs_dedup` found them), then erases
every allocated data sector that no live slot's chain reaches (`fs_walk`
with `fs_wr` set).

`repair_ok`: on a flash that is `Repairable` (the live slots that are not
superseded have finished, disjoint chains), the repair leaves a
well-formed file system (`Inv`), and every file reads as before.

The kernel's repair also finishes a last sector whose count was never
written (a file being written when the RESET came); `Repairable` asks for
written counts, so that step has nothing to do here and is left out until
new files are modelled. The kernel notes at most four superseded slots;
the states these theorems reach have at most one.
-/

namespace GpFs

instance (f : Flash) (i : Nat) : Decidable (live f i) := by unfold live; infer_instance

/-- Slot `i` is live and a later live slot has its id. -/
def superseded (f : Flash) (i : Nat) : Bool :=
  decide (live f i) &&
    (List.range nSlots).any fun j => decide (i < j ∧ live f j ∧ (f.slots j).id = (f.slots i).id)

/-- A live slot's chain reaches sector `s`. -/
def reached (f : Flash) (s : Nat) : Bool :=
  (List.range nSlots).any fun i => decide (live f i) && (chainOf f i).contains s

/-- The repair's writes: the superseded slots killed, then the sectors no
live chain reaches erased. -/
def killOps (f : Flash) : List Prim := ((List.range nSlots).filter (superseded f)).map Prim.kill

def eraseOps (f : Flash) : List Prim :=
  ((List.range' secFirst (secEnd - secFirst)).filter
    fun s => (f.secs s).alloc && !reached f s).map Prim.erase

def repairOps (f : Flash) : List Prim := killOps f ++ eraseOps (run f (killOps f))

/-- What a RESET can leave and the repair puts right: the live slots that
are not superseded have finished chains (counts written) that share no
sector; allocated sectors are data sectors. -/
structure Repairable (g : Flash) : Prop where
  chain : ∀ i, i < nSlots → live g i → superseded g i = false →
    ChainOk g.secs (g.slots i).first (chainOf g i) ∧ (chainOf g i).Nodup ∧
      ∀ s ∈ chainOf g i, (g.secs s).count ≠ none
  disjoint : ∀ i j, i < nSlots → j < nSlots → live g i → live g j →
    superseded g i = false → superseded g j = false → i ≠ j → ∀ s ∈ chainOf g i, s ∉ chainOf g j
  range : ∀ s, (g.secs s).alloc = true → secFirst ≤ s ∧ s < secEnd

/-! ## Kills and erases -/

theorem run_kills (g : Flash) (l : List Nat) :
    (run g (l.map Prim.kill)).secs = g.secs ∧
      ∀ i, (run g (l.map Prim.kill)).slots i =
        if i ∈ l then { g.slots i with state := .dead } else g.slots i := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (apply g (.kill a))
    simp only [List.map_cons, run_cons]
    refine ⟨by rw [h1]; rfl, fun i => ?_⟩
    rw [h2 i]
    by_cases hia : i = a
    · subst hia; simp [apply, Prim.sec, Prim.slot, Prim.onSlot]
    · simp [apply, Prim.sec, Prim.slot, Prim.onSlot, hia]

theorem run_erases (g : Flash) (l : List Nat) :
    (run g (l.map Prim.erase)).slots = g.slots ∧
      ∀ s, (run g (l.map Prim.erase)).secs s = if s ∈ l then {} else g.secs s := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (apply g (.erase a))
    simp only [List.map_cons, run_cons]
    refine ⟨by rw [h1]; rfl, fun s => ?_⟩
    rw [h2 s]
    by_cases hsa : s = a
    · subst hsa; simp [apply, Prim.sec, Prim.onSec]
    · simp [apply, Prim.sec, Prim.onSec, hsa]

theorem winner_isSome {f : Flash} {x i : Nat} (hi : i < nSlots) (hh : holds f x i) :
    ∃ w, winner f x = some w := by
  unfold winner
  cases h : ((List.range nSlots).filter fun i => decide (holds f x i)).getLast? with
  | some w => exact ⟨w, rfl⟩
  | none =>
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at h
    exact absurd (by simpa using hh) (h i (by simpa using hi))

theorem superseded_false_of_live {f : Flash} {i : Nat} (_hl : live f i)
    (h : ∀ j, j < nSlots → i < j → live f j → (f.slots j).id ≠ (f.slots i).id) :
    superseded f i = false := by
  simp only [superseded, Bool.and_eq_false_iff]
  right
  simp only [List.any_eq_false, List.mem_range, decide_eq_true_eq, not_and]
  intro j hj hij hlj
  exact h j hj hij hlj

theorem superseded_true {f : Flash} {i j : Nat} (hl : live f i) (hj : j < nSlots) (hij : i < j)
    (hlj : live f j) (he : (f.slots j).id = (f.slots i).id) : superseded f i = true := by
  simp only [superseded, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  exact ⟨hl, j, hj, by simp [hij, hlj, he]⟩

/-! ## The repair restores the invariant -/

/-- The repair: its writes, applied. -/
def repair (f : Flash) : Flash := run f (repairOps f)

/-- **The repair.** On a repairable flash it leaves a well-formed file
system, and every file reads as before. -/
theorem repair_ok (g : Flash) (hr : Repairable g) : Inv (repair g) ∧ view (repair g) = view g := by
  -- the kills
  obtain ⟨k1, k2⟩ := run_kills g ((List.range nSlots).filter (superseded g))
  generalize hf1 : run g (((List.range nSlots).filter (superseded g)).map Prim.kill) = f1 at k1 k2
  have kept : ∀ i, live f1 i ↔ live g i ∧ superseded g i = false := by
    intro i
    rw [live, k2 i]
    by_cases hm : i ∈ (List.range nSlots).filter (superseded g)
    · simp only [hm, ite_true]
      simp at hm
      simp [hm.2]
    · simp only [hm, ite_false]
      simp only [List.mem_filter, List.mem_range, not_and] at hm
      constructor
      · intro h; refine ⟨h, ?_⟩
        by_cases hi : i < nSlots
        · simpa using hm hi
        · simp only [superseded, Bool.and_eq_false_iff]; right
          simp only [List.any_eq_false, List.mem_range, decide_eq_true_eq, not_and]
          intro j hj hij; omega
      · exact fun h => h.1
  have sl1 : ∀ i, (f1.slots i).id = (g.slots i).id ∧ (f1.slots i).first = (g.slots i).first ∧
      (f1.slots i).parent = (g.slots i).parent ∧ (f1.slots i).type = (g.slots i).type ∧
      (f1.slots i).name = (g.slots i).name := by
    intro i; rw [k2 i]; split <;> simp
  have ch1 : ∀ i, chainOf f1 i = chainOf g i := by
    intro i; unfold chainOf; rw [k1, (sl1 i).2.1]
  -- holders after the kills are holders before
  have hold1 : ∀ x i, holds f1 x i → holds g x i := by
    intro x i h; exact ⟨((kept i).mp h.1).1, by rw [← (sl1 i).1]; exact h.2⟩
  -- the winner before the kills is not superseded
  have win_kept : ∀ x w, winner g x = some w → superseded g w = false := by
    intro x w hw
    obtain ⟨hw', hh⟩ := mem_of_winner hw
    apply superseded_false_of_live hh.1
    intro j hj hwj hlj he
    have : holds g x j := ⟨hlj, by rw [he]; exact hh.2⟩
    have := winner_last hw hj this; omega
  have hwin1 : ∀ x, winner f1 x = winner g x := by
    intro x
    cases hw : winner g x with
    | some w =>
      obtain ⟨hw', hh⟩ := mem_of_winner hw
      apply winner_eq_of_last hw'
      · exact ⟨(kept w).mpr ⟨hh.1, win_kept x w hw⟩, by rw [(sl1 w).1]; exact hh.2⟩
      · intro i hi h; exact winner_last hw hi (hold1 x i h)
    | none =>
      cases hw1 : winner f1 x with
      | none => rfl
      | some w =>
        obtain ⟨hw', hh⟩ := mem_of_winner hw1
        obtain ⟨v, hv⟩ := winner_isSome hw' (hold1 x w hh)
        rw [hv] at hw; cases hw
  have hv1 : view f1 = view g := by
    funext x
    unfold view
    rw [hwin1 x]
    cases winner g x with
    | none => rfl
    | some w =>
      simp only [Option.map_some, fileAt, contents, k1, (sl1 w).2.1, (sl1 w).2.2.1,
        (sl1 w).2.2.2.1, (sl1 w).2.2.2.2]
  -- the erases
  have hrep : repair g = run f1 (eraseOps f1) := by
    unfold repair repairOps killOps; rw [run_append, hf1]
  generalize hl : (List.range' secFirst (secEnd - secFirst)).filter
    (fun s => (f1.secs s).alloc && !reached f1 s) = l
  have hE : eraseOps f1 = l.map Prim.erase := by unfold eraseOps; rw [hl]
  obtain ⟨e1, e2⟩ := run_erases f1 l
  rw [hrep, hE]
  generalize hf2 : run f1 (l.map Prim.erase) = f2 at e1 e2
  -- a live chain's sectors are reached, so not erased
  have reached_of : ∀ i s, i < nSlots → live f1 i → s ∈ chainOf f1 i → s ∉ l := by
    intro i s hi hl1 hs hm
    rw [← hl] at hm
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
    have : reached f1 s = true := by
      simp only [reached, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        List.contains_iff_mem]
      exact ⟨i, hi, hl1, hs⟩
    rw [this] at hm; simp at hm
  have kch : ∀ i, i < nSlots → live f1 i →
      ChainOk f1.secs (f1.slots i).first (chainOf f1 i) ∧ (chainOf f1 i).Nodup ∧
        ∀ s ∈ chainOf f1 i, (f1.secs s).count ≠ none := by
    intro i hi hl1
    obtain ⟨hg, hs⟩ := (kept i).mp hl1
    obtain ⟨c1, c2, c3⟩ := hr.chain i hi hg hs
    rw [ch1, k1, (sl1 i).2.1]
    exact ⟨c1, c2, c3⟩
  have sec2 : ∀ i, i < nSlots → live f1 i → ∀ s ∈ chainOf f1 i, f2.secs s = f1.secs s := by
    intro i hi hl1 s hs; rw [e2 s]; simp [reached_of i s hi hl1 hs]
  have ch2 : ∀ i, i < nSlots → live f1 i → chainOf f2 i = chainOf f1 i := by
    intro i hi hl1
    exact chainOf_frame (kch i hi hl1).1 (by rw [e1]) (sec2 i hi hl1)
  have live2 : ∀ i, live f2 i ↔ live f1 i := by intro i; simp [live, e1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- one live slot per file
    intro x i j hi hj hhi hhj
    have hi1 : holds f1 x i := by simpa [holds, e1] using hhi
    have hj1 : holds f1 x j := by simpa [holds, e1] using hhj
    obtain ⟨hgi, hsi⟩ := (kept i).mp hi1.1
    obtain ⟨hgj, hsj⟩ := (kept j).mp hj1.1
    have he : (g.slots j).id = (g.slots i).id := by
      rw [← (sl1 i).1, ← (sl1 j).1, hi1.2, hj1.2]
    rcases Nat.lt_trichotomy i j with h | h | h
    · rw [superseded_true hgi hj h hgj he] at hsi; cases hsi
    · exact h
    · rw [superseded_true hgj hi h hgi he.symm] at hsj; cases hsj
  · intro i hi hl2
    have hl1 := (live2 i).mp hl2
    rw [ch2 i hi hl1]
    obtain ⟨c1, c2, _⟩ := kch i hi hl1
    exact ⟨by rw [e1]; exact chainOk_frame c1 (sec2 i hi hl1), c2⟩
  · intro i j hi hj hli hlj hij s hs
    have hli1 := (live2 i).mp hli
    have hlj1 := (live2 j).mp hlj
    rw [ch2 i hi hli1] at hs; rw [ch2 j hj hlj1]
    obtain ⟨hgi, hsi⟩ := (kept i).mp hli1
    obtain ⟨hgj, hsj⟩ := (kept j).mp hlj1
    rw [ch1] at hs ⊢
    exact hr.disjoint i j hi hj hgi hgj hsi hsj hij s hs
  · intro s hs
    rw [e2 s] at hs
    by_cases hm : s ∈ l
    · simp [hm] at hs
    · simp only [hm, ite_false] at hs
      have hrange := hr.range s (by rw [← k1]; exact hs)
      cases hreach : reached f1 s with
      | false =>
        exfalso; apply hm; rw [← hl]
        simp only [List.mem_filter, List.mem_range'_1, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨hrange.1, by unfold secEnd secFirst at hrange ⊢; omega⟩, hs, hreach⟩
      | true =>
        simp only [reached, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_iff_mem] at hreach
        obtain ⟨i, hi, hl1, hsi⟩ := hreach
        exact ⟨i, hi, (live2 i).mpr hl1, by rw [ch2 i hi hl1]; exact hsi⟩
  · intro i hi hl2 s hs
    have hl1 := (live2 i).mp hl2
    rw [ch2 i hi hl1] at hs
    rw [sec2 i hi hl1 s hs]
    exact (kch i hi hl1).2.2 s hs
  · intro s hs
    rw [e2 s] at hs
    by_cases hm : s ∈ l
    · simp [hm] at hs
    · simp only [hm, ite_false] at hs
      exact hr.range s (by rw [← k1]; exact hs)
  · -- the view
    rw [← hv1]
    apply view_frame' e1
    intro x w hw
    obtain ⟨hw', hh⟩ := mem_of_winner hw
    exact ⟨(kch w hw' hh.1).1, sec2 w hw' hh.1⟩

/-! ## Repairable states from a well-formed one -/

/-- A flash is repairable if each of its live, not superseded slots reads
the chain of a different live slot of a well-formed flash `f` (`src`),
whose sectors are unchanged, and it has no allocated sector `f` lacks. -/
theorem repairable_map {f g : Flash} (hinv : Inv f) (src : Nat → Nat)
    (hsrc : ∀ i, i < nSlots → live g i → superseded g i = false →
      src i < nSlots ∧ live f (src i) ∧ (g.slots i).first = (f.slots (src i)).first)
    (hinj : ∀ i j, i < nSlots → j < nSlots → live g i → live g j →
      superseded g i = false → superseded g j = false → src i = src j → i = j)
    (hsec : ∀ i, i < nSlots → live g i → superseded g i = false →
      ∀ s ∈ chainOf f (src i), g.secs s = f.secs s)
    (halloc : ∀ s, (g.secs s).alloc = true → (f.secs s).alloc = true) : Repairable g := by
  have ch : ∀ i, i < nSlots → live g i → superseded g i = false →
      chainOf g i = chainOf f (src i) ∧
        ChainOk g.secs (g.slots i).first (chainOf f (src i)) := by
    intro i hi hl hs
    obtain ⟨h1, h2, h3⟩ := hsrc i hi hl hs
    have c := chainOk_frame (hinv.chain (src i) h1 h2).1 (hsec i hi hl hs)
    rw [← h3] at c
    exact ⟨walk_of_chainOk c (walk_length _ _ _), c⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hl hs
    obtain ⟨c1, c2⟩ := ch i hi hl hs
    obtain ⟨h1, h2, -⟩ := hsrc i hi hl hs
    rw [c1]
    refine ⟨c2, (hinv.chain (src i) h1 h2).2, fun s hm => ?_⟩
    rw [hsec i hi hl hs s hm]
    exact hinv.finished (src i) h1 h2 s hm
  · intro i j hi hj hli hlj hsi hsj hij s hs
    rw [(ch i hi hli hsi).1] at hs
    rw [(ch j hj hlj hsj).1]
    obtain ⟨a1, a2, -⟩ := hsrc i hi hli hsi
    obtain ⟨b1, b2, -⟩ := hsrc j hj hlj hsj
    exact hinv.disjoint _ _ a1 b1 a2 b2 (fun e => hij (hinj i j hi hj hli hlj hsi hsj e)) s hs
  · intro s hs
    exact hinv.range s (halloc s hs)

/-- A well-formed flash is repairable (and the repair has nothing to do). -/
theorem Inv.repairable {f : Flash} (hinv : Inv f) : Repairable f :=
  repairable_map hinv id (fun _ hi hl _ => ⟨hi, hl, rfl⟩) (fun _ _ _ _ _ _ _ _ e => e)
    (fun _ _ _ _ _ _ => rfl) (fun _ h => h)

end GpFs
