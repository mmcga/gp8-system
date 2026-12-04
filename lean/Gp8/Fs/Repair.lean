import Gp8.Fs.Ops

/-!
# GPFS crash safety, part 6: the repair

What a RESET leaves, the first write after mounting repairs (`fs_prepare`,
`fs_repair` in `kernel/fs.asm`): it kills each live slot that a later live
slot of the same file supersedes (`fs_dedup` found them), then erases
every allocated data sector that no live slot's chain reaches (`fs_walk`
with `fs_wr` set).

`repair_ok`: on a flash that is `Repairable` (the live slots that are not
superseded have disjoint chains), the repair leaves a well-formed file
system (`Inv`), and every file reads as before.

Between the kills and the erases, `fs_walk` finishes each live chain's last
sector whose count was never written (a file being written when the RESET
came): it writes the count `fs_count` measures, which reads the same
bytes, and the seal. The kernel notes at most four superseded slots;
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

/-- The repair's writes: the superseded slots killed; each live chain's
last sector finished if its count was never written (its count, as
`fs_count` measures it, then its seal); then the sectors no live chain
reaches erased. -/
def killOps (f : Flash) : List Prim := ((List.range nSlots).filter (superseded f)).map Prim.kill

def eraseOps (f : Flash) : List Prim :=
  ((List.range' secFirst (secEnd - secFirst)).filter
    fun s => (f.secs s).alloc && !reached f s).map Prim.erase

def finishSec (f : Flash) (s : Nat) : List Prim :=
  if (f.secs s).count = none then [.count s (f.secs s).data.length, .seal s] else []

def finishOps (f : Flash) : List Prim :=
  ((List.range nSlots).filter fun i => decide (live f i)).flatMap fun i =>
    match (chainOf f i).getLast? with
    | some s => finishSec f s
    | none => []

def repairOps (f : Flash) : List Prim :=
  let f1 := run f (killOps f)
  let f2 := run f1 (finishOps f1)
  killOps f ++ finishOps f1 ++ eraseOps f2

/-- What a RESET can leave and the repair puts right: the live slots that
are not superseded have chains (allocated sectors, each linking to the
next) that share no sector; allocated sectors are data sectors. -/
structure Repairable (g : Flash) : Prop where
  chain : ∀ i, i < nSlots → live g i → superseded g i = false →
    ChainOk g.secs (g.slots i).first (chainOf g i) ∧ (chainOf g i).Nodup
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

/-! ## Finishing last sectors -/

/-- `g` is `f` with some counts that were never written written as
measured: the same slots, links, marks and data. -/
def Finishing (f g : Flash) : Prop :=
  g.slots = f.slots ∧ ∀ s, (g.secs s).alloc = (f.secs s).alloc ∧
    (g.secs s).next = (f.secs s).next ∧ (g.secs s).data = (f.secs s).data ∧
    ((g.secs s).count = (f.secs s).count ∨
      ((f.secs s).count = none ∧ (g.secs s).count = some (f.secs s).data.length))

theorem finishing_refl (f : Flash) : Finishing f f := ⟨rfl, fun _ => ⟨rfl, rfl, rfl, Or.inl rfl⟩⟩

/-- A finishing write: the measured count of a sector without one, or a
seal. -/
def FinishWrite (f : Flash) (p : Prim) : Prop :=
  ∃ s, (f.secs s).count = none ∧ (p = .count s (f.secs s).data.length ∨ p = .seal s)

theorem finishing_run (f : Flash) : ∀ (g : Flash) (ps : List Prim), Finishing f g →
    (∀ p ∈ ps, FinishWrite f p) → Finishing f (run g ps)
  | _, [], h, _ => h
  | g, p :: ps, h, hps => by
    apply finishing_run f (apply g p) ps _ (fun q hq => hps q (by simp [hq]))
    obtain ⟨s, hs, hp⟩ := hps p (by simp)
    obtain ⟨h1, h2⟩ := h
    refine ⟨by rw [apply_slots_of_sec g p (by rcases hp with rfl | rfl <;> simp [Prim.sec])]; exact h1,
      fun u => ?_⟩
    by_cases e : u = s
    · subst e
      obtain ⟨a1, a2, a3, a4⟩ := h2 u
      rcases hp with rfl | rfl
      · simp only [apply, Prim.sec, Prim.onSec, upd_same]
        exact ⟨a1, a2, a3, Or.inr ⟨hs, by simp⟩⟩
      · simp only [apply, Prim.sec, Prim.onSec, upd_same]
        exact ⟨a1, a2, a3, a4⟩
    · rw [apply_secs_other g p u (by rcases hp with rfl | rfl <;> simp [Prim.sec, Ne.symm e])]
      exact h2 u

theorem Finishing.visible {f g : Flash} (h : Finishing f g) (s : Nat) :
    (g.secs s).visible = (f.secs s).visible := by
  obtain ⟨a1, a2, a3, a4⟩ := h.2 s
  unfold Sector.visible
  rcases a4 with a4 | ⟨a4, a5⟩
  · rw [a4, a3]
  · rw [a4, a5, a3]; simp

theorem Finishing.walk {f g : Flash} (h : Finishing f g) (n : Nat) (first : Option Nat) :
    walk g.secs n first = walk f.secs n first :=
  walk_congr (fun s => ⟨(h.2 s).1, (h.2 s).2.1⟩) n first

theorem finishOps_mem (f : Flash) : ∀ p ∈ finishOps f, FinishWrite f p := by
  intro p hp
  simp only [finishOps, List.mem_flatMap] at hp
  obtain ⟨i, -, hp⟩ := hp
  split at hp
  · rename_i s _
    unfold finishSec at hp
    split at hp
    · rename_i hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      exact ⟨s, hc, hp⟩
    · simp at hp
  · simp at hp

/-- Writes of counts and seals never unwrite a count, and a count written
is there. -/
theorem run_count (g : Flash) (ps : List Prim)
    (hps : ∀ p ∈ ps, (∃ s c, p = .count s c) ∨ ∃ s, p = .seal s) (s : Nat)
    (h : (g.secs s).count ≠ none ∨ ∃ c, Prim.count s c ∈ ps) : ((run g ps).secs s).count ≠ none := by
  induction ps generalizing g with
  | nil => rcases h with h | ⟨c, hc⟩; exact h; simp at hc
  | cons p ps ih =>
    rw [run_cons]
    apply ih _ (fun q hq => hps q (by simp [hq]))
    have keep : (g.secs s).count ≠ none → ((apply g p).secs s).count ≠ none := by
      intro hg
      rcases hps p (by simp) with ⟨t, c, rfl⟩ | ⟨t, rfl⟩
      · by_cases e : s = t
        · subst e; simp [apply, Prim.sec, Prim.onSec]
        · rw [apply_secs_other g _ s (by simp [Prim.sec, Ne.symm e])]; exact hg
      · by_cases e : s = t
        · subst e; simp [apply, Prim.sec, Prim.onSec]; exact hg
        · rw [apply_secs_other g _ s (by simp [Prim.sec, Ne.symm e])]; exact hg
    rcases h with h | ⟨c, hc⟩
    · exact Or.inl (keep h)
    · rcases List.mem_cons.mp hc with e | e
      · subst e; left; simp [apply, Prim.sec, Prim.onSec]
      · exact Or.inr ⟨c, e⟩

/-- After the finishing writes, every live chain's last sector has its
count. -/
theorem finish_last (f : Flash) (i s : Nat) (hi : i < nSlots) (hl : live f i)
    (hs : (chainOf f i).getLast? = some s) :
    ((run f (finishOps f)).secs s).count ≠ none := by
  apply run_count
  · intro p hp
    obtain ⟨t, -, hp⟩ := finishOps_mem f p hp
    rcases hp with rfl | rfl
    · exact Or.inl ⟨t, _, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  · by_cases hc : (f.secs s).count = none
    · right
      refine ⟨(f.secs s).data.length, ?_⟩
      simp only [finishOps, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨i, ⟨hi, hl⟩, ?_⟩
      rw [hs]
      simp [finishSec, hc]
    · exact Or.inl hc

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
  -- the finishing
  have fin := finishing_run f1 f1 (finishOps f1) (finishing_refl f1) (finishOps_mem f1)
  have last3 := finish_last f1
  generalize hf3 : run f1 (finishOps f1) = f3 at fin last3
  have walk3 := fin.walk
  have ch3 : ∀ i, chainOf f3 i = chainOf f1 i := by
    intro i; unfold chainOf; rw [fin.1, walk3]
  have hold3 : ∀ x i, holds f3 x i ↔ holds f1 x i := by intro x i; simp [holds, fin.1]
  have hv3 : view f3 = view f1 := by
    funext x
    unfold view
    rw [winner_congr f1 f3 x (hold3 x)]
    cases winner f1 x with
    | none => rfl
    | some w =>
      simp only [Option.map_some, fileAt, contents, fin.1, walk3]
      rw [flatMap_congr' (fun s _ => fin.visible s)]
  have alloc3 : ∀ s, (f3.secs s).alloc = (g.secs s).alloc := by
    intro s; rw [(fin.2 s).1, k1]
  -- the erases
  have hrep : repair g = run f3 (eraseOps f3) := by
    have hk : run g (killOps g) = f1 := by unfold killOps; exact hf1
    unfold repair repairOps
    simp only [run_append, hk, hf3]
  generalize hl : (List.range' secFirst (secEnd - secFirst)).filter
    (fun s => (f3.secs s).alloc && !reached f3 s) = l
  have hE : eraseOps f3 = l.map Prim.erase := by unfold eraseOps; rw [hl]
  obtain ⟨e1, e2⟩ := run_erases f3 l
  rw [hrep, hE]
  generalize hf2 : run f3 (l.map Prim.erase) = f2 at e1 e2
  have live3 : ∀ i, live f3 i ↔ live f1 i := by intro i; simp [live, fin.1]
  -- a live chain's sectors are reached, so not erased
  have reached_of : ∀ i s, i < nSlots → live f3 i → s ∈ chainOf f3 i → s ∉ l := by
    intro i s hi hl1 hs hm
    rw [← hl] at hm
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
    have : reached f3 s = true := by
      simp only [reached, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        List.contains_iff_mem]
      exact ⟨i, hi, hl1, hs⟩
    rw [this] at hm; simp at hm
  have kch : ∀ i, i < nSlots → live f3 i →
      ChainOk f3.secs (f3.slots i).first (chainOf f3 i) ∧ (chainOf f3 i).Nodup := by
    intro i hi hl3
    obtain ⟨hg, hs⟩ := (kept i).mp ((live3 i).mp hl3)
    obtain ⟨c1, c2⟩ := hr.chain i hi hg hs
    rw [ch3, ch1, fin.1, (sl1 i).2.1]
    refine ⟨chainOk_congr (fun s => ?_) c1, c2⟩
    rw [(fin.2 s).1, (fin.2 s).2.1, k1]; exact ⟨rfl, rfl⟩
  have sec2 : ∀ i, i < nSlots → live f3 i → ∀ s ∈ chainOf f3 i, f2.secs s = f3.secs s := by
    intro i hi hl1 s hs; rw [e2 s]; simp [reached_of i s hi hl1 hs]
  have ch2 : ∀ i, i < nSlots → live f3 i → chainOf f2 i = chainOf f3 i := by
    intro i hi hl1
    exact chainOf_frame (kch i hi hl1).1 (by rw [e1]) (sec2 i hi hl1)
  have live2 : ∀ i, live f2 i ↔ live f3 i := by intro i; simp [live, e1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- one live slot per file
    intro x i j hi hj hhi hhj
    have hi1 : holds f1 x i := (hold3 x i).mp (by simpa [holds, e1] using hhi)
    have hj1 : holds f1 x j := (hold3 x j).mp (by simpa [holds, e1] using hhj)
    obtain ⟨hgi, hsi⟩ := (kept i).mp hi1.1
    obtain ⟨hgj, hsj⟩ := (kept j).mp hj1.1
    have he : (g.slots j).id = (g.slots i).id := by
      rw [← (sl1 i).1, ← (sl1 j).1, hi1.2, hj1.2]
    rcases Nat.lt_trichotomy i j with h | h | h
    · rw [superseded_true hgi hj h hgj he] at hsi; cases hsi
    · exact h
    · rw [superseded_true hgj hi h hgi he.symm] at hsj; cases hsj
  · intro i hi hl2
    have hl3 := (live2 i).mp hl2
    rw [ch2 i hi hl3]
    obtain ⟨c1, c2⟩ := kch i hi hl3
    exact ⟨by rw [e1]; exact chainOk_frame c1 (sec2 i hi hl3), c2⟩
  · intro i j hi hj hli hlj hij s hs
    have hli3 := (live2 i).mp hli
    have hlj3 := (live2 j).mp hlj
    rw [ch2 i hi hli3, ch3] at hs; rw [ch2 j hj hlj3, ch3]
    obtain ⟨hgi, hsi⟩ := (kept i).mp ((live3 i).mp hli3)
    obtain ⟨hgj, hsj⟩ := (kept j).mp ((live3 j).mp hlj3)
    rw [ch1] at hs ⊢
    exact hr.disjoint i j hi hj hgi hgj hsi hsj hij s hs
  · intro s hs
    rw [e2 s] at hs
    by_cases hm : s ∈ l
    · simp [hm] at hs
    · simp only [hm, ite_false] at hs
      have hrange := hr.range s (by rw [← alloc3]; exact hs)
      cases hreach : reached f3 s with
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
    have hl3 := (live2 i).mp hl2
    rw [ch2 i hi hl3] at hs
    rw [sec2 i hi hl3 s (List.mem_of_getLast? hs)]
    rw [ch3] at hs
    exact last3 i s hi ((live3 i).mp hl3) hs
  · intro s hs
    rw [e2 s] at hs
    by_cases hm : s ∈ l
    · simp [hm] at hs
    · simp only [hm, ite_false] at hs
      exact hr.range s (by rw [← alloc3]; exact hs)
  · -- the view
    rw [← hv1, ← hv3]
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
    exact ⟨c2, (hinv.chain (src i) h1 h2).2⟩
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
