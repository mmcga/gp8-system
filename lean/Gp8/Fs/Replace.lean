import Gp8.Fs.Ops

/-!
# GPFS crash safety, part 5: replacing a file is atomic

`replace_atomic`: a file replaced through `f_open` and `f_close`, with a
RESET after any number of the kernel's writes, reads as either its old
contents or its new ones, and every other file as it was.

The proof follows the writes: the new sectors are free, so writing them
changes nothing a reader sees; the new entry's fields go into a slot that
is not live; programming its state makes it the file's later live entry,
which wins; killing the old entry and erasing its sectors touch nothing a
live entry reaches.
-/

namespace GpFs

/-- The view with file `x`'s data replaced. -/
def replaced (v : Nat → Option FileV) (x : Nat) (new : List Byte) : Nat → Option FileV :=
  fun y => if y = x then (v x).map fun fv => { fv with data := new } else v y

/-- `view_frame` without the invariant: the slots alike, and each winner's
chain finished and unchanged. -/
theorem view_frame' {f g : Flash} (hsl : g.slots = f.slots)
    (hs : ∀ x i, winner f x = some i →
      ChainOk f.secs (f.slots i).first (chainOf f i) ∧ ∀ s ∈ chainOf f i, g.secs s = f.secs s) :
    view g = view f := by
  funext x
  have hw : winner g x = winner f x := winner_congr f g x (fun i => by simp [holds, hsl])
  unfold view
  rw [hw]
  cases h : winner f x with
  | none => rfl
  | some i =>
    obtain ⟨hc, hs'⟩ := hs x i h
    have hci := chainOf_frame (g := g) hc (by rw [hsl]) hs'
    have hw' : walk g.secs nSec (f.slots i).first = chainOf f i := by
      have := hci; unfold chainOf at this; rw [hsl] at this; exact this
    have e : (walk g.secs nSec (f.slots i).first).flatMap (fun s => (g.secs s).visible) =
        (walk f.secs nSec (f.slots i).first).flatMap (fun s => (f.secs s).visible) := by
      rw [hw']
      exact flatMap_congr' (fun s hs2 => by rw [hs' s hs2])
    simp only [Option.map_some, fileAt, contents, hsl, e]

/-- Writes to a slot that is not live (and stays not live) change no view. -/
theorem view_slot_frame {f g : Flash} (j : Nat) (hsec : g.secs = f.secs)
    (hsl : ∀ i, i ≠ j → g.slots i = f.slots i)
    (hf : (f.slots j).state ≠ .live) (hg : (g.slots j).state ≠ .live) : view g = view f := by
  funext x
  have hh : ∀ i, holds g x i ↔ holds f x i := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [holds, hf, hg]
    · simp [holds, hsl i hij]
  have hw := winner_congr f g x hh
  unfold view
  rw [hw]
  cases h : winner f x with
  | none => rfl
  | some i =>
    have hij : i ≠ j := by
      intro e; subst e; exact hf (mem_of_winner h).2.1
    simp [fileAt, contents, hsl i hij, hsec]

/-- `newEntry` is its fields, then the state. -/
theorem newEntry_split (j x parent : Nat) (name : String) (first : Option Nat) :
    ∃ E0, newEntry j x parent name first = E0 ++ [.live j] ∧ ∀ p ∈ E0, ∃ fl, p = .field j fl := by
  cases first with
  | none =>
    exact ⟨[.field j (.id x), .field j (.parent parent), .field j (.type .file), .field j (.name name)],
      rfl, by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
  | some s =>
    exact ⟨[.field j (.id x), .field j (.parent parent), .field j (.type .file), .field j (.first s),
        .field j (.name name)],
      rfl, by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩

/-- Field writes to slot `j`: only slot `j` changes, and not its state. -/
theorem run_fields (g : Flash) (j : Nat) (ps : List Prim) (h : ∀ p ∈ ps, ∃ fl, p = .field j fl) :
    (run g ps).secs = g.secs ∧ (∀ i, i ≠ j → (run g ps).slots i = g.slots i) ∧
      ((run g ps).slots j).state = (g.slots j).state := by
  induction ps generalizing g with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨fl, rfl⟩ := h p (by simp)
    obtain ⟨h1, h2, h3⟩ := ih (apply g (.field j fl)) (fun q hq => h q (by simp [hq]))
    have a1 : (apply g (.field j fl)).secs = g.secs := rfl
    have a2 : ∀ i, i ≠ j → (apply g (.field j fl)).slots i = g.slots i := by
      intro i hi; simp [apply, Prim.sec, Prim.slot, hi]
    have a3 : ((apply g (.field j fl)).slots j).state = (g.slots j).state := by
      cases fl <;> simp [apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set]
    refine ⟨by rw [run_cons, h1, a1], fun i hi => by rw [run_cons, h2 i hi, a2 i hi], ?_⟩
    rw [run_cons, h3, a3]

/-- The new entry's slot, written into an unused slot. -/
theorem newEntry_slot (g : Flash) (j x p : Nat) (n : String) (first : Option Nat)
    (hj : g.slots j = {}) :
    (run g (newEntry j x p n first)).slots j =
      { state := .live, id := some x, parent := some p, type := some .file, first := first,
        name := some n } ∧
    (∀ i, i ≠ j → (run g (newEntry j x p n first)).slots i = g.slots i) ∧
    (run g (newEntry j x p n first)).secs = g.secs := by
  cases first with
  | none =>
    refine ⟨by simp [newEntry, run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, upd, hj],
      fun i hi => by simp [newEntry, run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, upd, hi],
      rfl⟩
  | some s =>
    refine ⟨by simp [newEntry, run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, upd, hj],
      fun i hi => by simp [newEntry, run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, upd, hi],
      rfl⟩

/-- A free sector is in no live chain. -/
theorem free_not_in_chain {f : Flash} (hinv : Inv f) {s : Nat} (hs : f.secs s = {})
    {i : Nat} (hi : i < nSlots) (hl : live f i) : s ∉ chainOf f i := by
  intro hm
  have := alloc_of_chainOk (hinv.chain i hi hl).1 s hm
  rw [hs] at this; simp at this

/-- **Replacing a file is atomic.** File `x`, in slot `i`, is replaced by
the data in `pairs` (free sectors, each with its bytes), its new entry going
into the unused slot `j` after `i`. After any number `k` of the kernel's
writes, every file reads as before, or file `x` reads as its new data and
every other file as before. -/
theorem replace_atomic (f : Flash) (hinv : Inv f) (x i j : Nat) (pairs : List (Nat × List Byte))
    (hi : i < nSlots) (hj : j < nSlots) (hij : i < j) (hx : holds f x i)
    (hfile : (f.slots i).type = some .file) (hslot : f.slots j = {})
    (hnd : (pairs.map Prod.fst).Nodup) (hfree : ∀ p ∈ pairs, f.secs p.1 = {})
    (hlen : pairs.length ≤ nSec) (k : Nat) :
    view (run f ((replaceOps i j x ((f.slots i).parent.getD 0) ((f.slots i).name.getD "") pairs
        (chainOf f i)).take k)) = view f ∨
      view (run f ((replaceOps i j x ((f.slots i).parent.getD 0) ((f.slots i).name.getD "") pairs
        (chainOf f i)).take k)) = replaced (view f) x (pairs.map Prod.snd).flatten := by
  unfold replaceOps
  -- names
  generalize hP : (f.slots i).parent.getD 0 = P
  generalize hN : (f.slots i).name.getD "" = N
  generalize hF : pairs.head?.map Prod.fst = first
  generalize hnew : (pairs.map Prod.snd).flatten = new
  have hsec_free : ∀ s ∈ pairs.map Prod.fst, f.secs s = {} := by
    intro s hs; simp at hs; obtain ⟨d, hd⟩ := hs; exact hfree (s, d) hd
  -- the file's winner is slot i
  have hwin : winner f x = some i := by
    apply winner_eq_of_last hi hx
    intro i' hi' hh; have := hinv.unique x i' i hi' hi hh hx; omega
  have hviewx : view f x = some (fileAt f i) := by simp [view, hwin]
  -- 1. the new contents
  obtain ⟨g1sl, g1o, g1c, g1w, g1d⟩ := writeChain_result f pairs hnd hfree hlen
  rw [hF] at g1c g1w g1d
  generalize hg1 : run f (writeChain pairs) = g1 at g1sl g1o g1c g1w g1d
  have live_out : ∀ i', i' < nSlots → live f i' → ∀ s ∈ chainOf f i', s ∉ pairs.map Prod.fst :=
    fun i' hi' hl s hs hm => free_not_in_chain hinv (hsec_free s hm) hi' hl hs
  have hv1 : view g1 = view f :=
    view_frame hinv g1sl (fun i' hi' hl s hs => g1o s (live_out i' hi' hl s hs))
  -- 2. the new entry
  obtain ⟨n1, n2, n3⟩ := newEntry_slot g1 j x P N first (by rw [g1sl, hslot])
  generalize hg2 : run g1 (newEntry j x P N first) = g2 at n1 n2 n3
  have hfi : fileAt f i = ⟨P, N, .file, contents f (f.slots i).first⟩ := by
    subst hP hN; simp [fileAt, hfile]
  -- the files after the entry is live: x is the new data, the others as before
  have other_file : ∀ (g : Flash) (y i' : Nat), g.secs = g1.secs → g.slots i' = f.slots i' →
      winner f y = some i' → fileAt g i' = fileAt f i' := by
    intro g y i' hgs hgi hw
    obtain ⟨hi', hh⟩ := mem_of_winner hw
    have hc := (hinv.chain i' hi' hh.1).1
    have hci : chainOf g i' = chainOf f i' :=
      chainOf_frame hc hgi (fun s hs => by rw [hgs, g1o s (live_out i' hi' hh.1 s hs)])
    have hw' : walk g.secs nSec (f.slots i').first = chainOf f i' := by
      have := hci; unfold chainOf at this; rw [hgi] at this; exact this
    have e : (walk g.secs nSec (f.slots i').first).flatMap (fun s => (g.secs s).visible) =
        (walk f.secs nSec (f.slots i').first).flatMap (fun s => (f.secs s).visible) := by
      rw [hw']
      exact flatMap_congr' (fun s hs2 => by rw [hgs, g1o s (live_out i' hi' hh.1 s hs2)])
    simp only [fileAt, contents, hgi, e]
  have hv2 : view g2 = replaced (view f) x new := by
    funext y
    unfold replaced
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, hviewx, Option.map_some]
      have hw2 : winner g2 y = some j := by
        apply winner_eq_of_last hj (by simp [holds, n1])
        intro i' hi' hh
        by_cases e : i' = j
        · omega
        · have : holds f y i' := by
            simp only [holds] at hh ⊢; rw [n2 i' e, g1sl] at hh; exact hh
          rw [hinv.unique y i' i hi' hi this hx]; omega
      simp only [view, hw2, Option.map_some, fileAt, n1, hfi]
      simp [contents, n3, ← g1d, ← hnew, hP, hN, hfile]
    · simp only [hy, ite_false]
      have hh : ∀ i', holds g2 y i' ↔ holds f y i' := by
        intro i'
        by_cases e : i' = j
        · subst e; simp [holds, n1, hslot]; exact fun h => hy h.symm
        · simp [holds, n2 i' e, g1sl]
      unfold view
      rw [winner_congr f g2 y hh]
      cases hw : winner f y with
      | none => rfl
      | some i' =>
        have e : i' ≠ j := by
          intro e; subst e; have := (mem_of_winner hw).2.1; simp [live, hslot] at this
        simp only [Option.map_some]
        rw [other_file g2 y i' n3 (by rw [n2 i' e, g1sl]) hw]
  -- 3. the old entry killed
  have hji : i ≠ j := by omega
  generalize hg3 : run g2 [.kill i] = g3
  have k1 : g3.secs = g1.secs := by subst hg3; simp [run, apply, Prim.sec, Prim.slot, n3]
  have k2 : ∀ i', i' ≠ i → g3.slots i' = g2.slots i' := by
    intro i' h; subst hg3; simp [run, apply, Prim.sec, Prim.slot, h]
  have k3 : (g3.slots i).state = .dead := by
    subst hg3; simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot]
  have hw3 : ∀ y, winner g3 y = if y = x then some j else winner f y := by
    intro y
    by_cases hy : y = x
    · subst hy
      simp only [ite_true]
      apply winner_eq_of_last hj (by simp [holds, k2 j (Ne.symm hji), n1])
      intro i' hi' hh
      by_cases e : i' = j
      · omega
      · by_cases e' : i' = i
        · subst e'; simp [holds, k3] at hh
        · have : holds f y i' := by
            simp only [holds] at hh ⊢; rw [k2 i' e', n2 i' e, g1sl] at hh; exact hh
          have := hinv.unique y i' i hi' hi this hx; omega
    · simp only [hy, ite_false]
      apply winner_congr
      intro i'
      by_cases e : i' = j
      · subst e; simp [holds, k2 i' (Ne.symm hji), n1, hslot]; exact fun h => hy h.symm
      · by_cases e' : i' = i
        · rw [e']
          have a : ¬ holds g3 y i := by simp [holds, k3]
          have b : ¬ holds f y i := by
            simp only [holds, hx.2]; intro h; exact hy (Option.some.inj h.2).symm
          exact iff_of_false a b
        · simp [holds, k2 i' e', n2 i' e, g1sl]
  have hv3 : view g3 = replaced (view f) x new := by
    rw [← hv2]
    funext y
    have hwy : winner g3 y = winner g2 y := by
      rw [hw3 y]
      by_cases hy : y = x
      · subst hy; simp only [ite_true]
        symm; apply winner_eq_of_last hj (by simp [holds, n1])
        intro i' hi' hh
        by_cases e : i' = j
        · omega
        · have : holds f y i' := by
            simp only [holds] at hh ⊢; rw [n2 i' e, g1sl] at hh; exact hh
          have := hinv.unique y i' i hi' hi this hx; omega
      · simp only [hy, ite_false]
        symm; apply winner_congr
        intro i'
        by_cases e : i' = j
        · subst e; simp [holds, n1, hslot]; exact fun h => hy h.symm
        · simp [holds, n2 i' e, g1sl]
    unfold view
    rw [hwy]
    cases hw : winner g2 y with
    | none => rfl
    | some w =>
      have hwi : w ≠ i := by
        intro e
        have hh := (mem_of_winner (hwy ▸ hw)).2
        rw [e] at hh
        simp [holds, k3] at hh
      simp [fileAt, contents, k1, n3, k2 w hwi]
  -- 4. the old sectors erased
  have hv4 : ∀ m, view (run g3 (((chainOf f i).map Prim.erase).take m)) = view g3 := by
    intro m
    obtain ⟨e1, e2⟩ := run_frame g3 (((chainOf f i).map Prim.erase).take m)
      (fun s => s ∉ chainOf f i)
      (by
        intro p hp
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hp)
        exact ⟨s, rfl, by simpa using hs⟩)
    apply view_frame' e1
    intro y w hw
    rw [hw3 y] at hw
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, Option.some.injEq] at hw
      subst hw
      have hfirst : (g3.slots j).first = first := by rw [k2 j (Ne.symm hji), n1]
      have hc : chainOf g3 j = pairs.map Prod.fst := by
        unfold chainOf; rw [hfirst, k1]; exact g1w
      refine ⟨by rw [hfirst, hc, k1]; exact g1c, ?_⟩
      intro s hs
      rw [hc] at hs
      apply e2
      intro hm
      exact live_out i hi hx.1 s hm hs
    · simp only [hy, ite_false] at hw
      obtain ⟨hw', hh⟩ := mem_of_winner hw
      have hwi : w ≠ i := by
        intro e; subst e; exact hy (Option.some.inj (hh.2.symm.trans hx.2))
      have hwj : w ≠ j := by intro e; rw [e] at hh; simp [holds, hslot] at hh
      have hsl3 : g3.slots w = f.slots w := by rw [k2 w hwi, n2 w hwj, g1sl]
      have hc := (hinv.chain w hw' hh.1).1
      have hagree : ∀ s ∈ chainOf f w, g3.secs s = f.secs s :=
        fun s hs => by rw [k1, g1o s (live_out w hw' hh.1 s hs)]
      have hcw : chainOf g3 w = chainOf f w := chainOf_frame hc hsl3 hagree
      refine ⟨by rw [hsl3, hcw]; exact chainOk_frame hc hagree, ?_⟩
      intro s hs
      rw [hcw] at hs
      exact e2 s (hinv.disjoint w i hw' hi hh.1 hx.1 hwi s hs)
  -- the RESET point
  obtain ⟨E0, hE, hE0⟩ := newEntry_split j x P N first
  rw [run_take_append]
  split
  · rw [run_take_append]
    split
    · rw [run_take_append]
      split
      · -- writing the new sectors
        left
        obtain ⟨e1, e2⟩ := run_frame f ((writeChain pairs).take k)
          (fun s => s ∉ pairs.map Prod.fst)
          (by
            intro p hp
            obtain ⟨s, hs, hm⟩ := writeChain_in pairs p (List.mem_of_mem_take hp)
            exact ⟨s, hs, by simpa using hm⟩)
        exact view_frame hinv e1 (fun i' hi' hl s hs => e2 s (live_out i' hi' hl s hs))
      · -- the new entry
        rw [hg1, hE, run_take_append]
        split
        · left
          obtain ⟨r1, r2, r3⟩ := run_fields g1 j (E0.take _) (fun p hp => hE0 p (List.mem_of_mem_take hp))
          rw [← hv1]
          apply view_slot_frame j r1 r2
          · rw [g1sl, hslot]; simp
          · rw [r3, g1sl, hslot]; simp
        · right
          rw [List.take_of_length_le (by simp only [List.length_singleton]; omega)]
          rw [← run_append, ← hE, hg2]
          exact hv2
    · -- the old entry killed
      right
      rw [run_append, hg1, hg2]
      rcases Nat.eq_zero_or_pos (k - ((writeChain pairs) ++ newEntry j x P N first).length) with h0 | h0
      · rw [h0]; simp only [List.take_zero, run_nil]; exact hv2
      · rw [List.take_of_length_le (by simp only [List.length_singleton]; omega), hg3]; exact hv3
  · -- the old sectors erased
    right
    rw [run_append, run_append, hg1, hg2, hg3, hv4]
    exact hv3

end GpFs
