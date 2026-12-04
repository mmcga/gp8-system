import Gp8.Fs.Repair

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
theorem newEntry_split (j x parent : Nat) (ty : FType) (name : String) (first : Option Nat) :
    ∃ E0, newEntry j x parent ty name first = E0 ++ [.live j] ∧ ∀ p ∈ E0, ∃ fl, p = .field j fl := by
  cases first with
  | none =>
    exact ⟨[.field j (.id x), .field j (.parent parent), .field j (.type ty), .field j (.name name)],
      rfl, by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
  | some s =>
    exact ⟨[.field j (.id x), .field j (.parent parent), .field j (.type ty), .field j (.first s),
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
theorem newEntry_slot (g : Flash) (j x p : Nat) (ty : FType) (n : String) (first : Option Nat)
    (hj : g.slots j = {}) :
    (run g (newEntry j x p ty n first)).slots j =
      { state := .live, id := some x, parent := some p, type := some ty, first := first,
        name := some n } ∧
    (∀ i, i ≠ j → (run g (newEntry j x p ty n first)).slots i = g.slots i) ∧
    (run g (newEntry j x p ty n first)).secs = g.secs := by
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
  obtain ⟨g1sl, g1o, g1c, g1w, g1d, -⟩ := writeChain_result f pairs hnd hfree hlen
  rw [hF] at g1c g1w g1d
  generalize hg1 : run f (writeChain pairs) = g1 at g1sl g1o g1c g1w g1d
  have live_out : ∀ i', i' < nSlots → live f i' → ∀ s ∈ chainOf f i', s ∉ pairs.map Prod.fst :=
    fun i' hi' hl s hs hm => free_not_in_chain hinv (hsec_free s hm) hi' hl hs
  have hv1 : view g1 = view f :=
    view_frame hinv g1sl (fun i' hi' hl s hs => g1o s (live_out i' hi' hl s hs))
  -- 2. the new entry
  obtain ⟨n1, n2, n3⟩ := newEntry_slot g1 j x P .file N first (by rw [g1sl, hslot])
  generalize hg2 : run g1 (newEntry j x P .file N first) = g2 at n1 n2 n3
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
      simp only [view, hw2, Option.map_some, fileAt, n1]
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
          intro e; subst e; have := (mem_of_winner hw).2.1; simp [hslot] at this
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
  obtain ⟨E0, hE, hE0⟩ := newEntry_split j x P .file N first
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
      rcases Nat.eq_zero_or_pos (k - ((writeChain pairs) ++ newEntry j x P .file N first).length) with h0 | h0
      · rw [h0]; simp only [List.take_zero, run_nil]; exact hv2
      · rw [List.take_of_length_le (by simp only [List.length_singleton]; omega), hg3]; exact hv3
  · -- the old sectors erased
    right
    rw [run_append, run_append, hg1, hg2, hg3, hv4]
    exact hv3

/-! ## The repair after a RESET in a replace -/

/-- Before the new entry is live: the live slots and their chains are the
old ones, and the only other allocated sectors are new ones. -/
theorem repairable_old {f g : Flash} (hinv : Inv f) (S : List Nat)
    (hlive : ∀ i, live g i ↔ live f i)
    (hslot : ∀ i, live f i → (g.slots i).first = (f.slots i).first)
    (hsec : ∀ s, s ∉ S → g.secs s = f.secs s) (hfree : ∀ s ∈ S, f.secs s = {})
    (halloc : ∀ s, (g.secs s).alloc = true → (f.secs s).alloc = true ∨ s ∈ S)
    (hrange : ∀ s ∈ S, secFirst ≤ s ∧ s < secEnd) : Repairable g := by
  have out : ∀ i, i < nSlots → live f i → ∀ s ∈ chainOf f i, s ∉ S :=
    fun i hi hl s hs hm => free_not_in_chain hinv (hfree s hm) hi hl hs
  have ch : ∀ i, i < nSlots → live f i → chainOf g i = chainOf f i := by
    intro i hi hl
    unfold chainOf; rw [hslot i hl]
    have := chainOf_frame (g := { f with secs := g.secs }) (hinv.chain i hi hl).1 rfl
      (fun s hs => hsec s (out i hi hl s hs))
    unfold chainOf at this; exact this
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hl _
    have hl' := (hlive i).mp hl
    rw [ch i hi hl', hslot i hl']
    obtain ⟨c1, c2⟩ := hinv.chain i hi hl'
    refine ⟨chainOk_frame c1 (fun s hs => hsec s (out i hi hl' s hs)), c2, fun s hs => ?_⟩
    rw [hsec s (out i hi hl' s hs)]; exact hinv.finished i hi hl' s hs
  · intro i j hi hj hli hlj _ _ hij s hs
    rw [ch i hi ((hlive i).mp hli)] at hs; rw [ch j hj ((hlive j).mp hlj)]
    exact hinv.disjoint i j hi hj ((hlive i).mp hli) ((hlive j).mp hlj) hij s hs
  · intro s hs
    rcases halloc s hs with h | h
    · exact hinv.range s h
    · exact hrange s h

/-- **The repair after a RESET in a replace.** At every RESET point of
`replace_atomic`, the flash is repairable: so the repair (`repair_ok`)
leaves a well-formed file system that reads as before the repair, which
is the old contents or the new ones. -/
theorem replace_repair (f : Flash) (hinv : Inv f) (x i j : Nat) (pairs : List (Nat × List Byte))
    (hi : i < nSlots) (hj : j < nSlots) (hij : i < j) (hx : holds f x i)
    (hslot : f.slots j = {})
    (hnd : (pairs.map Prod.fst).Nodup) (hfree : ∀ p ∈ pairs, f.secs p.1 = {})
    (hlen : pairs.length ≤ nSec) (hrange : ∀ p ∈ pairs, secFirst ≤ p.1 ∧ p.1 < secEnd) (k : Nat) :
    Repairable (run f ((replaceOps i j x ((f.slots i).parent.getD 0) ((f.slots i).name.getD "")
      pairs (chainOf f i)).take k)) := by
  unfold replaceOps
  generalize (f.slots i).parent.getD 0 = P
  generalize (f.slots i).name.getD "" = N
  generalize hF : pairs.head?.map Prod.fst = first
  have hsec_free : ∀ s ∈ pairs.map Prod.fst, f.secs s = {} := by
    intro s hs; simp at hs; obtain ⟨d, hd⟩ := hs; exact hfree (s, d) hd
  have hrange' : ∀ s ∈ pairs.map Prod.fst, secFirst ≤ s ∧ s < secEnd := by
    intro s hs; simp at hs; obtain ⟨d, hd⟩ := hs; exact hrange (s, d) hd
  have live_out : ∀ i', i' < nSlots → live f i' → ∀ s ∈ chainOf f i', s ∉ pairs.map Prod.fst :=
    fun i' hi' hl s hs hm => free_not_in_chain hinv (hsec_free s hm) hi' hl hs
  have hjf : ¬ live f j := by simp [live, hslot]
  obtain ⟨g1sl, g1o, g1c, g1w, -, g1n⟩ := writeChain_result f pairs hnd hfree hlen
  rw [hF] at g1c g1w
  generalize hg1 : run f (writeChain pairs) = g1 at g1sl g1o g1c g1w g1n
  have alloc1 : ∀ s, (g1.secs s).alloc = true → (f.secs s).alloc = true ∨ s ∈ pairs.map Prod.fst := by
    intro s hs
    by_cases hm : s ∈ pairs.map Prod.fst
    · exact Or.inr hm
    · exact Or.inl (by rw [← g1o s hm]; exact hs)
  obtain ⟨n1, n2, n3⟩ := newEntry_slot g1 j x P .file N first (by rw [g1sl, hslot])
  generalize hg2 : run g1 (newEntry j x P .file N first) = g2 at n1 n2 n3
  obtain ⟨E0, hE, hE0⟩ := newEntry_split j x P .file N first
  -- after the entry is live: slot i live or dead, the old sectors (some) erased
  have new_ok : ∀ (h : Flash) (m : Nat), h.secs = g1.secs →
      (∀ i', i' ≠ i → h.slots i' = g2.slots i') →
      ((h.slots i).state = .live ∨ (h.slots i).state = .dead) → (h.slots i).id = (f.slots i).id →
      (h.slots i).first = (f.slots i).first →
      Repairable (run h (((chainOf f i).map Prim.erase).take m)) := by
    intro h m hs hsl hst hid hfi
    obtain ⟨e1, e2⟩ := run_frame h (((chainOf f i).map Prim.erase).take m)
      (fun s => s ∉ chainOf f i)
      (by
        intro p hp
        obtain ⟨s, hs', rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hp)
        exact ⟨s, rfl, by simpa using hs'⟩)
    generalize hr : run h (((chainOf f i).map Prim.erase).take m) = r at e1 e2
    have erased : ∀ s, (r.secs s).alloc = true → (h.secs s).alloc = true := by
      intro s hs'
      by_cases hm : s ∈ chainOf f i
      · -- erased, or not yet
        rw [← hr] at hs'
        rw [run_secs] at hs'
        -- the writes to s are erases: what is left is erased or as before
        generalize hl : ((((chainOf f i).map Prim.erase).take m).filter fun p => p.sec = some s) = l at hs'
        have hl' : ∀ p ∈ l, p = .erase s := by
          intro p hp; rw [← hl] at hp
          simp only [List.mem_filter, decide_eq_true_eq] at hp
          obtain ⟨s', _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hp.1)
          simp [Prim.sec] at hp; rw [hp.2]
        clear hl
        induction l generalizing h with
        | nil => exact hs'
        | cons p l ih =>
          rw [hl' p (by simp)] at hs'
          simp only [List.foldl_cons, Prim.onSec] at hs'
          have : ∀ q ∈ l, q = .erase s := fun q hq => hl' q (by simp [hq])
          clear ih hl'
          induction l with
          | nil => simp at hs'
          | cons q l ih2 =>
            rw [this q (by simp)] at hs'
            simp only [List.foldl_cons] at hs'
            exact ih2 hs' (fun q' hq' => this q' (by simp [hq']))
      · rw [← e2 s hm]; exact hs'
    have rslots : r.slots = h.slots := e1
    -- the live slots of r: f's, minus i if killed, plus j
    have live_r : ∀ w, live r w ↔ (w = j ∨ (w ≠ i ∧ live f w) ∨ (w = i ∧ (h.slots i).state = .live)) := by
      intro w
      simp only [live, rslots]
      by_cases ewj : w = j
      · subst ewj; rw [hsl w (by omega), n1]; simp
      · by_cases ewi : w = i
        · subst ewi; simp [ewj]
        · rw [hsl w ewi, n2 w ewj, g1sl]; simp [ewj, ewi]
    have chain_r : ∀ w, w ≠ i → w ≠ j → live f w → w < nSlots → chainOf r w = chainOf f w := by
      intro w ewi ewj hl hw
      unfold chainOf
      rw [rslots, hsl w ewi, n2 w ewj, g1sl]
      have := chainOf_frame (g := { f with secs := r.secs }) (hinv.chain w hw hl).1 rfl
        (fun s hs' => by
          rw [e2 s (hinv.disjoint w i hw hi hl hx.1 ewi s hs'), hs, g1o s (live_out w hw hl s hs')])
      unfold chainOf at this; exact this
    have chain_j : chainOf r j = pairs.map Prod.fst := by
      unfold chainOf
      rw [rslots, hsl j (by omega), n1]
      apply walk_of_chainOk _ (by simpa using hlen)
      apply chainOk_frame g1c
      intro s hs'
      rw [e2 s (fun hm => live_out i hi hx.1 s hm hs'), hs]
    have i_sup : (h.slots i).state = .live → superseded r i = true := by
      intro hl
      apply superseded_true (by simp [live, rslots, hl]) hj hij (by simp [live, rslots, hsl j (by omega), n1])
      rw [rslots, hsl j (by omega), n1, hid, hx.2]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw hl hsup
      rcases (live_r w).mp hl with ewj | ⟨ewi, hlf⟩ | ⟨ewi, hli⟩
      · rw [ewj, chain_j]
        have hf : (r.slots j).first = first := by rw [rslots, hsl j (by omega), n1]
        refine ⟨?_, hnd, ?_⟩
        · rw [hf]; apply chainOk_frame g1c
          intro s hs'; rw [e2 s (fun hm => live_out i hi hx.1 s hm hs'), hs]
        · intro s hs'
          rw [e2 s (fun hm => live_out i hi hx.1 s hm hs'), hs]; exact g1n s hs'
      · have ewj : w ≠ j := by intro e; subst e; exact hjf hlf
        rw [chain_r w ewi ewj hlf hw]
        have hfw : (r.slots w).first = (f.slots w).first := by rw [rslots, hsl w ewi, n2 w ewj, g1sl]
        obtain ⟨c1, c2⟩ := hinv.chain w hw hlf
        have agree : ∀ s ∈ chainOf f w, r.secs s = f.secs s := fun s hs' => by
          rw [e2 s (hinv.disjoint w i hw hi hlf hx.1 ewi s hs'), hs, g1o s (live_out w hw hlf s hs')]
        refine ⟨by rw [hfw]; exact chainOk_frame c1 agree, c2, fun s hs' => ?_⟩
        rw [agree s hs']; exact hinv.finished w hw hlf s hs'
      · rw [ewi, i_sup hli] at hsup; cases hsup
    · intro a b ha hb hla hlb hsa hsb hab s hsa'
      have kept : ∀ w, w < nSlots → live r w → superseded r w = false →
          w = j ∨ (w ≠ i ∧ w ≠ j ∧ live f w) := by
        intro w hw hl hsup
        rcases (live_r w).mp hl with ewj | ⟨ewi, hlf⟩ | ⟨ewi, hli⟩
        · exact Or.inl ewj
        · exact Or.inr ⟨ewi, fun e => by rw [e] at hlf; exact hjf hlf, hlf⟩
        · rw [ewi, i_sup hli] at hsup; cases hsup
      rcases kept a ha hla hsa with eaj | ⟨eai, eaj, hlfa⟩ <;>
      rcases kept b hb hlb hsb with ebj | ⟨ebi, ebj, hlfb⟩
      · exact absurd (eaj.trans ebj.symm) hab
      · rw [eaj, chain_j] at hsa'; rw [chain_r b ebi ebj hlfb hb]
        exact fun hm => live_out b hb hlfb s hm hsa'
      · rw [chain_r a eai eaj hlfa ha] at hsa'; rw [ebj, chain_j]
        exact live_out a ha hlfa s hsa'
      · rw [chain_r a eai eaj hlfa ha] at hsa'; rw [chain_r b ebi ebj hlfb hb]
        exact hinv.disjoint a b ha hb hlfa hlfb hab s hsa'
    · intro s hs'
      have := erased s hs'
      rw [hs] at this
      rcases alloc1 s this with h' | h'
      · exact hinv.range s h'
      · exact hrange' s h'
  rw [run_take_append]
  split
  · rw [run_take_append]
    split
    · rw [run_take_append]
      split
      · -- writing the new sectors
        obtain ⟨e1, e2⟩ := run_frame f ((writeChain pairs).take k)
          (fun s => s ∉ pairs.map Prod.fst)
          (by
            intro p hp
            obtain ⟨s, hs, hm⟩ := writeChain_in pairs p (List.mem_of_mem_take hp)
            exact ⟨s, hs, by simpa using hm⟩)
        exact repairable_old hinv (pairs.map Prod.fst) (fun i' => by simp [live, e1])
          (fun i' _ => by rw [e1]) (fun s hs => e2 s hs) hsec_free
          (fun s hs => by
            by_cases hm : s ∈ pairs.map Prod.fst
            · exact Or.inr hm
            · exact Or.inl (by rw [← e2 s hm]; exact hs))
          hrange'
      · -- the new entry
        rw [hg1, hE, run_take_append]
        split
        · obtain ⟨r1, r2, r3⟩ := run_fields g1 j (E0.take (k - (writeChain pairs).length))
            (fun p hp => hE0 p (List.mem_of_mem_take hp))
          refine repairable_old hinv (pairs.map Prod.fst) ?_ ?_ ?_ hsec_free ?_ hrange'
          · intro i'
            by_cases e : i' = j
            · rw [e]; simp [live, r3, g1sl, hslot]
            · simp [live, r2 i' e, g1sl]
          · intro i' hl
            have e : i' ≠ j := fun e => by rw [e] at hl; exact hjf hl
            rw [r2 i' e, g1sl]
          · intro s hs; rw [r1]; exact g1o s hs
          · intro s hs; rw [r1] at hs; exact alloc1 s hs
        · rw [List.take_of_length_le (by simp only [List.length_singleton]; omega)]
          rw [← run_append, ← hE, hg2]
          have := new_ok g2 0 n3 (fun _ _ => rfl) (Or.inl (by rw [n2 i (by omega), g1sl]; exact hx.1))
            (by rw [n2 i (by omega), g1sl]) (by rw [n2 i (by omega), g1sl])
          simpa using this
    · -- the old entry killed
      rw [run_append, hg1, hg2]
      rcases Nat.eq_zero_or_pos (k - ((writeChain pairs) ++ newEntry j x P .file N first).length) with h0 | h0
      · rw [h0]
        have := new_ok g2 0 n3 (fun _ _ => rfl) (Or.inl (by rw [n2 i (by omega), g1sl]; exact hx.1))
          (by rw [n2 i (by omega), g1sl]) (by rw [n2 i (by omega), g1sl])
        simpa using this
      · rw [List.take_of_length_le (by simp only [List.length_singleton]; omega)]
        have := new_ok (run g2 [.kill i]) 0 (by simp [run, apply, Prim.sec, Prim.slot, n3])
          (fun i' h => by simp [run, apply, Prim.sec, Prim.slot, h])
          (Or.inr (by simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot]))
          (by simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot, n2 i (by omega), g1sl])
          (by simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot, n2 i (by omega), g1sl])
        simpa using this
  · -- the old sectors erased
    rw [run_append, run_append, hg1, hg2]
    exact new_ok (run g2 [.kill i]) _ (by simp [run, apply, Prim.sec, Prim.slot, n3])
      (fun i' h => by simp [run, apply, Prim.sec, Prim.slot, h])
      (Or.inr (by simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot]))
      (by simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot, n2 i (by omega), g1sl])
      (by simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot, n2 i (by omega), g1sl])

/-- **Replacing a file, with a RESET anywhere in it.** After any number
`k` of the kernel's writes and then the repair, the file system is well
formed again, and every file reads as before, or file `x` reads as its new
data and every other file as before. -/
theorem replace_crash (f : Flash) (hinv : Inv f) (x i j : Nat) (pairs : List (Nat × List Byte))
    (hi : i < nSlots) (hj : j < nSlots) (hij : i < j) (hx : holds f x i)
    (hfile : (f.slots i).type = some .file) (hslot : f.slots j = {})
    (hnd : (pairs.map Prod.fst).Nodup) (hfree : ∀ p ∈ pairs, f.secs p.1 = {})
    (hlen : pairs.length ≤ nSec) (hrange : ∀ p ∈ pairs, secFirst ≤ p.1 ∧ p.1 < secEnd) (k : Nat) :
    let g := repair (run f ((replaceOps i j x ((f.slots i).parent.getD 0)
      ((f.slots i).name.getD "") pairs (chainOf f i)).take k))
    Inv g ∧ (view g = view f ∨ view g = replaced (view f) x (pairs.map Prod.snd).flatten) := by
  intro g
  obtain ⟨h1, h2⟩ := repair_ok _ (replace_repair f hinv x i j pairs hi hj hij hx hslot hnd hfree hlen
    hrange k)
  refine ⟨h1, ?_⟩
  simp only [g, h2]
  exact replace_atomic f hinv x i j pairs hi hj hij hx hfile hslot hnd hfree hlen k

end GpFs
