import Gp8.Fs.Rename

/-!
# GPFS crash safety, part 9: writing a new file

`f_open` of a name that does not exist writes the new file's entry at
once, with no data (`fs_newent`); `fs_wbyte` allocates the first sector at
the first byte and records it in the entry, and the data follows as for a
replaced file (`createOps`). The entry is live while the file is written,
so a new file is not atomic: what a RESET leaves of it is what was written
so far.

* `create_atomic`: with a RESET after any number of the kernel's writes,
  every file reads as before, or the new file exists and reads as a prefix
  of its data, and every other file reads as before.
* `create_done`: when all the writes are made, the file reads as its data.
* `create_repair`, `create_crash`: every RESET point is repairable, and
  after the repair (which finishes the last sector's count) the file system
  is well formed with one of those views.
-/

namespace GpFs

/-! ## A chain cut anywhere -/

theorem chainOk_head {secs : Nat → Sector} {t : Nat} {c : List Nat} (h : ChainOk secs (some t) c) :
    c.head? = some t := by
  cases c with
  | nil => simp [ChainOk] at h
  | cons u c => obtain ⟨rfl, -⟩ := h; rfl

/-- The four writes that move to the next sector `t`, cut after `m`. -/
theorem header_prefix (g1 : Flash) (s t : Nat) (d : List Byte) (hst : s ≠ t)
    (hs : g1.secs s = { alloc := true, data := d }) (ht : g1.secs t = {}) (m : Nat) (hm : m ≤ 4) :
    let h := run g1 ([.alloc t, .link s t, .count s d.length, .seal s].take m)
    h.slots = g1.slots ∧ (∀ u, u ≠ s → u ≠ t → h.secs u = g1.secs u) ∧
    (h.secs s).alloc = true ∧ (h.secs s).visible = d ∧
    ((h.secs s).next = none ∨ (h.secs s).next = some t ∧ h.secs t = { alloc := true }) := by
  intro h
  have hts : t ≠ s := Ne.symm hst
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, fun u h1 h2 => ?_, ?_, ?_, ?_⟩ <;>
    first
    | simp [h, run, apply, Prim.sec, Prim.slot, Prim.onSec, upd, hs, ht, hst, h1, h2]
    | simp [h, run, apply, Prim.sec, Prim.slot, Prim.onSec, upd, hs, ht, hst, hts, Sector.visible]

/-- Writing from sector `s` (allocated, empty) through `rest` (free
sectors, all different), cut after any number `k` of writes: the slots and
every other sector are as they were, and from `s` runs a chain of some of
these sectors that reads as a prefix of the data. -/
theorem writing_prefix : ∀ (rest : List (Nat × List Byte)) (g : Flash) (s : Nat) (d : List Byte)
    (k : Nat), g.secs s = { alloc := true } → (s :: rest.map Prod.fst).Nodup →
    (∀ p ∈ rest, g.secs p.1 = {}) →
    let h := run g ((secBytes s d ++ writeRest s d rest).take k)
    h.slots = g.slots ∧ (∀ u, u ∉ s :: rest.map Prod.fst → h.secs u = g.secs u) ∧
    ∃ c, ChainOk h.secs (some s) c ∧ c.Nodup ∧ (∀ u ∈ c, u ∈ s :: rest.map Prod.fst) ∧
      c.length ≤ rest.length + 1 ∧
      c.flatMap (fun u => (h.secs u).visible) <+: d ++ (rest.map Prod.snd).flatten
  | rest, g, s, d, k, hs, hnd, hfree => by
    intro h
    simp only [h]
    rw [run_take_append]
    split
    · -- in the first sector's bytes
      rename_i hk
      have e : (secBytes s d).take k = secBytes s (d.take k) := by
        simp only [secBytes, List.map_take]
      rw [e]
      obtain ⟨b1, b2⟩ := run_secBytes g s (d.take k)
      have bs : (run g (secBytes s (d.take k))).secs s = { alloc := true, data := d.take k } := by
        rw [b1]; simp [hs]
      refine ⟨b2, fun u hu => ?_, [s], ?_, by simp, by simp, by simp, ?_⟩
      · have : u ≠ s := by intro e; apply hu; simp [e]
        rw [b1, upd_other _ _ this]
      · exact ⟨rfl, by rw [bs], by rw [bs]; rfl, trivial⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bs, Sector.visible]
        exact (List.take_prefix k d).trans (List.prefix_append _ _)
    · -- past them
      rename_i hk
      obtain ⟨b1, b2⟩ := run_secBytes g s d
      generalize hg1 : run g (secBytes s d) = g1 at b1 b2 ⊢
      have g1s : g1.secs s = { alloc := true, data := d } := by rw [b1]; simp [hs]
      have g1o : ∀ u, u ≠ s → g1.secs u = g.secs u := by intro u hu; rw [b1, upd_other _ _ hu]
      have hm1 : 1 ≤ k - (secBytes s d).length := by omega
      generalize k - (secBytes s d).length = m at hm1 ⊢
      match rest, hnd, hfree with
      | [], _, _ =>
        -- the count and the seal
        have hcases : m = 1 ∨ 2 ≤ m := by omega
        have res : (run g1 ((writeRest s d []).take m)).slots = g1.slots ∧
            (∀ u, u ≠ s → (run g1 ((writeRest s d []).take m)).secs u = g1.secs u) ∧
            ((run g1 ((writeRest s d []).take m)).secs s).alloc = true ∧
            ((run g1 ((writeRest s d []).take m)).secs s).next = none ∧
            ((run g1 ((writeRest s d []).take m)).secs s).visible = d := by
          rcases hcases with rfl | h2
          · refine ⟨rfl, fun u hu => ?_, ?_, ?_, ?_⟩
            · simp [writeRest, run, apply, Prim.sec, Prim.onSec, upd, hu]
            all_goals simp [writeRest, run, apply, Prim.sec, Prim.onSec, upd, g1s, Sector.visible]
          · rw [List.take_of_length_le (by simp [writeRest]; omega)]
            refine ⟨rfl, fun u hu => ?_, ?_, ?_, ?_⟩
            · simp [writeRest, run, apply, Prim.sec, Prim.onSec, upd, hu]
            all_goals simp [writeRest, run, apply, Prim.sec, Prim.onSec, upd, g1s, Sector.visible]
        obtain ⟨r1, r2, r3, r4, r5⟩ := res
        refine ⟨by rw [r1, b2], fun u hu => ?_, [s], ⟨rfl, r3, r4, trivial⟩, by simp, by simp,
          by simp, ?_⟩
        · have : u ≠ s := by simpa using hu
          rw [r2 u this, g1o u this]
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, r5, List.map_nil,
            List.flatten_nil]
          exact List.prefix_refl d
      | (t, e) :: rest', hnd, hfree =>
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        obtain ⟨⟨hst, hsr⟩, htr, hnd'⟩ := hnd
        have ht : g.secs t = {} := hfree (t, e) (by simp)
        have g1t : g1.secs t = {} := by rw [g1o t (Ne.symm hst)]; exact ht
        simp only [writeRest, List.append_assoc]
        rw [run_take_append]
        split
        · -- moving to the next sector
          rename_i hm4
          obtain ⟨p1, p2, p3, p4, p5⟩ := header_prefix g1 s t d hst g1s g1t m (by simpa using hm4)
          generalize run g1 ([.alloc t, .link s t, .count s d.length, .seal s].take m) = h2
            at p1 p2 p3 p4 p5
          have frame : ∀ u, u ∉ s :: (t, e).1 :: rest'.map Prod.fst → h2.secs u = g.secs u := by
            intro u hu
            simp only [List.mem_cons, not_or] at hu
            rw [p2 u hu.1 hu.2.1, g1o u hu.1]
          rcases p5 with p5 | ⟨p5, p6⟩
          · refine ⟨by rw [p1, b2], frame, [s], ⟨rfl, p3, p5, trivial⟩, by simp, by simp,
              by simp, ?_⟩
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, p4]
            exact List.prefix_append _ _
          · refine ⟨by rw [p1, b2], frame, [s, t], ⟨rfl, p3, p5, rfl, by rw [p6], by rw [p6]; rfl,
              trivial⟩, by simp [hst], by simp, by simp, ?_⟩
            have v6 : ({ alloc := true } : Sector).visible = [] := rfl
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, p4, p6, v6]
            exact List.prefix_append _ _
        · -- in the next sector: the rest, from `t`
          rename_i hm4
          have q := header_prefix g1 s t d hst g1s g1t 4 (Nat.le_refl 4)
          rw [show ([Prim.alloc t, .link s t, .count s d.length, .seal s] : List Prim).take 4 =
            [Prim.alloc t, .link s t, .count s d.length, .seal s] from rfl] at q
          obtain ⟨q1, q2, q3, q4, q5⟩ := q
          generalize hg2 : run g1 [.alloc t, .link s t, .count s d.length, .seal s] = g2
            at q1 q2 q3 q4 q5 ⊢
          have q5' : (g2.secs s).next = some t ∧ g2.secs t = { alloc := true } := by
            rcases q5 with q5 | q5
            · exfalso; rw [← hg2] at q5; simp [run, apply, Prim.sec, Prim.onSec, upd, hst] at q5
            · exact q5
          have hfree' : ∀ p ∈ rest', g2.secs p.1 = {} := by
            intro p hp
            have h1 : p.1 ≠ s := fun e => hsr (e ▸ List.mem_map_of_mem hp)
            have h2 : p.1 ≠ t := fun e => htr (e ▸ List.mem_map_of_mem hp)
            rw [q2 _ h1 h2, g1o _ h1]; exact hfree p (by simp [hp])
          obtain ⟨i1, i2, c', i3, i4, i5, i6, i7⟩ :=
            writing_prefix rest' g2 t e
              (m - ([Prim.alloc t, .link s t, .count s d.length, .seal s] : List Prim).length)
              q5'.2 (List.nodup_cons.mpr ⟨htr, hnd'⟩) hfree'
          generalize run g2 ((secBytes t e ++ writeRest t e rest').take
              (m - ([Prim.alloc t, .link s t, .count s d.length, .seal s] : List Prim).length)) = h3
            at i1 i2 i3 i4 i5 i6 i7 ⊢
          have h3s : h3.secs s = g2.secs s := by
            apply i2; simp only [List.mem_cons, not_or]; exact ⟨hst, hsr⟩
          have hsc : s ∉ c' := by
            intro hm
            rcases List.mem_cons.mp (i5 s hm) with e' | e'
            · exact hst e'
            · exact hsr e'
          refine ⟨by rw [i1, q1, b2], fun u hu => ?_, s :: c', ?_, List.nodup_cons.mpr ⟨hsc, i4⟩,
            ?_, by simp; omega, ?_⟩
          · simp only [List.map_cons, List.mem_cons, not_or] at hu
            rw [i2 u (by simp only [List.mem_cons, not_or]; exact ⟨hu.2.1, hu.2.2⟩),
              q2 u hu.1 hu.2.1, g1o u hu.1]
          · exact ⟨rfl, by rw [h3s]; exact q3, by rw [h3s, q5'.1, chainOk_head i3],
              by rw [chainOk_head i3]; exact i3⟩
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · simp
            · exact List.mem_cons_of_mem _ (by simpa using i5 u hu)
          · simp only [List.flatMap_cons, h3s, q4, List.map_cons, List.flatten_cons]
            exact List.prefix_append_right_inj d |>.mpr i7

/-! ## The states while a new file is written -/

/-- The view with file `x` added. -/
def added (v : Nat → Option FileV) (x : Nat) (fv : FileV) : Nat → Option FileV :=
  fun y => if y = x then some fv else v y

/-- The new file's entry, with first sector `fi`. -/
def newSlot (x P : Nat) (N : String) (fi : Option Nat) : Slot :=
  { state := .live, id := some x, parent := some P, type := some .file, first := fi, name := some N }

/-- A state while new file `x` is written into slot `j` and the free
sectors `S`: the other slots and sectors are as in `f`; the new slot is not
live yet, or it is the new entry, whose chain runs through `S` and reads as
a prefix of the data. -/
structure Writing (f h : Flash) (x j P : Nat) (N : String) (S : List Nat) (data : List Byte) :
    Prop where
  slots : ∀ w, w ≠ j → h.slots w = f.slots w
  secs : ∀ u, u ∉ S → h.secs u = f.secs u
  entry : (h.slots j).state ≠ .live ∨
    ∃ fi, h.slots j = newSlot x P N fi ∧
      ChainOk h.secs fi (chainOf h j) ∧ (chainOf h j).Nodup ∧ (∀ u ∈ chainOf h j, u ∈ S) ∧
      contents h fi <+: data

section
variable {f h : Flash} {x j P : Nat} {N : String} {S : List Nat} {data : List Byte}

/-- The files other than `x` read as before. -/
theorem Writing.other (hw : Writing f h x j P N S data) (hinv : Inv f) (hjf : (f.slots j).state ≠ .live)
    (hS : ∀ u ∈ S, f.secs u = {}) {y : Nat} (hy : y ≠ x) : view h y = view f y := by
  have hh : ∀ w, holds h y w ↔ holds f y w := by
    intro w
    by_cases e : w = j
    · subst e
      have a : ¬ holds h y w := by
        intro hh
        rcases hw.entry with h1 | ⟨fi, h1, -⟩
        · exact h1 hh.1
        · rw [holds, h1] at hh; exact hy (Option.some.inj hh.2).symm
      exact iff_of_false a (fun hh => hjf hh.1)
    · simp [holds, hw.slots w e]
  unfold view
  rw [winner_congr f h y hh]
  cases hwin : winner f y with
  | none => rfl
  | some w =>
    obtain ⟨hwn, hhw⟩ := mem_of_winner hwin
    have hwj : w ≠ j := by intro e; subst e; exact hjf hhw.1
    have hc := (hinv.chain w hwn hhw.1).1
    have agree : ∀ u ∈ chainOf f w, h.secs u = f.secs u := fun u hu =>
      hw.secs u (fun hm => free_not_in_chain hinv (hS u hm) hwn hhw.1 hu)
    have hci : chainOf h w = chainOf f w := chainOf_frame hc (hw.slots w hwj) agree
    have hw' : walk h.secs nSec (f.slots w).first = chainOf f w := by
      have := hci; unfold chainOf at this; rw [hw.slots w hwj] at this; exact this
    have e : (walk h.secs nSec (f.slots w).first).flatMap (fun s => (h.secs s).visible) =
        (walk f.secs nSec (f.slots w).first).flatMap (fun s => (f.secs s).visible) := by
      rw [hw']
      exact flatMap_congr' (fun s hs2 => by rw [agree s hs2])
    simp only [Option.map_some, fileAt, contents, hw.slots w hwj, e]

/-- Once the new entry is live, the new file reads through it. -/
theorem Writing.view_live (hw : Writing f h x j P N S data) (hinv : Inv f) (hj : j < nSlots)
    (hfresh : ∀ i, i < nSlots → ¬ holds f x i) (hjf : (f.slots j).state ≠ .live)
    (hS : ∀ u ∈ S, f.secs u = {}) {fi : Option Nat} (h1 : h.slots j = newSlot x P N fi) :
    view h = added (view f) x ⟨P, N, .file, contents h fi⟩ := by
  have only : ∀ w, w < nSlots → holds h x w → w = j := by
    intro w hwn hh
    by_cases e : w = j
    · exact e
    · exact absurd (by simpa [holds, hw.slots w e] using hh) (hfresh w hwn)
  funext y
  unfold added
  by_cases hy : y = x
  · subst hy
    simp only [ite_true]
    have hwin : winner h y = some j := by
      apply winner_eq_of_last hj (by simp [holds, h1, newSlot])
      intro i hi hh; rw [only i hi hh]; exact Nat.le_refl _
    simp [view, hwin, fileAt, h1, newSlot]
  · simp only [hy, ite_false]
    exact hw.other hinv hjf hS hy

/-- What a state of the writing reads as. -/
theorem Writing.view_eq (hw : Writing f h x j P N S data) (hinv : Inv f) (hj : j < nSlots)
    (hfresh : ∀ i, i < nSlots → ¬ holds f x i) (hjf : (f.slots j).state ≠ .live)
    (hS : ∀ u ∈ S, f.secs u = {}) :
    view h = view f ∨ ∃ pre, pre <+: data ∧ view h = added (view f) x ⟨P, N, .file, pre⟩ := by
  have hfx : view f x = none := by
    unfold view
    cases hwin : winner f x with
    | none => rfl
    | some w => exact absurd (mem_of_winner hwin).2 (hfresh w (mem_of_winner hwin).1)
  -- the holders of x are at most slot j
  have only : ∀ w, w < nSlots → holds h x w → w = j := by
    intro w hwn hh
    by_cases e : w = j
    · exact e
    · exact absurd (by simpa [holds, hw.slots w e] using hh) (hfresh w hwn)
  rcases hw.entry with h1 | ⟨fi, h1, -, -, -, hpre⟩
  · left
    funext y
    by_cases hy : y = x
    · subst hy
      rw [hfx]
      unfold view
      cases hwin : winner h y with
      | none => rfl
      | some w =>
        obtain ⟨hwn, hh⟩ := mem_of_winner hwin
        rw [only w hwn hh] at hh
        exact absurd hh.1 h1
    · exact hw.other hinv hjf hS hy
  · exact Or.inr ⟨contents h fi, hpre, hw.view_live hinv hj hfresh hjf hS h1⟩

/-- Every state of the writing is repairable. -/
theorem Writing.repairable (hw : Writing f h x j P N S data) (hinv : Inv f)
    (hjf : (f.slots j).state ≠ .live) (hS : ∀ u ∈ S, f.secs u = {})
    (hrange : ∀ u ∈ S, secFirst ≤ u ∧ u < secEnd) : Repairable h := by
  have out : ∀ w, w < nSlots → live f w → ∀ u ∈ chainOf f w, u ∉ S :=
    fun w hwn hl u hu hm => free_not_in_chain hinv (hS u hm) hwn hl hu
  have chw : ∀ w, w ≠ j → w < nSlots → live f w → chainOf h w = chainOf f w := by
    intro w e hwn hl
    exact chainOf_frame (hinv.chain w hwn hl).1 (hw.slots w e)
      (fun u hu => hw.secs u (out w hwn hl u hu))
  have livew : ∀ w, w ≠ j → (live h w ↔ live f w) := by
    intro w e; simp [live, hw.slots w e]
  have jchain : live h j → ChainOk h.secs (h.slots j).first (chainOf h j) ∧ (chainOf h j).Nodup ∧
      ∀ u ∈ chainOf h j, u ∈ S := by
    intro hl
    rcases hw.entry with h1 | ⟨fi, h1, c1, c2, c3, -⟩
    · exact absurd hl h1
    · rw [h1]; exact ⟨c1, c2, c3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w hwn hl _
    by_cases e : w = j
    · subst e; exact ⟨(jchain hl).1, (jchain hl).2.1⟩
    · have hlf := (livew w e).mp hl
      rw [chw w e hwn hlf, hw.slots w e]
      obtain ⟨c1, c2⟩ := hinv.chain w hwn hlf
      exact ⟨chainOk_frame c1 (fun u hu => hw.secs u (out w hwn hlf u hu)), c2⟩
  · intro a b ha hb hla hlb _ _ hab u hu
    by_cases ea : a = j
    · subst ea
      have eb : b ≠ a := Ne.symm hab
      rw [chw b eb hb ((livew b eb).mp hlb)]
      exact fun hm => out b hb ((livew b eb).mp hlb) u hm ((jchain hla).2.2 u hu)
    · rw [chw a ea ha ((livew a ea).mp hla)] at hu
      by_cases eb : b = j
      · subst eb
        exact fun hm => out a ha ((livew a ea).mp hla) u hu ((jchain hlb).2.2 u hm)
      · rw [chw b eb hb ((livew b eb).mp hlb)]
        exact hinv.disjoint a b ha hb ((livew a ea).mp hla) ((livew b eb).mp hlb) hab u hu
  · intro u hu
    by_cases hm : u ∈ S
    · exact hrange u hm
    · rw [hw.secs u hm] at hu; exact hinv.range u hu

end

/-! ## Every RESET point is a state of the writing -/

theorem walk_none (secs : Nat → Sector) (n : Nat) : walk secs n none = [] := by
  cases n <;> rfl

/-- **The states of a new file's writing.** -/
theorem create_writing (f : Flash) (x j P : Nat) (N : String) (pairs : List (Nat × List Byte))
    (hslot : f.slots j = {}) (hnd : (pairs.map Prod.fst).Nodup)
    (hfree : ∀ p ∈ pairs, f.secs p.1 = {}) (hlen : pairs.length ≤ nSec) (k : Nat) :
    Writing f (run f ((createOps j x P N pairs).take k)) x j P N (pairs.map Prod.fst)
      (pairs.map Prod.snd).flatten := by
  obtain ⟨n1, n2, n3⟩ := newEntry_slot f j x P .file N none hslot
  obtain ⟨E0, hE, hE0⟩ := newEntry_split j x P .file N none
  -- the entry's fields: not live yet
  have fields : ∀ m, Writing f (run f (E0.take m)) x j P N (pairs.map Prod.fst)
      (pairs.map Prod.snd).flatten := by
    intro m
    obtain ⟨r1, r2, r3⟩ := run_fields f j (E0.take m) (fun p hp => hE0 p (List.mem_of_mem_take hp))
    exact ⟨r2, fun u _ => by rw [r1], Or.inl (by rw [r3, hslot]; simp)⟩
  generalize hg2 : run f (newEntry j x P .file N none) = g2 at n1 n2 n3
  -- the entry live, with no data: an empty file
  have empty : ∀ g : Flash, g.slots = g2.slots → (∀ u, u ∉ pairs.map Prod.fst → g.secs u = f.secs u) →
      Writing f g x j P N (pairs.map Prod.fst) (pairs.map Prod.snd).flatten := by
    intro g hsl hsec
    refine ⟨fun w e => by rw [hsl, n2 w e], hsec, Or.inr ⟨none, by rw [hsl, n1]; rfl, ?_⟩⟩
    have hc : chainOf g j = [] := by unfold chainOf; rw [hsl, n1]; exact walk_none _ _
    rw [hc]
    exact ⟨trivial, List.nodup_nil, by simp, by simp [contents, walk_none]⟩
  have entry : ∀ m, Writing f (run f ((newEntry j x P .file N none).take m)) x j P N
      (pairs.map Prod.fst) (pairs.map Prod.snd).flatten := by
    intro m
    rw [hE, run_take_append]
    split
    · exact fields m
    · rw [List.take_of_length_le (by simp only [List.length_singleton]; omega), ← run_append, ← hE,
        hg2]
      exact empty g2 rfl (fun u _ => by rw [n3])
  match pairs, hnd, hfree, hlen with
  | [], _, _, _ => exact entry k
  | (s, d) :: rest, hnd, hfree, hlen =>
    have hs0 : f.secs s = {} := hfree (s, d) (by simp)
    simp only [createOps]
    rw [run_take_append]
    split
    · rw [run_take_append]
      split
      · exact entry k
      · rename_i h1 h2
        rw [hg2]
        rcases (by simp at h1 h2 ⊢; omega :
            k - (newEntry j x P .file N none).length = 1 ∨
            k - (newEntry j x P .file N none).length = 2) with e | e <;> rw [e]
        · -- the first sector allocated
          apply empty
          · simp [run, apply, Prim.sec]
          · intro u hu
            have : u ≠ s := by intro e; apply hu; simp [e]
            simp [run, apply, Prim.sec, Prim.onSec, upd, this, n3]
        · -- and recorded in the entry: a chain of one empty sector
          rw [show ([Prim.alloc s, .field j (.first s)] : List Prim).take 2 =
            [Prim.alloc s, .field j (.first s)] from rfl]
          have gs : (run g2 [.alloc s, .field j (.first s)]).secs =
              upd g2.secs s { alloc := true } := by
            simp [run, apply, Prim.sec, Prim.slot, Prim.onSec, n3, hs0]
          have gj : (run g2 [.alloc s, .field j (.first s)]).slots j =
              newSlot x P N (some s) := by
            simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, n1, newSlot]
          have go : ∀ w, w ≠ j → (run g2 [.alloc s, .field j (.first s)]).slots w = g2.slots w := by
            intro w e; simp [run, apply, Prim.sec, Prim.slot, e]
          have hc : chainOf (run g2 [.alloc s, .field j (.first s)]) j = [s] := by
            unfold chainOf; rw [gj, gs]; simp [walk, nSec, newSlot, upd]
          refine ⟨fun w e => by rw [go w e, n2 w e], fun u hu => ?_, Or.inr ⟨some s, gj, ?_⟩⟩
          · have : u ≠ s := by intro e; apply hu; simp [e]
            rw [gs, upd_other _ _ this, n3]
          · rw [hc]
            refine ⟨⟨rfl, by rw [gs]; simp, by rw [gs]; simp, trivial⟩, by simp, by simp, ?_⟩
            have hw : walk (run g2 [.alloc s, .field j (.first s)]).secs nSec (some s) = [s] := by
              have := hc; unfold chainOf at this; rw [gj] at this; exact this
            unfold contents
            rw [hw]
            rw [gs]
            simp [Sector.visible]
    · -- the data
      rename_i hk
      rw [run_append, hg2]
      have gs : (run g2 [.alloc s, .field j (.first s)]).secs = upd g2.secs s { alloc := true } := by
        simp [run, apply, Prim.sec, Prim.slot, Prim.onSec, n3, hs0]
      have gj : (run g2 [.alloc s, .field j (.first s)]).slots j =
          newSlot x P N (some s) := by
        simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, n1, newSlot]
      have go : ∀ w, w ≠ j → (run g2 [.alloc s, .field j (.first s)]).slots w = g2.slots w := by
        intro w e; simp [run, apply, Prim.sec, Prim.slot, e]
      generalize run g2 [.alloc s, .field j (.first s)] = g4 at gs gj go
      have hfree' : ∀ p ∈ rest, g4.secs p.1 = {} := by
        intro p hp
        have : p.1 ≠ s := by
          intro e; simp only [List.map_cons, List.nodup_cons] at hnd
          exact hnd.1 (e ▸ List.mem_map_of_mem hp)
        rw [gs, upd_other _ _ this, n3]; exact hfree p (by simp [hp])
      obtain ⟨w1, w2, c, w3, w4, w5, w6, w7⟩ :=
        writing_prefix rest g4 s d _ (by rw [gs]; simp) (by simpa using hnd) hfree'
      generalize run g4 ((secBytes s d ++ writeRest s d rest).take _) = h at w1 w2 w3 w4 w5 w6 w7
      have hj : h.slots j = newSlot x P N (some s) := by rw [w1, gj]
      have hwalk : walk h.secs nSec (some s) = c :=
        walk_of_chainOk w3 (by have := w6; simp at hlen; omega)
      have hc : chainOf h j = c := by unfold chainOf; rw [hj]; exact hwalk
      refine ⟨fun w e => by rw [w1, go w e, n2 w e], fun u hu => ?_, Or.inr ⟨some s, hj, ?_⟩⟩
      · have hus : u ≠ s := by intro e; apply hu; simp [e]
        rw [w2 u hu, gs, upd_other _ _ hus, n3]
      · rw [hc]
        refine ⟨w3, w4, w5, ?_⟩
        simp only [contents, hwalk]
        simpa using w7

/-! ## Writing a new file -/

theorem free_of_pairs {f : Flash} {pairs : List (Nat × List Byte)}
    (hfree : ∀ p ∈ pairs, f.secs p.1 = {}) : ∀ u ∈ pairs.map Prod.fst, f.secs u = {} := by
  intro u hu; simp at hu; obtain ⟨d, hd⟩ := hu; exact hfree (u, d) hd

/-- **Writing a new file.** File `x`, whose id no slot holds, is created in
the unused slot `j` and written with the data in `pairs` (free sectors,
each with its bytes). After any number `k` of the kernel's writes, every
file reads as before, or file `x` exists and reads as a prefix of its data
and every other file as before. -/
theorem create_atomic (f : Flash) (hinv : Inv f) (x j P : Nat) (N : String)
    (pairs : List (Nat × List Byte)) (hj : j < nSlots) (hfresh : ∀ i, i < nSlots → ¬ holds f x i)
    (hslot : f.slots j = {}) (hnd : (pairs.map Prod.fst).Nodup)
    (hfree : ∀ p ∈ pairs, f.secs p.1 = {}) (hlen : pairs.length ≤ nSec) (k : Nat) :
    view (run f ((createOps j x P N pairs).take k)) = view f ∨
      ∃ pre, pre <+: (pairs.map Prod.snd).flatten ∧
        view (run f ((createOps j x P N pairs).take k)) = added (view f) x ⟨P, N, .file, pre⟩ :=
  (create_writing f x j P N pairs hslot hnd hfree hlen k).view_eq hinv hj hfresh
    (by rw [hslot]; simp) (free_of_pairs hfree)

/-- **A new file, written to the end**, reads as its data. -/
theorem create_done (f : Flash) (hinv : Inv f) (x j P : Nat) (N : String)
    (pairs : List (Nat × List Byte)) (hj : j < nSlots) (hfresh : ∀ i, i < nSlots → ¬ holds f x i)
    (hslot : f.slots j = {}) (hnd : (pairs.map Prod.fst).Nodup)
    (hfree : ∀ p ∈ pairs, f.secs p.1 = {}) (hlen : pairs.length ≤ nSec) :
    view (run f (createOps j x P N pairs)) =
      added (view f) x ⟨P, N, .file, (pairs.map Prod.snd).flatten⟩ := by
  have hw := create_writing f x j P N pairs hslot hnd hfree hlen (createOps j x P N pairs).length
  rw [List.take_length] at hw
  have hjf : (f.slots j).state ≠ .live := by rw [hslot]; simp
  obtain ⟨n1, n2, n3⟩ := newEntry_slot f j x P .file N none hslot
  generalize hg2 : run f (newEntry j x P .file N none) = g2 at n1 n2 n3
  match pairs, hnd, hfree, hlen, hw with
  | [], _, _, _, hw =>
    have h1 : (run f (createOps j x P N [])).slots j = newSlot x P N none := by
      simp only [createOps]; rw [hg2, n1]; rfl
    rw [hw.view_live hinv hj hfresh hjf (free_of_pairs (by simp)) h1]
    simp [contents, walk_none]
  | (s, d) :: rest, hnd, hfree, hlen, hw =>
    have hs0 : f.secs s = {} := hfree (s, d) (by simp)
    have e : run f (createOps j x P N ((s, d) :: rest)) =
        run (run (run g2 [.alloc s, .field j (.first s)]) (secBytes s d)) (writeRest s d rest) := by
      simp only [createOps, run_append, hg2]
    have gs : (run g2 [.alloc s, .field j (.first s)]).secs = upd g2.secs s { alloc := true } := by
      simp [run, apply, Prim.sec, Prim.slot, Prim.onSec, n3, hs0]
    have gj : (run g2 [.alloc s, .field j (.first s)]).slots j = newSlot x P N (some s) := by
      simp [run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, n1, newSlot]
    generalize run g2 [.alloc s, .field j (.first s)] = g4 at gs gj e
    obtain ⟨b1, b2⟩ := run_secBytes g4 s d
    generalize run g4 (secBytes s d) = g5 at b1 b2 e
    have g5s : g5.secs s = { alloc := true, data := d } := by rw [b1, gs]; simp
    have hfree5 : ∀ p ∈ rest, g5.secs p.1 = {} := by
      intro p hp
      have : p.1 ≠ s := by
        intro e; simp only [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (e ▸ List.mem_map_of_mem hp)
      rw [b1, upd_other _ _ this, gs, upd_other _ _ this, n3]; exact hfree p (by simp [hp])
    obtain ⟨c1, -, c3, c4⟩ := writeRest_chain rest g5 s d g5s (by simpa using hnd) hfree5
    rw [e] at hw ⊢
    have h1 : (run g5 (writeRest s d rest)).slots j = newSlot x P N (some s) := by rw [c1, b2, gj]
    rw [hw.view_live hinv hj hfresh hjf (free_of_pairs hfree) h1]
    have hwalk : walk (run g5 (writeRest s d rest)).secs nSec (some s) = s :: rest.map Prod.fst :=
      walk_of_chainOk c3 (by simpa using hlen)
    have hdata : contents (run g5 (writeRest s d rest)) (some s) =
        (((s, d) :: rest).map Prod.snd).flatten := by
      unfold contents
      rw [hwalk]
      exact flatMap_visible _ ((s, d) :: rest) (fun p hp => (c4 p hp).1)
    rw [hdata]

/-- **The repair after a RESET in a new file's writing.** Every RESET
point is repairable. -/
theorem create_repair (f : Flash) (hinv : Inv f) (x j P : Nat) (N : String)
    (pairs : List (Nat × List Byte)) (hslot : f.slots j = {}) (hnd : (pairs.map Prod.fst).Nodup)
    (hfree : ∀ p ∈ pairs, f.secs p.1 = {}) (hlen : pairs.length ≤ nSec)
    (hrange : ∀ p ∈ pairs, secFirst ≤ p.1 ∧ p.1 < secEnd) (k : Nat) :
    Repairable (run f ((createOps j x P N pairs).take k)) :=
  (create_writing f x j P N pairs hslot hnd hfree hlen k).repairable hinv (by rw [hslot]; simp)
    (free_of_pairs hfree)
    (by intro u hu; simp at hu; obtain ⟨d, hd⟩ := hu; exact hrange (u, d) hd)

/-- **Writing a new file, with a RESET anywhere in it.** After any number
`k` of the kernel's writes and then the repair, the file system is well
formed again, and every file reads as before, or file `x` exists and reads
as a prefix of its data and every other file as before. -/
theorem create_crash (f : Flash) (hinv : Inv f) (x j P : Nat) (N : String)
    (pairs : List (Nat × List Byte)) (hj : j < nSlots) (hfresh : ∀ i, i < nSlots → ¬ holds f x i)
    (hslot : f.slots j = {}) (hnd : (pairs.map Prod.fst).Nodup)
    (hfree : ∀ p ∈ pairs, f.secs p.1 = {}) (hlen : pairs.length ≤ nSec)
    (hrange : ∀ p ∈ pairs, secFirst ≤ p.1 ∧ p.1 < secEnd) (k : Nat) :
    let g := repair (run f ((createOps j x P N pairs).take k))
    Inv g ∧ (view g = view f ∨
      ∃ pre, pre <+: (pairs.map Prod.snd).flatten ∧ view g = added (view f) x ⟨P, N, .file, pre⟩) := by
  intro g
  obtain ⟨h1, h2⟩ := repair_ok _ (create_repair f hinv x j P N pairs hslot hnd hfree hlen hrange k)
  refine ⟨h1, ?_⟩
  simp only [g, h2]
  exact create_atomic f hinv x j P N pairs hj hfresh hslot hnd hfree hlen k

end GpFs
