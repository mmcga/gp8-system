import Gp8.Fs.Rename

/-!
# GPFS crash safety, part 10: two tables, and compaction

The table of entries lives in one of two flash sectors (16 and 17). Each
starts with a header, `GPFS` and a generation byte. When the table fills,
`fs_compact` (`kernel/fs.asm`) copies the live entries, in order, into the
other sector, then writes that sector's header, then erases the old one.
`fs_mount` uses the sector whose header is valid, and when both are (a
RESET in a compaction) the one whose generation is one more than the
other's; the repair then erases the other (`REP_TAB`).

* `Disk`: both table sectors (header and slots) and the data sectors;
  `Disk.active` is the table `fs_mount` picks, and `Disk.flash` the
  one-table `Flash` that every other part of the model is about.
* `runD_active`: every update other than a compaction writes through the
  active table, so the theorems about `Flash` (create, replace, delete,
  rename) hold for the disk as they are.
* `compact_steps`: with a RESET after any number of a compaction's
  writes, mounting finds the old table or the compacted one
  (`compacted`); `view_compacted` and `compacted_inv`: the compacted table
  reads as the old one did and is well formed when the old one was, with
  its slots from the last copied one on free (`compacted_free`). So a
  compaction changes no file at any RESET point (`compact_atomic`).
* `repairTab`: erasing the older table after a RESET in a compaction
  changes nothing mounting finds.

The model's compaction copies the live slots of 1-127; the kernel's stops
at `fs_free`, the first free slot, after which no slot is live.
-/

namespace GpFs

/-! ## Two tables -/

/-- A table sector: its header, `GPFS` (how many of its bytes are
programmed) and the generation byte, and its slots. -/
structure Table where
  magic : Nat := 0
  gen : Option Byte := none
  slots : Nat → Slot := fun _ => {}

/-- `fs_hdrok`: the header reads `GPFS`. -/
def Table.valid (tb : Table) : Bool := decide (4 ≤ tb.magic)

/-- `fs_hdrgen`: the generation byte (`0xFF` while erased). -/
def Table.genByte (tb : Table) : Byte := tb.gen.getD 0xFF

/-- Both table sectors (`false` is sector 16, `true` 17) and the data
sectors. -/
structure Disk where
  tab : Bool → Table
  secs : Nat → Sector

/-- The table `fs_mount` uses: the one whose header is valid; when both
are, table 1 if its generation is table 0's plus one, else table 0. -/
def Disk.active (d : Disk) : Bool :=
  if (d.tab false).valid && (d.tab true).valid then
    decide ((d.tab true).genByte = (d.tab false).genByte + 1)
  else (d.tab true).valid

/-- The file system as mounting finds it. -/
def Disk.flash (d : Disk) : Flash := ⟨(d.tab d.active).slots, d.secs⟩

/-- One write to the disk. -/
inductive DPrim where
  /-- a write of the one-table model, through table `t` -/
  | op (t : Bool) (p : Prim)
  /-- the next byte of table `t`'s `GPFS` -/
  | magic (t : Bool)
  /-- table `t`'s generation byte -/
  | gen (t : Bool) (g : Byte)
  /-- erase table `t` -/
  | taberase (t : Bool)

def tupd (g : Bool → Table) (t : Bool) (v : Table) : Bool → Table :=
  fun b => if b = t then v else g b

@[simp] theorem tupd_same (g : Bool → Table) (t : Bool) (v : Table) : tupd g t v t = v := by
  simp [tupd]

@[simp] theorem tupd_not (g : Bool → Table) (t : Bool) (v : Table) : tupd g t v (!t) = g (!t) := by
  cases t <;> simp [tupd]

@[simp] theorem tupd_not' (g : Bool → Table) (t : Bool) (v : Table) : tupd g (!t) v t = g t := by
  cases t <;> simp [tupd]

def Disk.step (d : Disk) : DPrim → Disk
  | .op t p =>
    let f' := apply ⟨(d.tab t).slots, d.secs⟩ p
    { tab := tupd d.tab t { d.tab t with slots := f'.slots }, secs := f'.secs }
  | .magic t => { d with tab := tupd d.tab t { d.tab t with magic := (d.tab t).magic + 1 } }
  | .gen t g => { d with tab := tupd d.tab t { d.tab t with gen := some g } }
  | .taberase t => { d with tab := tupd d.tab t {} }

/-- A list of disk writes, in order. -/
def runD (d : Disk) (ps : List DPrim) : Disk := ps.foldl Disk.step d

@[simp] theorem runD_nil (d : Disk) : runD d [] = d := rfl

@[simp] theorem runD_cons (d : Disk) (p : DPrim) (ps : List DPrim) :
    runD d (p :: ps) = runD (d.step p) ps := rfl

theorem runD_append (d : Disk) (ps qs : List DPrim) : runD d (ps ++ qs) = runD (runD d ps) qs := by
  simp [runD, List.foldl_append]

/-- The active table when only one header is valid. -/
theorem active_of {d : Disk} {t : Bool} (h1 : (d.tab t).valid = true)
    (h2 : (d.tab (!t)).valid = false) : d.active = t := by
  cases t <;> simp_all [Disk.active]

/-- The active table depends only on the headers. -/
theorem active_congr {d e : Disk}
    (h : ∀ t, (e.tab t).magic = (d.tab t).magic ∧ (e.tab t).gen = (d.tab t).gen) :
    e.active = d.active := by
  unfold Disk.active Table.valid Table.genByte
  rw [(h true).1, (h true).2, (h false).1, (h false).2]

/-! ## Updates through the active table -/

/-- Writes of the one-table model through table `t` change its slots as
they change a `Flash`, and the data sectors; nothing else. -/
theorem runD_op (D : Disk) (t : Bool) (ps : List Prim) :
    (runD D (ps.map (.op t))).tab t =
        { D.tab t with slots := (run ⟨(D.tab t).slots, D.secs⟩ ps).slots } ∧
      (runD D (ps.map (.op t))).tab (!t) = D.tab (!t) ∧
      (runD D (ps.map (.op t))).secs = (run ⟨(D.tab t).slots, D.secs⟩ ps).secs := by
  induction ps generalizing D with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨h1, h2, h3⟩ := ih (D.step (.op t p))
    simp only [List.map_cons, runD_cons, run_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [Disk.step]
    · rw [h2]; simp [Disk.step]
    · rw [h3]; simp [Disk.step]

/-- **Updates are through the active table.** Writes of the one-table
model through the active table leave it active, and the disk mounts as
the `Flash` they leave: so `create_crash`, `replace_crash`,
`delete_crash` and `rename_crash` hold for the disk. -/
theorem runD_active (d : Disk) (ps : List Prim) :
    (runD d (ps.map (.op d.active))).active = d.active ∧
      (runD d (ps.map (.op d.active))).flash = run d.flash ps := by
  obtain ⟨h1, h2, h3⟩ := runD_op d d.active ps
  have ha : (runD d (ps.map (.op d.active))).active = d.active := by
    apply active_congr
    intro t
    by_cases e : t = d.active
    · subst e; rw [h1]; exact ⟨rfl, rfl⟩
    · have : t = !d.active := by cases t <;> cases h : d.active <;> simp_all
      subst this; rw [h2]; exact ⟨rfl, rfl⟩
  refine ⟨ha, ?_⟩
  simp only [Disk.flash, ha, h1, h3]

/-! ## The compacted table -/

/-- A slot's copy into slot `j`: its programmed fields, then its state. -/
def copySlot (j : Nat) (sl : Slot) : List Prim :=
  (sl.id.map fun v => Prim.field j (.id v)).toList ++
  (sl.parent.map fun v => Prim.field j (.parent v)).toList ++
  (sl.type.map fun v => Prim.field j (.type v)).toList ++
  (sl.first.map fun v => Prim.field j (.first v)).toList ++
  (sl.name.map fun v => Prim.field j (.name v)).toList ++ [.live j]

/-- Slots `L` of `src`, copied to slots `j`, `j + 1`, … -/
def copyFrom (src : Nat → Slot) : Nat → List Nat → List Prim
  | _, [] => []
  | j, i :: rest => copySlot j (src i) ++ copyFrom src (j + 1) rest

/-- The live slots, in order (`fs_islive` after the repair). -/
def liveSlots (f : Flash) : List Nat :=
  (List.range' 1 (nSlots - 1)).filter fun i => decide (live f i)

/-- The live slots of `f`, copied to the front of an erased table. -/
def compacted (f : Flash) : Flash := run ⟨fun _ => {}, f.secs⟩ (copyFrom f.slots 1 (liveSlots f))

theorem run_copySlot (g : Flash) (j : Nat) (sl : Slot) (hj : g.slots j = {}) :
    (run g (copySlot j sl)).secs = g.secs ∧
    (∀ i, i ≠ j → (run g (copySlot j sl)).slots i = g.slots i) ∧
    (run g (copySlot j sl)).slots j = { sl with state := .live } := by
  obtain ⟨st, id, par, ty, fi, nm⟩ := sl
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · cases id <;> cases par <;> cases ty <;> cases fi <;> cases nm <;>
      simp [copySlot, run, apply, Prim.sec, Prim.slot]
  · cases id <;> cases par <;> cases ty <;> cases fi <;> cases nm <;>
      simp [copySlot, run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, upd, hi]
  · cases id <;> cases par <;> cases ty <;> cases fi <;> cases nm <;>
      simp [copySlot, run, apply, Prim.sec, Prim.slot, Prim.onSlot, Slot.set, upd, hj]

theorem getD_of_lt {α : Type} : ∀ (l : List α) (n : Nat) (d : α) (h : n < l.length),
    l.getD n d = l[n]
  | _ :: _, 0, _, _ => rfl
  | _ :: l, n + 1, d, h => by
    rw [List.getD_cons_succ]; exact getD_of_lt l n d (by simp at h; omega)

theorem run_copyFrom (src : Nat → Slot) : ∀ (L : List Nat) (j : Nat) (g : Flash),
    (∀ j', j ≤ j' → g.slots j' = {}) →
    (run g (copyFrom src j L)).secs = g.secs ∧
    ∀ j', (run g (copyFrom src j L)).slots j' =
      if j ≤ j' ∧ j' < j + L.length then { src (L.getD (j' - j) 0) with state := .live }
      else g.slots j'
  | [], j, g, _ => by
    refine ⟨rfl, fun j' => ?_⟩
    have : ¬ (j ≤ j' ∧ j' < j + 0) := by omega
    simp only [copyFrom, run_nil, List.length_nil, this, ite_false]
  | i :: rest, j, g, hg => by
    simp only [copyFrom, run_append]
    obtain ⟨c1, c2, c3⟩ := run_copySlot g j (src i) (hg j (Nat.le_refl j))
    generalize run g (copySlot j (src i)) = g1 at c1 c2 c3
    obtain ⟨r1, r2⟩ := run_copyFrom src rest (j + 1) g1
      (fun j' hj' => by rw [c2 j' (by omega)]; exact hg j' (by omega))
    refine ⟨by rw [r1, c1], fun j' => ?_⟩
    rw [r2 j']
    by_cases h1 : j + 1 ≤ j' ∧ j' < j + 1 + rest.length
    · have h2 : j ≤ j' ∧ j' < j + (i :: rest).length := by simp; omega
      have h3 : j' - j = (j' - (j + 1)) + 1 := by omega
      simp only [h1, h2, and_self, ite_true, h3, List.getD_cons_succ]
    · simp only [h1, ite_false]
      by_cases e : j' = j
      · subst e
        have h2 : j' ≤ j' ∧ j' < j' + (i :: rest).length := by simp
        simp only [c3, h2, and_self, ite_true, Nat.sub_self, List.getD_cons_zero]
      · have h2 : ¬ (j ≤ j' ∧ j' < j + (i :: rest).length) := by simp; omega
        simp only [c2 j' e, h2, ite_false]

theorem liveSlots_pairwise (f : Flash) : (liveSlots f).Pairwise (· < ·) :=
  (List.pairwise_lt_range' 1 (by decide)).filter _

theorem mem_liveSlots {f : Flash} {i : Nat} : i ∈ liveSlots f ↔ 1 ≤ i ∧ i < nSlots ∧ live f i := by
  simp only [liveSlots, List.mem_filter, List.mem_range'_1, decide_eq_true_eq, nSlots]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

theorem liveSlots_length (f : Flash) : (liveSlots f).length < nSlots :=
  Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simp [nSlots])

/-- Different positions of the live slots hold different slots. -/
theorem liveSlots_inj (f : Flash) {p q : Nat} (hp : p < (liveSlots f).length)
    (hq : q < (liveSlots f).length) (h : (liveSlots f)[p] = (liveSlots f)[q]) : p = q := by
  have hpw := List.pairwise_iff_getElem.mp (liveSlots_pairwise f)
  rcases Nat.lt_trichotomy p q with e | e | e
  · have := hpw p q hp hq e; omega
  · exact e
  · have := hpw q p hq hp e; omega

theorem compacted_secs (f : Flash) : (compacted f).secs = f.secs :=
  (run_copyFrom f.slots (liveSlots f) 1 ⟨fun _ => {}, f.secs⟩ (fun _ _ => rfl)).1

/-- The compacted table: slot `q + 1` holds the `q`-th live slot, and the
slots after the last of them are free. -/
theorem compacted_slots (f : Flash) (q : Nat) (hq : q < (liveSlots f).length) :
    (compacted f).slots (q + 1) = f.slots (liveSlots f)[q] := by
  unfold compacted
  rw [(run_copyFrom f.slots (liveSlots f) 1 ⟨fun _ => {}, f.secs⟩ (fun _ _ => rfl)).2]
  have h : 1 ≤ q + 1 ∧ q + 1 < 1 + (liveSlots f).length := by omega
  simp only [h, and_self, ite_true, Nat.add_sub_cancel, getD_of_lt _ _ _ hq]
  have hl := (mem_liveSlots.mp (List.getElem_mem hq)).2.2
  have e : ∀ sl : Slot, sl.state = .live → { sl with state := .live } = sl := by
    intro sl h; cases sl; simp_all
  exact e _ hl

theorem compacted_free (f : Flash) (j : Nat) (hj : j = 0 ∨ (liveSlots f).length < j) :
    (compacted f).slots j = {} := by
  unfold compacted
  rw [(run_copyFrom f.slots (liveSlots f) 1 ⟨fun _ => {}, f.secs⟩ (fun _ _ => rfl)).2]
  have h : ¬ (1 ≤ j ∧ j < 1 + (liveSlots f).length) := by omega
  simp only [h, ite_false]

/-- A live slot of the compacted table is a copy of a live slot. -/
theorem compacted_live {f : Flash} {a : Nat} (h : live (compacted f) a) :
    ∃ q, ∃ hq : q < (liveSlots f).length, a = q + 1 ∧
      (compacted f).slots a = f.slots (liveSlots f)[q] := by
  by_cases e : a = 0 ∨ (liveSlots f).length < a
  · simp [live, compacted_free f a e] at h
  · obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
    exact ⟨q, by omega, rfl, compacted_slots f q (by omega)⟩

theorem holds_compacted {f : Flash} {x a : Nat} (h : holds (compacted f) x a) :
    ∃ q, ∃ hq : q < (liveSlots f).length, a = q + 1 ∧ holds f x (liveSlots f)[q] ∧
      (compacted f).slots a = f.slots (liveSlots f)[q] := by
  obtain ⟨q, hq, rfl, hs⟩ := compacted_live h.1
  refine ⟨q, hq, rfl, ?_, hs⟩
  simp only [holds, hs] at h ⊢; exact h

/-- Every live slot of `f` other than slot 0 has its copy. -/
theorem liveSlots_index {f : Flash} {i : Nat} (hi : i < nSlots) (hl : live f i) (h0 : i ≠ 0) :
    ∃ p, ∃ hp : p < (liveSlots f).length, (liveSlots f)[p] = i := by
  have hm : i ∈ liveSlots f := mem_liveSlots.mpr ⟨by omega, hi, hl⟩
  exact List.mem_iff_getElem.mp hm

/-- **The compacted table reads as the old one.** -/
theorem view_compacted (f : Flash) (hs0 : (f.slots 0).state ≠ .live) :
    view (compacted f) = view f := by
  funext x
  unfold view
  cases hw : winner f x with
  | some i =>
    obtain ⟨hi, hh⟩ := mem_of_winner hw
    have h0 : i ≠ 0 := by intro e; subst e; exact hs0 hh.1
    obtain ⟨p, hp, hpi⟩ := liveSlots_index hi hh.1 h0
    have hsl := compacted_slots f p hp
    rw [hpi] at hsl
    have hwc : winner (compacted f) x = some (p + 1) := by
      apply winner_eq_of_last (by have := liveSlots_length f; omega)
        (by simp only [holds, hsl]; exact hh)
      intro a _ ha
      obtain ⟨q, hq, rfl, hhq, -⟩ := holds_compacted ha
      have hle := winner_last hw (mem_liveSlots.mp (List.getElem_mem hq)).2.1 hhq
      have hpw := List.pairwise_iff_getElem.mp (liveSlots_pairwise f)
      rcases Nat.lt_or_ge p q with hc | hc
      · have := hpw p q hp hq hc; omega
      · omega
    rw [hwc]
    simp [fileAt, contents, compacted_secs, hsl]
  | none =>
    cases hw' : winner (compacted f) x with
    | none => rfl
    | some a =>
      obtain ⟨-, ha⟩ := mem_of_winner hw'
      obtain ⟨q, hq, -, hhq, -⟩ := holds_compacted ha
      obtain ⟨v, hv⟩ := winner_isSome (mem_liveSlots.mp (List.getElem_mem hq)).2.1 hhq
      rw [hw] at hv; cases hv

/-- **The compacted table is well formed** when the old one was. -/
theorem compacted_inv (f : Flash) (hinv : Inv f) (hs0 : (f.slots 0).state ≠ .live) :
    Inv (compacted f) := by
  have hsecs := compacted_secs f
  have hch : ∀ a q (hq : q < (liveSlots f).length),
      (compacted f).slots a = f.slots (liveSlots f)[q] →
      chainOf (compacted f) a = chainOf f (liveSlots f)[q] := by
    intro a q hq hs; unfold chainOf; rw [hs, hsecs]
  have src : ∀ q (hq : q < (liveSlots f).length),
      (liveSlots f)[q] < nSlots ∧ live f (liveSlots f)[q] :=
    fun q hq => (mem_liveSlots.mp (List.getElem_mem hq)).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a b _ _ ha hb
    obtain ⟨p, hp, rfl, hhp, -⟩ := holds_compacted ha
    obtain ⟨q, hq, rfl, hhq, -⟩ := holds_compacted hb
    have := hinv.unique x _ _ (src p hp).1 (src q hq).1 hhp hhq
    rw [liveSlots_inj f hp hq this]
  · intro a _ hl
    obtain ⟨q, hq, rfl, hs⟩ := compacted_live hl
    rw [hch _ q hq hs, hs, hsecs]
    exact hinv.chain _ (src q hq).1 (src q hq).2
  · intro a b _ _ hla hlb hab s hs
    obtain ⟨p, hp, rfl, hsp⟩ := compacted_live hla
    obtain ⟨q, hq, rfl, hsq⟩ := compacted_live hlb
    rw [hch _ p hp hsp] at hs
    rw [hch _ q hq hsq]
    have hne : (liveSlots f)[p] ≠ (liveSlots f)[q] := fun e => hab (by rw [liveSlots_inj f hp hq e])
    exact hinv.disjoint _ _ (src p hp).1 (src q hq).1 (src p hp).2 (src q hq).2 hne s hs
  · intro s hs
    rw [hsecs] at hs
    obtain ⟨i, hi, hl, hm⟩ := hinv.orphans s hs
    have h0 : i ≠ 0 := by intro e; subst e; exact hs0 hl
    obtain ⟨p, hp, hpi⟩ := liveSlots_index hi hl h0
    have hsl := compacted_slots f p hp
    refine ⟨p + 1, by have := liveSlots_length f; omega, ?_, ?_⟩
    · simp only [live, hsl]; rw [hpi]; exact hl
    · rw [hch _ p hp hsl, hpi]; exact hm
  · intro a _ hl s hs
    obtain ⟨q, hq, rfl, hsq⟩ := compacted_live hl
    rw [hch _ q hq hsq] at hs
    rw [hsecs]
    exact hinv.finished _ (src q hq).1 (src q hq).2 s hs
  · intro s hs; rw [hsecs] at hs; exact hinv.range s hs

/-! ## Compaction on the disk -/

/-- The new table's header: `GPFS`, then the generation. -/
def headerOps (t : Bool) (g : Byte) : List DPrim :=
  [.magic t, .magic t, .magic t, .magic t, .gen t g]

/-- `fs_compact`: erase the other table, copy the live entries into it in
order, write its header with the next generation, erase the old table. -/
def compactOps (d : Disk) : List DPrim :=
  [.taberase (!d.active)] ++ (copyFrom d.flash.slots 1 (liveSlots d.flash)).map (.op (!d.active)) ++
    headerOps (!d.active) ((d.tab d.active).genByte + 1) ++ [.taberase d.active]

theorem runD_take_append (d : Disk) (l m : List DPrim) (k : Nat) :
    runD d ((l ++ m).take k) =
      if k ≤ l.length then runD d (l.take k) else runD (runD d l) (m.take (k - l.length)) := by
  split
  · rw [List.take_append_of_le_length (by assumption)]
  · rw [List.take_append, List.take_of_length_le (by omega), runD_append]

theorem copyFrom_sec (src : Nat → Slot) : ∀ (L : List Nat) (j : Nat), ∀ p ∈ copyFrom src j L, p.sec = none
  | [], _ => by simp [copyFrom]
  | i :: rest, j => by
    intro p hp
    simp only [copyFrom, List.mem_append] at hp
    rcases hp with hp | hp
    · simp [copySlot] at hp
      rcases hp with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | rfl <;> rfl
    · exact copyFrom_sec src rest (j + 1) p hp

theorem run_secs_none (g : Flash) (ps : List Prim) (h : ∀ p ∈ ps, p.sec = none) :
    (run g ps).secs = g.secs := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    rw [run_cons, ih _ (fun q hq => h q (by simp [hq])), apply_secs_of_slot g p (h p (by simp))]

theorem byte_ne_add_two (G : Byte) : (G = G + 1 + 1) = False := by
  apply eq_false; bv_omega

/-- The header writes and the old table's erase: from the old table
(valid, generation `G`) and the copied one (no header), mounting finds
one of the two after each write, and the copied one at the end. -/
theorem header_steps (D : Disk) (t : Bool) (S : Nat → Slot) (hT : (D.tab t).valid = true)
    (hU : D.tab (!t) = { slots := S }) (m : Nat) :
    let D' := runD D ((headerOps (!t) ((D.tab t).genByte + 1) ++ [DPrim.taberase t]).take m)
    (D'.flash = ⟨(D.tab t).slots, D.secs⟩ ∨ D'.flash = ⟨S, D.secs⟩) ∧
      (6 ≤ m → D'.active = !t ∧ D'.flash = ⟨S, D.secs⟩ ∧ D'.tab t = {}) := by
  intro D'
  generalize hTt : D.tab t = T at hT
  have hD : ∀ b, D.tab b = if b = t then T else { slots := S } := by
    intro b; by_cases e : b = t
    · rw [e, hTt]; simp
    · have : b = !t := by cases b <;> cases t <;> simp_all
      rw [this, hU]; simp
  have hvT : 4 ≤ T.magic := by simpa [Table.valid] using hT
  simp only [D']
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | m + 7 =>
    cases t <;>
      simp [headerOps, runD, Disk.step, tupd, Disk.flash, Disk.active, Table.valid,
        Table.genByte, hD, hvT] <;>
      (repeat' split) <;> simp_all

/-- **A RESET in a compaction.** After any number `k` of `fs_compact`'s
writes, mounting finds the old table or the compacted one. -/
theorem compact_steps (d : Disk) (hv : (d.tab d.active).valid = true) (k : Nat) :
    (runD d ((compactOps d).take k)).flash = d.flash ∨
      (runD d ((compactOps d).take k)).flash = compacted d.flash := by
  unfold compactOps
  generalize hF : d.flash = F
  have hFs : F.slots = (d.tab d.active).slots := by rw [← hF]; rfl
  have hFe : F.secs = d.secs := by rw [← hF]; rfl
  generalize ht : d.active = t at hv hFs
  generalize hC : copyFrom F.slots 1 (liveSlots F) = C
  have hCs : ∀ p ∈ C, p.sec = none := hC ▸ copyFrom_sec F.slots (liveSlots F) 1
  -- the other table erased
  generalize hD1 : d.step (.taberase (!t)) = D1
  have d1u : D1.tab (!t) = {} := by rw [← hD1]; simp [Disk.step]
  have d1t : D1.tab t = d.tab t := by rw [← hD1]; simp [Disk.step]
  have d1s : D1.secs = d.secs := by rw [← hD1]; rfl
  -- while copying, the old table is the only valid one
  have copying : ∀ m, (runD D1 ((C.take m).map (.op (!t)))).flash = F := by
    intro m
    obtain ⟨h1, h2, h3⟩ := runD_op D1 (!t) (C.take m)
    rw [Bool.not_not] at h2
    have ha : (runD D1 ((C.take m).map (.op (!t)))).active = t :=
      active_of (by rw [h2, d1t]; exact hv) (by rw [h1, d1u]; rfl)
    have hs : (runD D1 ((C.take m).map (.op (!t)))).secs = d.secs := by
      rw [h3, run_secs_none _ _ (fun p hp => hCs p (List.mem_of_mem_take hp))]; exact d1s
    simp only [Disk.flash, ha, h2, d1t, hs, ← hFe, ← hFs]
  -- after the copies
  obtain ⟨c1, c2, c3⟩ := runD_op D1 (!t) C
  rw [Bool.not_not] at c2
  have hcomp : run ⟨(D1.tab (!t)).slots, D1.secs⟩ C = compacted F := by
    rw [d1u, d1s, ← hFe, ← hC]; rfl
  rw [hcomp] at c1 c3
  generalize hD2 : runD D1 (C.map (.op (!t))) = D2 at c1 c2 c3
  have d2u : D2.tab (!t) = { slots := (compacted F).slots } := by rw [c1, d1u]
  have d2t : D2.tab t = d.tab t := by rw [c2, d1t]
  have d2s : D2.secs = F.secs := by rw [c3, compacted_secs]
  have hcf : (⟨(compacted F).slots, F.secs⟩ : Flash) = compacted F := by
    rw [← compacted_secs]
  -- the RESET point
  simp only [List.append_assoc, List.cons_append]
  cases k with
  | zero => left; simp only [List.take_zero, runD_nil]; exact hF
  | succ k =>
    rw [List.take_succ_cons, runD_cons, hD1, List.nil_append, runD_take_append D1 (C.map (DPrim.op (!t)))]
    split
    · left; rw [← List.map_take]; exact copying _
    · obtain ⟨h1, -⟩ := header_steps D2 t (compacted F).slots (by rw [d2t]; exact hv) d2u
        (k - (C.map (DPrim.op (!t))).length)
      rw [d2t, d2s, hcf] at h1
      rw [hD2]
      rcases h1 with h1 | h1
      · left; rw [h1, ← hFs, hFe, ← hF]; rfl
      · right; exact h1

/-- **The end of a compaction**: the compacted table is active and the
old one is erased. -/
theorem compact_done (d : Disk) (hv : (d.tab d.active).valid = true) :
    let d' := runD d (compactOps d)
    d'.active = !d.active ∧ d'.flash = compacted d.flash ∧ d'.tab d.active = {} := by
  intro d'
  simp only [d', compactOps]
  generalize hF : d.flash = F
  have hFs : F.slots = (d.tab d.active).slots := by rw [← hF]; rfl
  have hFe : F.secs = d.secs := by rw [← hF]; rfl
  generalize ht : d.active = t at hv hFs
  generalize hC : copyFrom F.slots 1 (liveSlots F) = C
  simp only [List.append_assoc, List.cons_append, List.nil_append, runD_cons]
  rw [runD_append]
  obtain ⟨c1, c2, c3⟩ := runD_op (d.step (.taberase (!t))) (!t) C
  rw [Bool.not_not] at c2
  have hcomp : run ⟨((d.step (.taberase (!t))).tab (!t)).slots, (d.step (.taberase (!t))).secs⟩ C =
      compacted F := by
    rw [← hC]; simp only [Disk.step, tupd_same]; rw [← hFe]; rfl
  rw [hcomp] at c1 c3
  generalize runD (d.step (.taberase (!t))) (C.map (.op (!t))) = D2 at c1 c2 c3
  have d2u : D2.tab (!t) = { slots := (compacted F).slots } := by rw [c1]; simp [Disk.step]
  have d2t : D2.tab t = d.tab t := by rw [c2]; simp [Disk.step]
  obtain ⟨-, h2⟩ := header_steps D2 t (compacted F).slots (by rw [d2t]; exact hv) d2u 6
  have hl : (headerOps (!t) ((D2.tab t).genByte + 1) ++ [DPrim.taberase t]).length = 6 := rfl
  rw [List.take_of_length_le (Nat.le_of_eq hl)] at h2
  obtain ⟨a1, a2, a3⟩ := h2 (Nat.le_refl 6)
  rw [d2t] at a1 a2 a3
  refine ⟨a1, ?_, a3⟩
  rw [a2, c3, compacted_secs]
  have : (⟨(compacted F).slots, F.secs⟩ : Flash) = compacted F := by rw [← compacted_secs]
  exact this

/-- **Compaction is atomic.** After any number of `fs_compact`'s writes,
every file reads as before; and if the file system was well formed, it
still is. -/
theorem compact_atomic (d : Disk) (hv : (d.tab d.active).valid = true)
    (hs0 : (d.flash.slots 0).state ≠ .live) (k : Nat) :
    view (runD d ((compactOps d).take k)).flash = view d.flash ∧
      (Inv d.flash → Inv (runD d ((compactOps d).take k)).flash) := by
  rcases compact_steps d hv k with h | h <;> rw [h]
  · exact ⟨rfl, id⟩
  · exact ⟨view_compacted _ hs0, fun hi => compacted_inv _ hi hs0⟩

/-! ## The repair after a RESET in a compaction -/

/-- `fs_repair` with `REP_TAB`: when both headers are valid, erase the
table mounting does not use. -/
def repairTab (d : Disk) : Disk :=
  if (d.tab false).valid && (d.tab true).valid then d.step (.taberase (!d.active)) else d

/-- Erasing the older table changes nothing mounting finds, and leaves one
valid header. -/
theorem repairTab_flash (d : Disk) (hv : (d.tab d.active).valid = true) :
    (repairTab d).flash = d.flash ∧ ((repairTab d).tab (!d.active)).valid = false ∨
      (repairTab d).flash = d.flash ∧ repairTab d = d := by
  unfold repairTab
  split
  · left
    have h1 : ((d.step (.taberase (!d.active))).tab d.active).valid = true := by
      simp [Disk.step]; exact hv
    have h2 : ((d.step (.taberase (!d.active))).tab (!d.active)).valid = false := by
      simp [Disk.step, Table.valid]
    refine ⟨?_, h2⟩
    have ha := active_of h1 h2
    simp only [Disk.flash, ha]
    simp [Disk.step]
  · right; exact ⟨rfl, rfl⟩

end GpFs
