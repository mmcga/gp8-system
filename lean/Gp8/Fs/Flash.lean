import Gp8.Basic

/-!
# GPFS crash safety, part 1: the flash, field by field

`kernel/fs.asm` keeps the file system in flash, where programming can only
clear bits and erasing resets a whole 4KiB sector (spec/kernel.md §6). It
never programs a byte twice between erases, so each field of the table and
of the sector headers is either erased or holds the one value written to
it. This model keeps that discipline and leaves out the bit patterns:

* a table slot (`Slot`) has a state (free, live, dead) and five fields,
  each `none` until it is written;
* a data sector (`Sector`) has its allocation mark, its link, its count,
  the data bytes written so far, and its seal;
* `Prim` is one write the kernel makes, and `run` applies a list of them.
  A RESET after the k-th write leaves `run f (ops.take k)`.

This is one table; `Fs.Compact` adds the second table sector and
compaction, and shows that every other update is a write through the
table mounting uses. A data byte of `0xFF` counts as written once its
marker is, as the kernel measures it.
-/

namespace GpFs

/-- Table slots (slot 0 is the table's header). -/
def nSlots : Nat := 128
/-- Data bytes in a sector. -/
def secData : Nat := 3580
/-- Data sectors: the longest chain mounting follows. -/
def nSec : Nat := 94

inductive FType where
  | file | dir
  deriving DecidableEq, Repr

/-- A slot's state byte: `0xFF` free, `0x55` live, `0x00` dead. -/
inductive SlotState where
  | free | live | dead
  deriving DecidableEq, Repr

/-- A table slot; `none` is an erased field. -/
structure Slot where
  state : SlotState := .free
  id : Option Nat := none
  parent : Option Nat := none
  type : Option FType := none
  first : Option Nat := none
  name : Option String := none
  deriving DecidableEq, Repr

/-- A data sector. -/
structure Sector where
  alloc : Bool := false
  next : Option Nat := none
  count : Option Nat := none
  data : List Byte := []
  sealed : Bool := false
  deriving DecidableEq, Repr

/-- The flash: the active table's slots and the data sectors. -/
structure Flash where
  slots : Nat → Slot
  secs : Nat → Sector

/-- `g` with `g a` replaced by `v`. -/
def upd {α : Type} (g : Nat → α) (a : Nat) (v : α) : Nat → α :=
  fun b => if b = a then v else g b

@[simp] theorem upd_same {α : Type} (g : Nat → α) (a : Nat) (v : α) : upd g a v a = v := by
  simp [upd]

@[simp] theorem upd_other {α : Type} (g : Nat → α) {a b : Nat} (v : α) (h : b ≠ a) :
    upd g a v b = g b := by
  simp [upd, h]

/-- A field of a slot, with the value written to it. -/
inductive Field where
  | id (v : Nat)
  | parent (v : Nat)
  | type (t : FType)
  | first (s : Nat)
  | name (n : String)
  deriving DecidableEq, Repr

def Slot.set (sl : Slot) : Field → Slot
  | .id v => { sl with id := some v }
  | .parent v => { sl with parent := some v }
  | .type t => { sl with type := some t }
  | .first s => { sl with first := some s }
  | .name n => { sl with name := some n }

/-- One flash write the kernel makes. -/
inductive Prim where
  /-- program a field of slot `i` -/
  | field (i : Nat) (f : Field)
  /-- program slot `i`'s state: live (`0x55`) -/
  | live (i : Nat)
  /-- program slot `i`'s state: dead (`0x00`) -/
  | kill (i : Nat)
  /-- header byte 0 of sector `s`: allocated -/
  | alloc (s : Nat)
  /-- the next data byte of sector `s` (and its marker, for `0xFF`) -/
  | byte (s : Nat) (b : Byte)
  /-- header byte 1: the next sector of the chain -/
  | link (s n : Nat)
  /-- header bytes 2-3: the count -/
  | count (s c : Nat)
  /-- the checksum, then the seal -/
  | seal (s : Nat)
  /-- erase sector `s` -/
  | erase (s : Nat)
  deriving DecidableEq, Repr

/-- The sector a write touches, if any. -/
def Prim.sec : Prim → Option Nat
  | .alloc s | .byte s _ | .link s _ | .count s _ | .seal s | .erase s => some s
  | _ => none

/-- The slot a write touches, if any. -/
def Prim.slot : Prim → Option Nat
  | .field i _ | .live i | .kill i => some i
  | _ => none

/-- What a write does to the sector it touches. -/
def Prim.onSec (p : Prim) (sc : Sector) : Sector :=
  match p with
  | .alloc _ => { sc with alloc := true }
  | .byte _ b => { sc with data := sc.data ++ [b] }
  | .link _ n => { sc with next := some n }
  | .count _ c => { sc with count := some c }
  | .seal _ => { sc with sealed := true }
  | .erase _ => {}
  | _ => sc

/-- What a write does to the slot it touches. -/
def Prim.onSlot (p : Prim) (sl : Slot) : Slot :=
  match p with
  | .field _ f => sl.set f
  | .live _ => { sl with state := .live }
  | .kill _ => { sl with state := .dead }
  | _ => sl

/-- One write. -/
def apply (f : Flash) (p : Prim) : Flash :=
  match p.sec, p.slot with
  | some s, _ => { f with secs := upd f.secs s (p.onSec (f.secs s)) }
  | none, some i => { f with slots := upd f.slots i (p.onSlot (f.slots i)) }
  | none, none => f

/-- A list of writes, in order. -/
def run (f : Flash) (ps : List Prim) : Flash := ps.foldl apply f

@[simp] theorem run_nil (f : Flash) : run f [] = f := rfl

@[simp] theorem run_cons (f : Flash) (p : Prim) (ps : List Prim) :
    run f (p :: ps) = run (apply f p) ps := rfl

theorem run_append (f : Flash) (ps qs : List Prim) : run f (ps ++ qs) = run (run f ps) qs := by
  simp [run, List.foldl_append]

/-- A RESET after `k` writes of `l ++ m`. -/
theorem run_take_append (f : Flash) (l m : List Prim) (k : Nat) :
    run f ((l ++ m).take k) =
      if k ≤ l.length then run f (l.take k) else run (run f l) (m.take (k - l.length)) := by
  split
  · rw [List.take_append_of_le_length (by assumption)]
  · rw [List.take_append, List.take_of_length_le (by omega), run_append]

/-! ## Frames: what a write leaves alone -/

theorem apply_slots_of_sec (f : Flash) (p : Prim) (h : p.sec ≠ none) :
    (apply f p).slots = f.slots := by
  unfold apply; cases hs : p.sec <;> simp_all

theorem apply_secs_of_slot (f : Flash) (p : Prim) (h : p.sec = none) :
    (apply f p).secs = f.secs := by
  unfold apply; rw [h]; cases p.slot <;> rfl

theorem apply_secs_other (f : Flash) (p : Prim) (s : Nat) (h : p.sec ≠ some s) :
    (apply f p).secs s = f.secs s := by
  unfold apply
  cases hs : p.sec with
  | none => cases p.slot <;> rfl
  | some t =>
    have : s ≠ t := by intro e; subst e; exact h hs
    simp [this]

theorem apply_slots_other (f : Flash) (p : Prim) (i : Nat) (h : p.slot ≠ some i) :
    (apply f p).slots i = f.slots i := by
  unfold apply
  cases hs : p.sec with
  | some t => rfl
  | none =>
    cases hi : p.slot with
    | none => rfl
    | some j =>
      have : i ≠ j := by intro e; subst e; exact h hi
      simp [this]

/-- Writes that touch only sectors outside `S` (and no slot) leave the slots
and every sector of `S` as they were. -/
theorem run_frame (f : Flash) (ps : List Prim) (S : Nat → Prop)
    (h : ∀ p ∈ ps, ∃ s, p.sec = some s ∧ ¬ S s) :
    (run f ps).slots = f.slots ∧ ∀ s, S s → (run f ps).secs s = f.secs s := by
  induction ps generalizing f with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨s, hs, hS⟩ := h p (by simp)
    obtain ⟨h1, h2⟩ := ih (apply f p) (fun q hq => h q (by simp [hq]))
    refine ⟨?_, ?_⟩
    · rw [run_cons, h1, apply_slots_of_sec f p (by simp [hs])]
    · intro t ht
      rw [run_cons, h2 t ht, apply_secs_other f p t (by rw [hs]; intro e; injection e with e; subst e; exact hS ht)]

end GpFs
