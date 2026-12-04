import Gp8.Fs.Flash

/-!
# GPFS crash safety, part 2: what mounting sees

`fs_mount` and the reads after it (`kernel/fs.asm`), as a function from
the flash to the files programs see:

* `winner f x`: the slot of file `x`, the last live slot with id `x`. An
  update writes the new entry before it kills the old one, so after a RESET
  between the two the later one is the file (`fs_dedup`);
* `walk`: a file's chain, followed from its first sector while the sectors
  are allocated, for at most `nSec` sectors;
* `Sector.visible`: a sector's data, cut at its count once the count is
  written (`fs_count`);
* `view f x`: file `x` as programs see it, or `none`.
-/

namespace GpFs

/-- Slot `i` is live with id `x`. -/
def holds (f : Flash) (x i : Nat) : Prop := (f.slots i).state = .live ∧ (f.slots i).id = some x

instance (f : Flash) (x i : Nat) : Decidable (holds f x i) := by unfold holds; infer_instance

/-- The slot of file `x`: the last live slot with id `x`. -/
def winner (f : Flash) (x : Nat) : Option Nat :=
  ((List.range nSlots).filter (fun i => decide (holds f x i))).getLast?

/-- A chain from `first`: allocated sectors, at most `n` of them. -/
def walk (secs : Nat → Sector) : Nat → Option Nat → List Nat
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some s => if (secs s).alloc then s :: walk secs n (secs s).next else []

/-- A sector's data as a reader sees it. -/
def Sector.visible (sc : Sector) : List Byte :=
  match sc.count with
  | some c => sc.data.take c
  | none => sc.data

/-- The data of the chain from `first`. -/
def contents (f : Flash) (first : Option Nat) : List Byte :=
  (walk f.secs nSec first).flatMap fun s => (f.secs s).visible

/-- A file as programs see it. -/
structure FileV where
  parent : Nat
  name : String
  type : FType
  data : List Byte
  deriving DecidableEq, Repr

/-- The file in slot `i`. -/
def fileAt (f : Flash) (i : Nat) : FileV :=
  let sl := f.slots i
  ⟨sl.parent.getD 0, sl.name.getD "", sl.type.getD .file, contents f sl.first⟩

/-- File `x`, as mounting and reading find it. -/
def view (f : Flash) (x : Nat) : Option FileV := (winner f x).map (fileAt f)

/-! ## When the view stays the same -/

/-- The winners depend only on the slots' states and ids. -/
theorem winner_congr (f g : Flash) (x : Nat)
    (h : ∀ i, (holds g x i ↔ holds f x i)) : winner g x = winner f x := by
  unfold winner
  congr 1
  apply List.filter_congr
  intro i _
  simp [h i]

theorem mem_of_winner {f : Flash} {x i : Nat} (h : winner f x = some i) :
    i < nSlots ∧ holds f x i := by
  unfold winner at h
  have hm := List.mem_of_getLast? h
  simp at hm
  exact hm

/-- The winner is the last slot that holds `x`. -/
theorem winner_last {f : Flash} {x i j : Nat} (h : winner f x = some i) (hj : j < nSlots)
    (hh : holds f x j) : j ≤ i := by
  unfold winner at h
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨ys, hys⟩ := h
  have hmem : j ∈ (List.range nSlots).filter (fun i => decide (holds f x i)) := by simp [hj, hh]
  have hsorted : ((List.range nSlots).filter (fun i => decide (holds f x i))).Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  rw [hys] at hmem hsorted
  rcases List.mem_append.mp hmem with hm | hm
  · have := List.pairwise_append.mp hsorted
    exact Nat.le_of_lt (this.2.2 j hm i (by simp))
  · simp at hm; omega

/-- A slot that holds `x` and is later than every other is the winner. -/
theorem winner_eq_of_last {f : Flash} {x j : Nat} (hj : j < nSlots) (hh : holds f x j)
    (hl : ∀ i, i < nSlots → holds f x i → i ≤ j) : winner f x = some j := by
  unfold winner
  rw [List.getLast?_eq_some_iff]
  have hsplit : (List.range nSlots) = List.range (j + 1) ++ (List.range' (j + 1) (nSlots - (j + 1))) := by
    have h := @List.range'_append 0 (j + 1) (nSlots - (j + 1)) 1
    simp only [Nat.zero_add, Nat.one_mul] at h
    rw [List.range_eq_range', List.range_eq_range', h]
    congr 1; omega
  refine ⟨(List.range j).filter (fun i => decide (holds f x i)), ?_⟩
  rw [hsplit, List.filter_append, List.range_succ, List.filter_append]
  have hnone : (List.range' (j + 1) (nSlots - (j + 1))).filter (fun i => decide (holds f x i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    simp [List.mem_range'] at hi
    intro hx
    have := hl i (by omega) (by simpa using hx)
    omega
  simp [hnone, hh]

end GpFs
