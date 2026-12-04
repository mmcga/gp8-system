import Gp8.Fs.Mount

/-!
# GPFS crash safety, part 3: a well-formed file system

`Inv f`: the flash as every complete update leaves it, with nothing for a
repair to do (spec/kernel.md §6.3):

* no two live slots hold the same file;
* every live slot's chain (`chainOf`) is finished (`ChainOk`): allocated
  sectors, each linking to the next, the last linking nowhere, no sector
  twice;
* the chains of different live slots share no sector;
* every allocated sector belongs to a live slot's chain (no orphans);
* the last sector of every live chain has its count written (`fs_walk`
  finishes it; a sector before it may lack its count, when a RESET came
  between linking to the next sector and writing this one's count, and
  reads in full);
* allocated sectors are data sectors (18-111).

`view_frame` is the tool the theorems use: writes that leave the slots and
every live chain's sectors alone leave the view alone.
-/

namespace GpFs

/-- Slot `i` is live. -/
def live (f : Flash) (i : Nat) : Prop := (f.slots i).state = .live

/-- The chain of slot `i`, as mounting follows it. -/
def chainOf (f : Flash) (i : Nat) : List Nat := walk f.secs nSec (f.slots i).first

/-- `c` is a finished chain from `first`: its sectors allocated, each
linking to the next, the last to none. -/
def ChainOk (secs : Nat → Sector) : Option Nat → List Nat → Prop
  | none, [] => True
  | some s, t :: rest =>
    s = t ∧ (secs t).alloc = true ∧ (secs t).next = rest.head? ∧ ChainOk secs rest.head? rest
  | _, _ => False

theorem walk_of_chainOk {secs : Nat → Sector} :
    ∀ {first : Option Nat} {c : List Nat} {n : Nat}, ChainOk secs first c → c.length ≤ n →
      walk secs n first = c
  | none, [], n, _, _ => by cases n <;> rfl
  | some s, t :: rest, n + 1, h, hl => by
    obtain ⟨rfl, ha, hn, hr⟩ := h
    simp only [walk, ha, ite_true, hn]
    rw [walk_of_chainOk hr (by simp at hl; omega)]
  | none, _ :: _, _, h, _ => by simp [ChainOk] at h
  | some _, [], _, h, _ => by simp [ChainOk] at h
  | some _, _ :: _, 0, _, hl => by simp at hl

theorem chainOk_frame {secs secs' : Nat → Sector} :
    ∀ {first : Option Nat} {c : List Nat}, ChainOk secs first c →
      (∀ s ∈ c, secs' s = secs s) → ChainOk secs' first c
  | none, [], _, _ => trivial
  | some s, t :: rest, h, hs => by
    obtain ⟨rfl, ha, hn, hr⟩ := h
    have ht := hs s (by simp)
    refine ⟨rfl, by rw [ht]; exact ha, by rw [ht]; exact hn, ?_⟩
    exact chainOk_frame hr (fun u hu => hs u (by simp [hu]))
  | none, _ :: _, h, _ => by simp [ChainOk] at h
  | some _, [], h, _ => by simp [ChainOk] at h

theorem alloc_of_chainOk {secs : Nat → Sector} :
    ∀ {first : Option Nat} {c : List Nat}, ChainOk secs first c → ∀ s ∈ c, (secs s).alloc = true
  | none, [], _ => by simp
  | some s, t :: rest, h => by
    obtain ⟨rfl, ha, _, hr⟩ := h
    intro u hu
    simp at hu
    rcases hu with rfl | hu
    · exact ha
    · exact alloc_of_chainOk hr u hu
  | none, _ :: _, h => by simp [ChainOk] at h
  | some _, [], h => by simp [ChainOk] at h

/-- The data sectors: `secFirst` to `secEnd - 1`. -/
def secFirst : Nat := 18
def secEnd : Nat := 112

/-- A well-formed file system, with nothing to repair. -/
structure Inv (f : Flash) : Prop where
  unique : ∀ x i j, i < nSlots → j < nSlots → holds f x i → holds f x j → i = j
  chain : ∀ i, i < nSlots → live f i →
    ChainOk f.secs (f.slots i).first (chainOf f i) ∧ (chainOf f i).Nodup
  disjoint : ∀ i j, i < nSlots → j < nSlots → live f i → live f j → i ≠ j →
    ∀ s ∈ chainOf f i, s ∉ chainOf f j
  orphans : ∀ s, (f.secs s).alloc = true → ∃ i, i < nSlots ∧ live f i ∧ s ∈ chainOf f i
  finished : ∀ i, i < nSlots → live f i → ∀ s, (chainOf f i).getLast? = some s →
    (f.secs s).count ≠ none
  range : ∀ s, (f.secs s).alloc = true → secFirst ≤ s ∧ s < secEnd

/-- A walk reads only the allocation marks and links. -/
theorem walk_congr {secs secs' : Nat → Sector}
    (h : ∀ s, (secs' s).alloc = (secs s).alloc ∧ (secs' s).next = (secs s).next) :
    ∀ n first, walk secs' n first = walk secs n first
  | 0, _ => rfl
  | _ + 1, none => rfl
  | n + 1, some s => by
    simp only [walk, (h s).1, (h s).2, walk_congr h n]

theorem chainOk_congr {secs secs' : Nat → Sector}
    (h : ∀ s, (secs' s).alloc = (secs s).alloc ∧ (secs' s).next = (secs s).next) :
    ∀ {first : Option Nat} {c : List Nat}, ChainOk secs first c → ChainOk secs' first c
  | none, [], _ => trivial
  | some s, t :: rest, hc => by
    obtain ⟨rfl, ha, hn, hr⟩ := hc
    exact ⟨rfl, by rw [(h s).1]; exact ha, by rw [(h s).2]; exact hn, chainOk_congr h hr⟩
  | none, _ :: _, hc => by simp [ChainOk] at hc
  | some _, [], hc => by simp [ChainOk] at hc

theorem walk_length (secs : Nat → Sector) : ∀ n first, (walk secs n first).length ≤ n
  | 0, _ => by simp [walk]
  | n + 1, none => by simp [walk]
  | n + 1, some s => by
    unfold walk
    split
    · simp only [List.length_cons]; have := walk_length secs n (secs s).next; omega
    · simp

/-- The chain of slot `i` read in other sectors: unchanged if they agree on it. -/
theorem chainOf_frame {f g : Flash} {i : Nat} (hc : ChainOk f.secs (f.slots i).first (chainOf f i))
    (hsl : g.slots i = f.slots i) (hs : ∀ s ∈ chainOf f i, g.secs s = f.secs s) :
    chainOf g i = chainOf f i := by
  unfold chainOf
  rw [hsl]
  exact walk_of_chainOk (chainOk_frame hc hs) (walk_length _ _ _)

theorem flatMap_congr' {α β : Type} {l : List α} {g h : α → List β} (e : ∀ a ∈ l, g a = h a) :
    l.flatMap g = l.flatMap h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [e a (by simp), ih (fun b hb => e b (by simp [hb]))]

/-- Writes that leave the slots and every live chain's sectors alone leave
the view alone. -/
theorem view_frame {f g : Flash} (hinv : Inv f) (hsl : g.slots = f.slots)
    (hs : ∀ i, i < nSlots → live f i → ∀ s ∈ chainOf f i, g.secs s = f.secs s) :
    view g = view f := by
  funext x
  have hw : winner g x = winner f x := winner_congr f g x (fun i => by simp [holds, hsl])
  unfold view
  rw [hw]
  cases h : winner f x with
  | none => rfl
  | some i =>
    obtain ⟨hi, hh⟩ := mem_of_winner h
    have hl : live f i := hh.1
    have hc := (hinv.chain i hi hl).1
    have hci := chainOf_frame (g := g) hc (by rw [hsl]) (hs i hi hl)
    have hw' : walk g.secs nSec (f.slots i).first = chainOf f i := by
      have := hci; unfold chainOf at this; rw [hsl] at this; exact this
    have e : (walk g.secs nSec (f.slots i).first).flatMap (fun s => (g.secs s).visible) =
        (walk f.secs nSec (f.slots i).first).flatMap (fun s => (f.secs s).visible) := by
      rw [hw']
      exact flatMap_congr' (fun s hs' => by rw [hs i hi hl s hs'])
    simp only [Option.map_some, fileAt, contents, hsl, e]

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

end GpFs
