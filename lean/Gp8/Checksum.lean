import Gp8.Basic

/-!
# The data-sector checksum

Every data sector of the flash file system is sealed with a checksum
(spec/kernel.md §6.2, "Checksums"), computed by `fs_csum`
(`kernel/fs.asm`) and by `checksum` in the image builder (`fs/gpfs.c`).
For a sector whose count is `n = c + 256·h` and whose data bytes are
`d₀ … dₙ₋₁`: `a = c`, `b = h`, then for each byte in order `a ← a + dᵢ`,
`b ← b + a`, modulo 256. The sector stores `(a, b)`.

What is proved here, all for every sector contents:
- `csum_closed`: `a = c + Σ dᵢ` and `b = h + n·c + Σ (n − i)·dᵢ` (mod 256);
- `csum_one`: changing any one data byte is always detected (by `a`);
- `csum_two_iff`: exactly which changes of two data bytes go undetected;
- `csum_swap_iff`: swapping two bytes leaves `a` alone and is detected
  exactly when `(j − i)·(dᵢ − dⱼ) ≢ 0 (mod 256)`; so swapping two
  different bytes an odd distance apart, adjacent ones in particular, is
  always detected; `undetected_*` give small changes it misses;
- `csum_count_low`, `csum_count_high`: a corrupted count byte is detected
  when the same data bytes are summed;
- `csum_grow_a_iff`, `csum_grow_erased_iff`: when a corrupted count makes
  the kernel sum a different number of bytes, what decides detection.
  Here there is *no* general guarantee: `a` never notices a count that
  grows over erased flash, and some such corruptions go undetected
  (`undetected_empty_grow`, `undetected_grow_one`).

Every proof is checked by the Lean kernel and uses only the standard
axioms. "Detected" means the sums the kernel computes differ from the
`(a, b)` stored in the sector, which is assumed intact. The machine code of
`fs_csum` is not proved here to compute `csum`; the function is the
specification that it and `fs/gpfs.c` follow.
-/

namespace Checksum

/-- One data byte `d` into the sums: `a ← a + d`, then `b ← b + a`. -/
def step (s : Byte × Byte) (d : Byte) : Byte × Byte :=
  (s.1 + d, s.2 + (s.1 + d))

/-- The checksum `(a, b)` of a sector whose count has low byte `c` and high
byte `h`, over the data bytes the kernel sums. -/
def csum (c h : Byte) (data : List Byte) : Byte × Byte :=
  data.foldl step (c, h)

/-- The weighted sum `Σ (n − i)·dᵢ` of a list of `n` bytes, mod 256: the
first byte counts `n` times, the last once. `wsum_eq` gives it as that sum. -/
def wsum : List Byte → Byte
  | [] => 0
  | d :: ds => ((ds.length + 1 : Nat) : Byte) * d + wsum ds

theorem natCast_add (x y : Nat) : ((x + y : Nat) : Byte) = (x : Byte) + (y : Byte) :=
  BitVec.ofNat_add x y

theorem natCast_mul (x y : Nat) : ((x * y : Nat) : Byte) = (x : Byte) * (y : Byte) :=
  BitVec.ofNat_mul x y

/-- `wsum` is `Σ (n − i)·dᵢ`. -/
theorem wsum_eq (l : List Byte) :
    wsum l = (l.mapIdx fun i d => ((l.length - i : Nat) : Byte) * d).sum := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [wsum, ih, List.mapIdx_cons, List.length_cons, List.sum_cons, Nat.sub_zero,
      Nat.add_sub_add_right]

/-! ## Closed forms -/

theorem foldl_step (a b : Byte) (l : List Byte) :
    l.foldl step (a, b) = (a + l.sum, b + (l.length : Byte) * a + wsum l) := by
  induction l generalizing a b with
  | nil => simp [wsum]
  | cons d ds ih =>
    simp only [List.foldl_cons, step, ih, List.sum_cons, List.length_cons, wsum,
      Prod.mk.injEq]
    constructor <;> grind

/-- The closed forms, over `n` data bytes `d₀ … dₙ₋₁`:
`a = c + Σ dᵢ` and `b = h + n·c + Σ (n − i)·dᵢ`, modulo 256. -/
theorem csum_closed (c h : Byte) (l : List Byte) :
    csum c h l =
      (c + l.sum,
       h + (l.length : Byte) * c +
         (l.mapIdx fun i d => ((l.length - i : Nat) : Byte) * d).sum) := by
  rw [csum, foldl_step, wsum_eq]

theorem csum_eq (c h : Byte) (l : List Byte) :
    csum c h l = (c + l.sum, h + (l.length : Byte) * c + wsum l) :=
  foldl_step c h l

/-! ## Changing data bytes -/

theorem sum_set (l : List Byte) (i : Nat) (hi : i < l.length) (v : Byte) :
    (l.set i v).sum = l.sum + (v - l[i]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp; grind
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      rw [ih i (by simpa using hi)]; grind

theorem wsum_set (l : List Byte) (i : Nat) (hi : i < l.length) (v : Byte) :
    wsum (l.set i v) = wsum l + ((l.length - i : Nat) : Byte) * (v - l[i]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [wsum]; grind
    | succ i =>
      simp only [List.set_cons_succ, wsum, List.length_set, List.getElem_cons_succ,
        List.length_cons, Nat.add_sub_add_right]
      rw [ih i (by simpa using hi)]; grind

/-- **One byte.** Changing any one data byte of a sector, with its count
and length unchanged, changes `a`: the checksum always detects it. -/
theorem csum_one (c h : Byte) (l : List Byte) (i : Nat) (hi : i < l.length) (v : Byte)
    (hv : v ≠ l[i]) : (csum c h (l.set i v)).1 ≠ (csum c h l).1 := by
  rw [csum_eq, csum_eq, sum_set l i hi]
  intro e
  apply hv
  simp only at e
  grind

/-- **Two bytes.** Changing the data bytes at positions `i < j` of a sector
of `n` bytes, by `δᵢ` and `δⱼ` (mod 256), with its count unchanged, goes
undetected exactly when `δᵢ + δⱼ ≡ 0` (so `a` is unchanged) and
`(n − i)·δᵢ + (n − j)·δⱼ ≡ 0 (mod 256)` (so `b` is unchanged). -/
theorem csum_two_iff (c h : Byte) (l : List Byte) (i j : Nat) (hij : i < j)
    (hj : j < l.length) (u v : Byte) :
    csum c h ((l.set i u).set j v) = csum c h l ↔
      (u - l[i]) + (v - l[j]) = 0 ∧
      ((l.length - i : Nat) : Byte) * (u - l[i]) +
        ((l.length - j : Nat) : Byte) * (v - l[j]) = 0 := by
  have hi : i < l.length := by omega
  have hj' : j < (l.set i u).length := by simpa using hj
  have gj : (l.set i u)[j] = l[j] := by
    rw [List.getElem_set_ne (by omega)]
  rw [csum_eq, csum_eq, sum_set _ j hj', sum_set l i hi, wsum_set _ j hj', wsum_set l i hi]
  simp only [List.length_set, gj, Prod.mk.injEq]
  constructor
  · rintro ⟨e1, e2⟩; constructor <;> grind
  · rintro ⟨e1, e2⟩; constructor <;> grind

/-- **Swaps.** Swapping the data bytes at positions `i < j` never changes
`a`. -/
theorem csum_swap_a (c h : Byte) (l : List Byte) (i j : Nat) (hij : i < j)
    (hj : j < l.length) :
    (csum c h ((l.set i l[j]).set j l[i])).1 = (csum c h l).1 := by
  have hi : i < l.length := by omega
  have hj' : j < (l.set i l[j]).length := by simpa using hj
  have gj : (l.set i l[j])[j] = l[j] := by
    rw [List.getElem_set_ne (by omega)]
  rw [csum_eq, csum_eq, sum_set _ j hj', sum_set l i hi]
  simp only [gj]
  grind

/-- **Swaps.** Swapping the data bytes `dᵢ` and `dⱼ` at positions `i < j`
goes undetected exactly when `(j − i)·(dᵢ − dⱼ) ≡ 0 (mod 256)`. -/
theorem csum_swap_iff (c h : Byte) (l : List Byte) (i j : Nat) (hij : i < j)
    (hj : j < l.length) :
    csum c h ((l.set i l[j]).set j l[i]) = csum c h l ↔
      ((j - i : Nat) : Byte) * (l[i] - l[j]) = 0 := by
  rw [csum_two_iff c h l i j hij hj]
  have e : ((l.length - i : Nat) : Byte) = ((l.length - j : Nat) : Byte) + ((j - i : Nat) : Byte) := by
    rw [show l.length - i = (l.length - j) + (j - i) by omega, natCast_add]
  rw [e]
  constructor
  · rintro ⟨_, e2⟩; grind
  · intro e3; constructor <;> grind

/-- An inverse of an odd byte mod 256, by two Newton steps from `x`. -/
def oddInv (x : Byte) : Byte :=
  let y := x * (2 - x * x)
  y * (2 - x * y)

theorem oddInv_mul : ∀ x : Byte, x.toNat % 2 = 1 → oddInv x * x = 1 := by decide +kernel

/-- An odd byte is a unit mod 256: it multiplies only 0 to 0. -/
theorem odd_mul_eq_zero (x y : Byte) (hx : x.toNat % 2 = 1) (h : x * y = 0) : y = 0 := by
  calc y = (oddInv x * x) * y := by rw [oddInv_mul x hx]; grind
    _ = oddInv x * (x * y) := BitVec.mul_assoc ..
    _ = 0 := by rw [h]; grind

theorem natCast_toNat (k : Nat) : ((k : Nat) : Byte).toNat = k % 256 := by
  show (BitVec.ofNat 8 k).toNat = k % 256
  simp

/-- Swapping two different bytes an odd distance apart is always
detected. -/
theorem csum_swap_odd_dist (c h : Byte) (l : List Byte) (i j : Nat) (hij : i < j)
    (hj : j < l.length) (hodd : (j - i) % 2 = 1) (hne : l[i] ≠ l[j]) :
    csum c h ((l.set i l[j]).set j l[i]) ≠ csum c h l := by
  rw [Ne, csum_swap_iff c h l i j hij hj]
  intro e
  have hx : ((j - i : Nat) : Byte).toNat % 2 = 1 := by rw [natCast_toNat]; omega
  exact hne (by have := odd_mul_eq_zero _ _ hx e; grind)

/-- Swapping two adjacent data bytes that differ is always detected. -/
theorem csum_swap_adjacent (c h : Byte) (l : List Byte) (i : Nat) (hi : i + 1 < l.length)
    (hne : l[i] ≠ l[i + 1]) :
    csum c h ((l.set i l[i + 1]).set (i + 1) l[i]) ≠ csum c h l :=
  csum_swap_odd_dist c h l i (i + 1) (by omega) hi (by omega) hne

/-- Swapping two bytes whose difference is odd is detected unless they are
a multiple of 256 positions apart (possible in a sector of 3580 bytes). -/
theorem csum_swap_odd_diff (c h : Byte) (l : List Byte) (i j : Nat) (hij : i < j)
    (hj : j < l.length) (hodd : (l[i] - l[j]).toNat % 2 = 1) (hd : (j - i) % 256 ≠ 0) :
    csum c h ((l.set i l[j]).set j l[i]) ≠ csum c h l := by
  rw [Ne, csum_swap_iff c h l i j hij hj, BitVec.mul_comm]
  intro e
  have := congrArg BitVec.toNat (odd_mul_eq_zero _ _ hodd e)
  rw [natCast_toNat] at this
  exact hd (by simpa using this)

/-! ### Undetected changes

Each is a sector whose count matches its data, changed without changing
its checksum. -/

/-- Swapping two bytes two apart that differ by 128. -/
theorem undetected_swap_128 : csum 3 0 [0, 0, 128] = csum 3 0 [128, 0, 0] := by decide

/-- Adding 128 to two bytes two apart. -/
theorem undetected_two_128 : csum 3 0 [0, 0, 0] = csum 3 0 [128, 0, 128] := by decide

/-- Adding 1 to one byte and subtracting 1 from one 256 places later. -/
theorem undetected_two_256_apart : csum 1 1 (5 :: List.replicate 255 7 ++ [9]) =
    csum 1 1 (6 :: List.replicate 255 7 ++ [8]) := by decide +kernel

/-- Swapping bytes that differ by 1 (odd), 256 places apart. -/
theorem undetected_swap_256_apart :
    csum 1 1 (1 :: List.replicate 256 0) = csum 1 1 (List.replicate 256 0 ++ [1]) := by
  decide +kernel

/-! ## The count

The count's two bytes are covered by the checksum, since the sums start
from them. -/

/-- A corrupted count low byte, with the same data bytes summed, changes
`a`: it is always detected. -/
theorem csum_count_low (c c' h : Byte) (l : List Byte) (hc : c' ≠ c) :
    (csum c' h l).1 ≠ (csum c h l).1 := by
  rw [csum_eq, csum_eq]
  intro e; apply hc; simp only at e; grind

/-- A corrupted count high byte, with the same data bytes summed, leaves `a`
alone and changes `b`: it is always detected. -/
theorem csum_count_high (c h h' : Byte) (l : List Byte) (hh : h' ≠ h) :
    (csum c h' l).1 = (csum c h l).1 ∧ (csum c h' l).2 ≠ (csum c h l).2 := by
  rw [csum_eq, csum_eq]
  refine ⟨rfl, ?_⟩
  intro e; apply hh; simp only at e; grind

/-! ### A count that changes how many bytes are summed

The kernel sums as many bytes as the count says. When a corrupted count
`n'` is `k` more than the true count `n`, it sums the `n` data bytes `l`
and then the `k` bytes `m` that follow them in the sector; when it is `k`
less, the roles swap: the true data is `l ++ m` and only `l` is summed.
Whether that is detected depends on those `k` bytes, and *there is no
general guarantee*:
- `csum_grow_a_iff`: `a` is unchanged exactly when `k + Σ m ≡ 0`
  (mod 256), whatever the data;
- `csum_grow_erased_a`: bytes after the data that were never written are
  erased flash, `0xFF`, and over those `a` is always unchanged, so only
  `b` can notice;
- `csum_grow_erased_iff`: exactly when `b` does not notice either, so the
  corruption goes undetected; the examples show it happening.

The theorems are about the function `csum`. A count past the sector's 3580
bytes does not make the kernel sum bytes past its end: `fs_count` caps the
bytes it reads and sums at 3580, while the stored count still seeds the
sums. -/

theorem wsum_append (l m : List Byte) :
    wsum (l ++ m) = wsum l + (m.length : Byte) * l.sum + wsum m := by
  induction l with
  | nil => simp [wsum]
  | cons d ds ih =>
    simp only [List.cons_append, wsum, List.length_append, ih, List.sum_cons]
    rw [show ds.length + m.length + 1 = (ds.length + 1) + m.length by omega, natCast_add]
    grind

/-- The low byte of a count `k` more than the true one. -/
theorem count_low_add (c h c' h' : Byte) (k : Nat)
    (hn : c'.toNat + 256 * h'.toNat = c.toNat + 256 * h.toNat + k) :
    c' = c + (k : Byte) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, natCast_toNat]
  have := c'.isLt; have := c.isLt
  simp only [Nat.reducePow] at *
  omega

/-- A count `k = m.length` more than the true count leaves `a` unchanged
exactly when `k + Σ m ≡ 0 (mod 256)`, where `m` are the extra bytes the
kernel sums. (Read with the sides exchanged, the same holds for a count `k`
less than the true one, `m` then being the data bytes left out.) -/
theorem csum_grow_a_iff (c h c' h' : Byte) (l m : List Byte)
    (hn : c'.toNat + 256 * h'.toNat = c.toNat + 256 * h.toNat + m.length) :
    (csum c' h' (l ++ m)).1 = (csum c h l).1 ↔ (m.length : Byte) + m.sum = 0 := by
  rw [count_low_add c h c' h' _ hn, csum_eq, csum_eq]
  simp only [List.sum_append]
  constructor <;> intro e <;> grind

theorem sum_replicate_ff (k : Nat) : (List.replicate k (0xFF : Byte)).sum = -(k : Byte) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.sum_cons, ih, natCast_add]; grind

/-- When a corrupted count makes the kernel also sum `k` erased bytes
(`0xFF`), `a` is unchanged: the low sum never detects it. -/
theorem csum_grow_erased_a (c h c' h' : Byte) (l : List Byte) (k : Nat)
    (hn : c'.toNat + 256 * h'.toNat = c.toNat + 256 * h.toNat + k) :
    (csum c' h' (l ++ List.replicate k 0xFF)).1 = (csum c h l).1 := by
  rw [csum_grow_a_iff c h c' h' l _ (by simpa using hn), List.length_replicate,
    sum_replicate_ff]
  grind

theorem eq_of_sub_eq_zero {x y : Byte} (h : x - y = 0) : x = y := by
  have := congrArg (· + y) h
  simp only [BitVec.sub_add_cancel] at this
  rw [this]; grind

/-- `tri k = k·(k − 1)/2 = 0 + 1 + … + (k − 1)`. -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + k

theorem two_tri (k : Nat) : 2 * tri k + k = k * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tri]; grind

theorem wsum_replicate_ff (k : Nat) :
    wsum (List.replicate k (0xFF : Byte)) = -((tri (k + 1) : Nat) : Byte) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, wsum, List.length_replicate, ih]
    simp only [tri, natCast_add]
    grind

/-- When a corrupted count `n'` is `k` more than the true count `n`, and the
`k` extra bytes the kernel sums are erased (`0xFF`), the corruption goes
undetected exactly when `(h' − h) + k·(n + a) + k·(k − 1)/2 ≡ 0 (mod 256)`,
where `h`, `h'` are the true and corrupted high count bytes and `a` the
sector's true low sum. (`n` is `l.length`, the number of true data bytes.)
For instance, with only the low count byte changed (`h' = h`) and `k = 1`,
it is undetected exactly when `n + a ≡ 0 (mod 256)`: for about one sector
in 256, a count one too high over an erased byte goes unnoticed. -/
theorem csum_grow_erased_iff (c h c' h' : Byte) (l : List Byte) (k : Nat)
    (hn : c'.toNat + 256 * h'.toNat = c.toNat + 256 * h.toNat + k) :
    csum c' h' (l ++ List.replicate k 0xFF) = csum c h l ↔
      (h' - h) + (k : Byte) * ((l.length : Byte) + (csum c h l).1) + (tri k : Byte) = 0 := by
  have ec := count_low_add c h c' h' k hn
  have tk : ((k * k : Nat) : Byte) = 2 * (tri k : Byte) + (k : Byte) := by
    rw [← two_tri k, natCast_add, natCast_mul]; rfl
  clear hn
  simp only [ec, csum_eq, wsum_append, wsum_replicate_ff]
  simp only [List.sum_append, sum_replicate_ff, List.length_append, List.length_replicate,
    Prod.mk.injEq, tri, natCast_add, natCast_mul] at tk ⊢
  generalize (k : Byte) = K at *
  generalize (tri k : Byte) = T at *
  generalize (l.length : Byte) = n at *
  generalize l.sum = S at *
  generalize wsum l = W at *
  have d : h' + (n + K) * (c + K) + (W + K * S + -(T + K)) - (h + n * c + W) =
      h' - h + K * (n + (c + S)) + T + (K * K - (2 * T + K)) := by grind
  rw [tk, BitVec.sub_self, BitVec.add_zero] at d
  constructor
  · rintro ⟨_, e2⟩; rw [e2] at d; grind
  · intro e; refine ⟨by grind, ?_⟩; rw [e] at d; exact eq_of_sub_eq_zero d

/-- An empty sealed sector whose count's low bit flips from 0 to 1: the
kernel sums one erased byte, and the checksum still matches. -/
theorem undetected_empty_grow : csum 0 0 [] = csum 1 0 [0xFF] := by decide

/-- A one-byte sector whose count grows by one over an erased byte, with
`n + a = 1 + 255 ≡ 0` (`a = 1 + 254`). -/
theorem undetected_grow_one : csum 1 0 [254] = csum 2 0 [254, 0xFF] := by decide

end Checksum
