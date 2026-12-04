/-!
# Bytes, words and memories

spec/isa.md §1 and §3. Every register and memory cell is a bit vector, so
byte arithmetic wraps modulo 256 and PC arithmetic modulo 65536 by
construction.

A memory of `2^w` bytes is addressed by `w`-bit addresses, so every address
is in range by its type and reads need no bounds checks.
-/

abbrev Byte := BitVec 8
abbrev Word := BitVec 16

/-- 1 if the condition holds, else 0: what comparisons leave in X. -/
def Byte.ofBool (b : Bool) : Byte := if b then 1 else 0

/-- A memory of `2^w` bytes. -/
abbrev Mem (w : Nat) := Vector Byte (2 ^ w)

namespace Mem

def fill (w : Nat) (v : Byte) : Mem w := Vector.replicate (2 ^ w) v

@[inline] def read (m : Mem w) (a : BitVec w) : Byte := m[a.toNat]'a.isLt

@[inline] def write (m : Mem w) (a : BitVec w) (v : Byte) : Mem w :=
  m.set a.toNat v a.isLt

@[simp] theorem read_write_self (m : Mem w) (a : BitVec w) (v : Byte) :
    (m.write a v).read a = v := by
  simp [read, write]

@[simp] theorem read_write_ne (m : Mem w) {a b : BitVec w} (v : Byte) (h : a ≠ b) :
    (m.write a v).read b = m.read b := by
  have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
  simp [read, write, this]

end Mem
