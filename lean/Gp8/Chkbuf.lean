import Gp8.Steps

/-!
# The kernel's buffer check, `u_chkbuf`

Every system call that writes into its caller's RAM first calls
`u_chkbuf` (`kernel/kernel.asm`) with the buffer's start in `K_T0`, its
length in `K_T1` and the caller's bank in `K_SAVBANK`. spec/kernel.md §3.1
says which buffers it must reject.

Two theorems:
- `u_chkbuf`: the routine's machine code, as it is in the kernel image,
  returns `chkbufSpec start len bank` in X, for every start, length, bank
  and SEL, and returns to its caller with SP, SEL and BANK as they were;
- `chkbuf_safe`: when `chkbufSpec` accepts a buffer, every byte of it is a
  RAM cell that a system call may write: never an ABI cell (`0x70`-`0x7F`)
  and never a kernel bank.

`make test` checks that `chkbufCode` and `chkbufAddr` match `u_chkbuf` in
`bin/kernel.bin`, so the theorems are about the kernel that is built.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- Where u_chkbuf starts in the kernel image. -/
def chkbufAddr : Word := 0x0849

/-- u_chkbuf's bytes, `chkbufAddr` to its last `RET`. -/
def chkbufCode : List Byte :=
  [Op.sel.byte, Op.ldr.byte, 0x7E, Op.sel.byte, Op.ldr.byte, 0x7D, Op.add.byte,
   Op.dec.byte, Op.psh.byte, Op.ldr.byte, 0x7D, Op.sel.byte, Op.pop.byte, Op.sel.byte,
   Op.sel.byte, Op.psh.byte, Op.sel.byte, Op.xch.byte, Op.ltu.byte, Op.ldy.byte, 0x05,
   Op.jz.byte, Op.pop.byte, Op.ldx.byte, 0x0F, Op.pll.byte, Op.ppc.byte, Op.ldr.byte, 0x7D,
   Op.ldy.byte, 0x80, Op.ltu.byte, Op.ldy.byte, 0x0C, Op.jz.byte, Op.pop.byte, Op.ldy.byte,
   0x6F, Op.xch.byte, Op.ltu.byte, Op.ldy.byte, 0x02, Op.jz.byte, Op.ldx.byte, 0x0F,
   Op.pll.byte, Op.ppc.byte, Op.ldr.byte, 0x76, Op.ldy.byte, 0x01, Op.equ.byte,
   Op.ldy.byte, 0x0C, Op.jz.byte, Op.pop.byte, Op.ldy.byte, 0xEF, Op.xch.byte, Op.ltu.byte,
   Op.ldy.byte, 0x02, Op.jz.byte, Op.ldx.byte, 0x0F, Op.pll.byte, Op.ppc.byte, Op.pop.byte,
   Op.ldr.byte, 0x76, Op.ldy.byte, 0x38, Op.ltu.byte, Op.psh.byte, Op.ldr.byte, 0x76,
   Op.ldy.byte, 0x80, Op.xor.byte, Op.ldy.byte, 0x7F, Op.ltu.byte, Op.sel.byte,
   Op.pop.byte, Op.sel.byte, Op.bor.byte, Op.ldy.byte, 0x03, Op.jz.byte, Op.clr.byte,
   Op.pll.byte, Op.ppc.byte, Op.ldr.byte, 0x76, Op.ldy.byte, 0x3D, Op.equ.byte,
   Op.ldy.byte, 0x03, Op.jz.byte, Op.clr.byte, Op.pll.byte, Op.ppc.byte, Op.ldx.byte, 0x0F,
   Op.pll.byte, Op.ppc.byte]

/-- What u_chkbuf returns (spec/kernel.md §3.1): 0 if the buffer of `len`
bytes at `start`, in the caller's bank `bank`, may be written, else
`E_RANGE`. -/
def chkbufSpec (start len bank : Byte) : Byte :=
  if start + len - 1 < start then 15                    -- wraps past 0xFF
  else if start < 0x80 then                             -- the common area
    if 0x6F < start + len - 1 then 15 else 0            --   up to 0x6F
  else if bank = 1 then                                 -- bank 1's window is
    if 0xEF < start + len - 1 then 15 else 0            --   the common area
  else if bank < 56 ∨ bank ^^^ 0x80 < 0x7F then 0      -- 0, 2-55, 128-254
  else if bank = 61 then 0                              -- the shell's bank
  else 15

/-- The steps every path needs. -/
macro "chk_run" : tactic => `(tactic|
  simp [run, cycle_noirq, exec_sel, exec_add, exec_dec, exec_ldr, exec_ldx, exec_ldy,
    exec_psh, exec_pop, exec_xch, exec_ltu, exec_equ, exec_xor, exec_bor, exec_clr, exec_jz,
    exec_pll, exec_ppc, ramRead, x, y, setX, setY, jumpBy, BitVec.add_sub_cancel, Byte.ofBool,
    chkbufSpec, *])

-- The longest paths run 52 instructions through `simp`.
set_option maxHeartbeats 1000000 in
theorem u_chkbuf (m : Machine σ) (t0 t1 sb : Byte)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hT0 : ∀ d, bus.ramRead d m.bank 0x7D = (t0, d))
    (hT1 : ∀ d, bus.ramRead d m.bank 0x7E = (t1, d))
    (hSB : ∀ d, bus.ramRead d m.bank 0x76 = (sb, d))
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = chkbufAddr)
    (hcode : CodeAt m.code chkbufAddr chkbufCode)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8189) :
    ∃ n, let m' := run bus n m
      m'.x = chkbufSpec t0 t1 sb ∧ m'.pc = m.stack.read (m.sp - 2) ++ m.stack.read (m.sp - 1) ∧
      m'.sp = m.sp - 2 ∧ m'.sel = m.sel ∧ m'.bank = m.bank ∧ m'.state = .fetch := by
  simp only [CodeAt, chkbufCode, chkbufAddr] at hcode hpc
  simp at hcode hT0 hT1 hSB hpc
  have s0 : m.sp ≠ 0 := by intro h; simp [h] at hsp
  have s1 : m.sp + 1 ≠ 0 := by bv_omega
  have s2 : m.sp ≠ 8191 := by bv_omega
  have s3 : m.sp + 1 ≠ 8191 := by bv_omega
  have s4 : m.sp - 1 ≠ 0 := by bv_omega
  have w1 : m.sp ≠ m.sp - 1 := by bv_omega
  have w2 : m.sp ≠ m.sp - 2 := by bv_omega
  have w3 : m.sp + 1 ≠ m.sp - 1 := by bv_omega
  have w4 : m.sp + 1 ≠ m.sp - 2 := by bv_omega
  have h11 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  simp only [ne_eq] at s0 s1 s2 s3 s4 w1 w2 w3 w4
  simp at s0 s1 s2 s3 s4 w1 w2 w3 w4 h11
  clear hsp hroom
  cases hsel : m.sel <;>
  · by_cases c1 : t0 + t1 - 1#8 < t0
    · exact ⟨22, by chk_run⟩
    by_cases c2 : t0 < 128#8
    · by_cases c3 : 111#8 < t0 + t1 - 1#8
      · exact ⟨32, by chk_run⟩
      · exact ⟨31, by chk_run⟩
    by_cases c4 : sb = 1#8
    · by_cases c5 : 239#8 < t0 + t1 - 1#8
      · exact ⟨37, by chk_run⟩
      · exact ⟨36, by chk_run⟩
    by_cases c6 : sb < 56#8
    · exact ⟨47, by chk_run⟩
    by_cases c7 : sb ^^^ 128#8 < 127#8
    · exact ⟨47, by chk_run⟩
    by_cases c8 : sb = 61#8
    · exact ⟨52, by chk_run⟩
    · exact ⟨52, by chk_run⟩

/-- A scratch RAM cell (isa.md §3.3): the common area, or a byte of a
bank's window. Bank 1's window shows the common area. -/
inductive Cell where
  | common (a : Byte)
  | banked (bank a : Byte)

/-- The cell that address `a` reaches with BANK = `bank`. -/
def cell (bank a : Byte) : Cell :=
  if a < 0x80 then .common a
  else if bank = 1 then .common (a - 0x80)
  else .banked bank a

/-- Cells a system call may write for its caller (spec/kernel.md §3.1):
the common area below the ABI cells, and the windows of banks 0, 2-55,
128-254 and the shell's bank 61. -/
def Writable : Cell → Prop
  | .common a => a < 0x70
  | .banked b _ => b = 0 ∨ (2 ≤ b ∧ b < 56) ∨ (128 ≤ b ∧ b < 255) ∨ b = 61

theorem xor80_lt : ∀ b : Byte, (b ^^^ 0x80 < 0x7F) = (128 ≤ b ∧ b < 255) := by
  decide +kernel

/-- What u_chkbuf accepts is safe: every byte of the buffer lies after its
start without wrapping, and is a cell the call may write. -/
theorem chkbuf_safe (start len bank : Byte) (h : chkbufSpec start len bank = 0)
    (i : Nat) (hi : i < len.toNat) :
    start.toNat + i < 256 ∧ Writable (cell bank (start + BitVec.ofNat 8 i)) := by
  unfold chkbufSpec at h
  have ai : start.toNat + i < 256 → (start + BitVec.ofNat 8 i).toNat = start.toNat + i := by
    intro hlt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  split at h
  · simp at h
  next c1 =>
    have nw : start.toNat + i < 256 := by bv_omega
    have ai := ai nw
    refine ⟨nw, ?_⟩
    split at h
    next c2 =>
      split at h
      · simp at h
      next c3 =>
        have lo : start + BitVec.ofNat 8 i < 0x80 := by bv_omega
        simp only [cell, lo, ite_true, Writable]
        bv_omega
    next c2 =>
      have big : ¬ start + BitVec.ofNat 8 i < 0x80 := by bv_omega
      split at h
      next c4 =>
        split at h
        · simp at h
        next c5 =>
          simp only [cell, big, c4, ite_false, ite_true, Writable]
          bv_omega
      next c4 =>
        simp only [cell, big, c4, ite_false, Writable]
        split at h
        next c6 =>
          rw [xor80_lt] at c6
          rcases c6 with c6 | c6
          · by_cases z : bank = 0
            · exact Or.inl z
            · exact Or.inr (Or.inl ⟨by bv_omega, c6⟩)
          · exact Or.inr (Or.inr (Or.inl c6))
        next c6 =>
          split at h
          next c8 => exact Or.inr (Or.inr (Or.inr c8))
          · simp at h


/-- Together: on a bus that raises no interrupt, `u_chkbuf` returns to its
caller, and when it returns 0 every byte of the buffer is a cell the call
may write. -/
theorem u_chkbuf_safe (m : Machine σ) (t0 t1 sb : Byte)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hT0 : ∀ d, bus.ramRead d m.bank 0x7D = (t0, d))
    (hT1 : ∀ d, bus.ramRead d m.bank 0x7E = (t1, d))
    (hSB : ∀ d, bus.ramRead d m.bank 0x76 = (sb, d))
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = chkbufAddr)
    (hcode : CodeAt m.code chkbufAddr chkbufCode)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8189) :
    ∃ n, let m' := run bus n m
      m'.pc = m.stack.read (m.sp - 2) ++ m.stack.read (m.sp - 1) ∧ m'.sp = m.sp - 2 ∧
      m'.sel = m.sel ∧ m'.bank = m.bank ∧ m'.state = .fetch ∧
      (m'.x = 0 → ∀ i < t1.toNat,
        t0.toNat + i < 256 ∧ Writable (cell sb (t0 + BitVec.ofNat 8 i))) := by
  obtain ⟨n, hx, hpc', hsp', hsel', hbank', hst'⟩ :=
    u_chkbuf bus m t0 t1 sb hirq hT0 hT1 hSB hk hs hpc hcode hsp hroom
  exact ⟨n, hpc', hsp', hsel', hbank', hst', fun h0 i hi =>
    chkbuf_safe t0 t1 sb (hx ▸ h0) i hi⟩

end Machine
