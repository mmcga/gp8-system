import Gp8.Basic

/-!
# The opcode table

spec/isa.md §4. `Op` names the 66 instructions; `Op.code` is the encoding
and `decode` its inverse on valid opcodes. The theorems at the end show the
table is a bijection between `Op` and the bytes `0x00`–`0x41`, and that
every other byte is invalid.
-/

inductive Op where
  | nop | hlt | sel | lda | clr | inc | dec | dbl
  | shr | not | bts | skz | skn | jmp | psh | pop
  | pek | emp | sem | ful | inp | out | add | sub
  | iem | ofu | and | bor | xor | cpy | xch | swn
  | gto | ltu | lpm | equ | rea | wri | pcl | pch
  | rol | ror | ldx | ldy | jz  | jnz | spl | pll
  | ppc | cli | clo | sbk | gbk | sph | ldr | rdx
  | spm | spg | ser | scm | rti | sys | rte | gsr
  | ssr | cal
  deriving DecidableEq, Repr

namespace Op

def code : Op → Nat
  | nop => 0x00 | hlt => 0x01 | sel => 0x02 | lda => 0x03
  | clr => 0x04 | inc => 0x05 | dec => 0x06 | dbl => 0x07
  | shr => 0x08 | not => 0x09 | bts => 0x0A | skz => 0x0B
  | skn => 0x0C | jmp => 0x0D | psh => 0x0E | pop => 0x0F
  | pek => 0x10 | emp => 0x11 | sem => 0x12 | ful => 0x13
  | inp => 0x14 | out => 0x15 | add => 0x16 | sub => 0x17
  | iem => 0x18 | ofu => 0x19 | and => 0x1A | bor => 0x1B
  | xor => 0x1C | cpy => 0x1D | xch => 0x1E | swn => 0x1F
  | gto => 0x20 | ltu => 0x21 | lpm => 0x22 | equ => 0x23
  | rea => 0x24 | wri => 0x25 | pcl => 0x26 | pch => 0x27
  | rol => 0x28 | ror => 0x29 | ldx => 0x2A | ldy => 0x2B
  | jz  => 0x2C | jnz => 0x2D | spl => 0x2E | pll => 0x2F
  | ppc => 0x30 | cli => 0x31 | clo => 0x32 | sbk => 0x33
  | gbk => 0x34 | sph => 0x35 | ldr => 0x36 | rdx => 0x37
  | spm => 0x38 | spg => 0x39 | ser => 0x3A | scm => 0x3B
  | rti => 0x3C | sys => 0x3D | rte => 0x3E | gsr => 0x3F
  | ssr => 0x40 | cal => 0x41

/-- The opcode byte. -/
def byte (op : Op) : Byte := BitVec.ofNat 8 op.code

/-- `LDX`, `LDY`, `LDR` and `SYS` take an operand byte. -/
def length : Op → Nat
  | ldx | ldy | ldr | sys => 2
  | _ => 1

def mnemonic (op : Op) : String :=
  match op with
  | nop => "NOP" | hlt => "HLT" | sel => "SEL" | lda => "LDA"
  | clr => "CLR" | inc => "INC" | dec => "DEC" | dbl => "DBL"
  | shr => "SHR" | not => "NOT" | bts => "BTS" | skz => "SKZ"
  | skn => "SKN" | jmp => "JMP" | psh => "PSH" | pop => "POP"
  | pek => "PEK" | emp => "EMP" | sem => "SEM" | ful => "FUL"
  | inp => "INP" | out => "OUT" | add => "ADD" | sub => "SUB"
  | iem => "IEM" | ofu => "OFU" | and => "AND" | bor => "BOR"
  | xor => "XOR" | cpy => "CPY" | xch => "XCH" | swn => "SWN"
  | gto => "GTO" | ltu => "LTU" | lpm => "LPM" | equ => "EQU"
  | rea => "REA" | wri => "WRI" | pcl => "PCL" | pch => "PCH"
  | rol => "ROL" | ror => "ROR" | ldx => "LDX" | ldy => "LDY"
  | jz  => "JZ"  | jnz => "JNZ" | spl => "SPL" | pll => "PLL"
  | ppc => "PPC" | cli => "CLI" | clo => "CLO" | sbk => "SBK"
  | gbk => "GBK" | sph => "SPH" | ldr => "LDR" | rdx => "RDX"
  | spm => "SPM" | spg => "SPG" | ser => "SER" | scm => "SCM"
  | rti => "RTI" | sys => "SYS" | rte => "RTE" | gsr => "GSR"
  | ssr => "SSR" | cal => "CAL"

end Op

/-- Decode an opcode number; `none` for an invalid opcode. -/
def decodeNat : Nat → Option Op
  | 0x00 => some .nop | 0x01 => some .hlt | 0x02 => some .sel | 0x03 => some .lda
  | 0x04 => some .clr | 0x05 => some .inc | 0x06 => some .dec | 0x07 => some .dbl
  | 0x08 => some .shr | 0x09 => some .not | 0x0A => some .bts | 0x0B => some .skz
  | 0x0C => some .skn | 0x0D => some .jmp | 0x0E => some .psh | 0x0F => some .pop
  | 0x10 => some .pek | 0x11 => some .emp | 0x12 => some .sem | 0x13 => some .ful
  | 0x14 => some .inp | 0x15 => some .out | 0x16 => some .add | 0x17 => some .sub
  | 0x18 => some .iem | 0x19 => some .ofu | 0x1A => some .and | 0x1B => some .bor
  | 0x1C => some .xor | 0x1D => some .cpy | 0x1E => some .xch | 0x1F => some .swn
  | 0x20 => some .gto | 0x21 => some .ltu | 0x22 => some .lpm | 0x23 => some .equ
  | 0x24 => some .rea | 0x25 => some .wri | 0x26 => some .pcl | 0x27 => some .pch
  | 0x28 => some .rol | 0x29 => some .ror | 0x2A => some .ldx | 0x2B => some .ldy
  | 0x2C => some .jz  | 0x2D => some .jnz | 0x2E => some .spl | 0x2F => some .pll
  | 0x30 => some .ppc | 0x31 => some .cli | 0x32 => some .clo | 0x33 => some .sbk
  | 0x34 => some .gbk | 0x35 => some .sph | 0x36 => some .ldr | 0x37 => some .rdx
  | 0x38 => some .spm | 0x39 => some .spg | 0x3A => some .ser | 0x3B => some .scm
  | 0x3C => some .rti | 0x3D => some .sys | 0x3E => some .rte | 0x3F => some .gsr
  | 0x40 => some .ssr | 0x41 => some .cal
  | _ => none

def decode (b : Byte) : Option Op := decodeNat b.toNat

/-! ## The table is a bijection onto `0x00`–`0x41` -/

theorem Op.code_lt (op : Op) : op.code < 0x42 := by
  cases op <;> decide

@[simp] theorem decode_byte (op : Op) : decode op.byte = some op := by
  cases op <;> rfl

/-- What decoding `n` should give, as a checkable Boolean. -/
def decodeNatOk (n : Nat) : Bool :=
  match decodeNat n with
  | some op => op.code == n
  | none => decide (0x42 ≤ n)

/-- Checked for all 256 bytes by evaluation. -/
theorem decodeNatOk_all : ∀ n, n < 256 → decodeNatOk n = true := by
  decide +kernel

theorem decodeNat_some {n : Nat} {op : Op} (hn : n < 256) (h : decodeNat n = some op) :
    op.code = n := by
  have := decodeNatOk_all n hn
  simp only [decodeNatOk, h] at this
  simpa using this

theorem decodeNat_none {n : Nat} (hn : n < 256) (h : decodeNat n = none) : 0x42 ≤ n := by
  have := decodeNatOk_all n hn
  simp only [decodeNatOk, h] at this
  simpa using this

/-- Decoding is injective: a byte decodes to `op` only if it is `op.byte`. -/
theorem byte_of_decode {b : Byte} {op : Op} (h : decode b = some op) : op.byte = b := by
  have := decodeNat_some b.isLt h
  apply BitVec.eq_of_toNat_eq
  simp [Op.byte, this]

/-- The invalid opcodes are exactly `0x42`–`0xFF`. -/
theorem decode_eq_none_iff (b : Byte) : decode b = none ↔ 0x42 ≤ b.toNat := by
  constructor
  · exact decodeNat_none b.isLt
  · intro h
    cases e : decode b with
    | none => rfl
    | some op =>
      have := byte_of_decode e
      have := op.code_lt
      have hb : b.toNat = op.code := by
        rw [← ‹op.byte = b›]; simp [Op.byte]; omega
      omega
