import Gp8.Cpu

/-!
# The reference devices

spec/isa.md §3.3 (the scratch RAM map), §8 (the tick), §9 (devices) and
§10 (reference timing), as a `Bus`. The display keeps its controller timing
and records the bytes it processes; the text grid it draws is not modeled,
since the CPU cannot observe it.
-/

structure Devices where
  sram : Mem 13
  xram : Mem 14
  fb : Mem 10
  flash : Mem 19
  flashBusy : Nat
  /-- Input and output queues, oldest byte first. -/
  inQ : Array Byte
  outQ : Array Byte
  displayBusy : Nat
  graphics : Bool
  /-- Every byte the display has processed. -/
  log : Array Byte
  /-- Microseconds since power-on. -/
  t : Nat
  timerHigh : Byte
  tickPeriod : Byte
  tickNext : Nat
  irqEnable : Bool
  irqPending : Bool
  control : Byte
  divisorLow : Byte
  divisor : Word
  volume : Byte
  pcm : Byte
  voiceStep : Vector (BitVec 24) 4
  voiceConfig : Vector Byte 4
  decayMode : Vector Byte 4
  synthStaged : Word

namespace Devices

def queueSize : Nat := 256

/-- Power-on state with the flash loaded (§11), the display controller
idle. -/
def init (flash : Mem 19) : Devices where
  sram := Mem.fill 13 0
  xram := Mem.fill 14 0
  fb := Mem.fill 10 0
  flash
  flashBusy := 0
  inQ := #[]
  outQ := #[]
  displayBusy := 0
  graphics := false
  log := #[]
  t := 0
  timerHigh := 0
  tickPeriod := 0
  tickNext := 0
  irqEnable := false
  irqPending := false
  control := 0
  divisorLow := 0xF4
  divisor := 500
  volume := 48
  pcm := 128
  voiceStep := Vector.replicate 4 0
  voiceConfig := Vector.replicate 4 0
  decayMode := Vector.replicate 4 1
  synthStaged := 0

/-! ## Registers in bank 127 (§9.4) -/

def voice (reg : BitVec 7) : Fin 4 := ⟨((reg - 0x40) >>> 3).toNat % 4, Nat.mod_lt _ (by decide)⟩

def registerRead (d : Devices) (reg : BitVec 7) : Byte × Devices :=
  if 0x40 ≤ reg && reg < 0x60 then
    let v := voice reg
    let r : Byte := match (reg &&& 7).toNat with
      | 0 => d.voiceStep[v].setWidth 8
      | 1 => (d.voiceStep[v] >>> 8).setWidth 8
      | 2 => (d.voiceStep[v] >>> 16).setWidth 8
      | 3 => d.voiceConfig[v]
      | 4 => d.decayMode[v]
      | _ => 0xFF
    (r, d)
  else
    match reg.toNat with
    | 0x00 => (Byte.ofBool d.graphics, d)
    | 0x01 => (0x80, d)                 -- display ready
    | 0x02 => (0x00, d)
    | 0x10 => (d.control, d)
    | 0x11 => (d.divisor.setWidth 8, d)
    | 0x12 => ((d.divisor >>> 8).setWidth 8, d)
    | 0x13 => (d.volume, d)
    | 0x14 => (d.pcm, d)
    | 0x20 => (0x82, d)                 -- MIDI: no device, nothing received
    | 0x21 => (0xFF, d)
    | 0x28 =>                           -- timer low byte; latch the high byte
      let ms : Word := BitVec.ofNat 16 (d.t / 1000)
      (ms.setWidth 8, { d with timerHigh := (ms >>> 8).setWidth 8 })
    | 0x29 => (d.timerHigh, d)
    | 0x2A => (d.tickPeriod, d)
    | 0x2B => ((Byte.ofBool d.irqPending <<< 1) ||| Byte.ofBool d.irqEnable, d)
    | 0x7E => (0x07, d)
    | 0x7F => (0xA1, d)
    | _ => (0xFF, d)

def registerWrite (d : Devices) (reg : BitVec 7) (value : Byte) : Devices :=
  if 0x40 ≤ reg && reg < 0x60 then
    let v := voice reg
    match (reg &&& 7).toNat with
    | 0 => { d with synthStaged := (d.synthStaged &&& 0xFF00) ||| value.setWidth 16 }
    | 1 => { d with synthStaged := (value.setWidth 16 <<< 8) ||| (d.synthStaged &&& 0xFF) }
    | 2 => { d with voiceStep := d.voiceStep.set v (value ++ d.synthStaged) }
    | 3 => { d with voiceConfig := d.voiceConfig.set v (value &&& 0x7F) }
    | 4 => { d with decayMode := d.decayMode.set v (value &&& 3) }
    | _ => d
  else
    match reg.toNat with
    | 0x00 => { d with graphics := value.getLsbD 0 }
    | 0x02 => { d with fb := Mem.fill 10 0 }
    | 0x10 => { d with control := value &&& 7 }
    | 0x11 => { d with divisorLow := value }
    | 0x12 => { d with divisor := value ++ d.divisorLow }
    | 0x13 => { d with volume := value &&& 0x7F }
    | 0x14 => { d with pcm := value }
    | 0x2A => { d with tickPeriod := value, tickNext := (d.t / 1000 + value.toNat) * 1000 }
    | 0x2B => { d with irqEnable := value.getLsbD 0,
                       irqPending := d.irqPending && !value.getLsbD 1 }
    | _ => d

/-! ## The scratch RAM map (§3.3) -/

def ramRead (d : Devices) (bank a : Byte) : Byte × Devices :=
  let off : BitVec 7 := a.setWidth 7
  if a < 0x80 then (d.sram.read (0#6 ++ off), d)
  else if bank < 64 then (d.sram.read ((bank ^^^ 1).setWidth 6 ++ off), d)
  else if 128 ≤ bank then (d.xram.read ((bank ^^^ 1).setWidth 7 ++ off), d)
  else if bank < 72 then (d.fb.read ((bank - 64).setWidth 3 ++ off), d)
  else if bank = 127 then registerRead d off
  else (0xFF, d)

def ramWrite (d : Devices) (bank a v : Byte) : Devices :=
  let off : BitVec 7 := a.setWidth 7
  if a < 0x80 then { d with sram := d.sram.write (0#6 ++ off) v }
  else if bank < 64 then { d with sram := d.sram.write ((bank ^^^ 1).setWidth 6 ++ off) v }
  else if 128 ≤ bank then { d with xram := d.xram.write ((bank ^^^ 1).setWidth 7 ++ off) v }
  else if bank < 72 then { d with fb := d.fb.write ((bank - 64).setWidth 3 ++ off) v }
  else if bank = 127 then registerWrite d off v
  else d

/-! ## Timing (§10) -/

/-- The display controller takes the oldest queued byte. -/
def take (d : Devices) : Devices :=
  match d.outQ[0]? with
  | none => d
  | some b => { d with outQ := d.outQ.extract 1 d.outQ.size, log := d.log.push b,
                       displayBusy := if b = 0x0C then 1600 else 40 }

def displayCycle (d : Devices) : Devices :=
  let d := if d.displayBusy = 0 then take d else d
  if d.displayBusy = 0 then d
  else
    let d := { d with displayBusy := d.displayBusy - 1 }
    if d.displayBusy = 0 then take d else d

def cycle (d : Devices) : Devices :=
  let d := displayCycle d
  let d := { d with flashBusy := d.flashBusy - 1, t := d.t + 1 }
  if d.tickPeriod ≠ 0 && d.t = d.tickNext then
    { d with irqPending := true, tickNext := d.tickNext + d.tickPeriod.toNat * 1000 }
  else d

/-- Let the display process everything queued (the CPU stopped). -/
partial def drain (d : Devices) : Devices :=
  if d.displayBusy = 0 && d.outQ.isEmpty then d else drain (displayCycle d)

def sectorBase (addr : BitVec 19) : BitVec 19 := addr &&& ~~~0xFFF

/-- `f` with the 4 KiB sector holding `a` erased to `0xFF`. -/
def eraseSector (f : Mem 19) (a : BitVec 19) : Mem 19 :=
  (List.range 4096).foldl (fun f i => f.write (sectorBase a + BitVec.ofNat 19 i) 0xFF) f

/-! ## The bus -/

def bus : Bus Devices where
  ramRead := ramRead
  ramWrite := ramWrite
  input d := d.inQ[0]?.map fun b => (b, { d with inQ := d.inQ.extract 1 d.inQ.size })
  output d b := if d.outQ.size < queueSize then some { d with outQ := d.outQ.push b } else none
  inputEmpty d := d.inQ.isEmpty
  outputFull d := d.outQ.size ≥ queueSize
  clearInput d := { d with inQ := #[] }
  clearOutput d := { d with outQ := #[], displayBusy := 1600 }
  flashRead d a := d.flash.read a
  flashProgram d a v :=
    let nv := d.flash.read a &&& v
    (nv, { d with flash := d.flash.write a nv, flashBusy := 10 })
  flashErase d a := { d with flash := eraseSector d.flash a, flashBusy := 25000 }
  flashBusy d := d.flashBusy > 0
  irqRequested d := d.irqEnable && d.irqPending
  irqAcknowledge d := { d with irqEnable := false, irqPending := false }
  irqReturn d := { d with irqEnable := true }
  cycle := cycle
  reset d := { d with graphics := false, tickPeriod := 0, irqEnable := false,
                      irqPending := false, control := 0,
                      voiceStep := Vector.replicate 4 0, voiceConfig := Vector.replicate 4 0,
                      decayMode := Vector.replicate 4 1, synthStaged := 0 }

end Devices

/-- A new machine with `image` in the flash: zeroed RAM, WRITE on, the CPU
reset, the code RAM loaded from flash page 0. -/
def Machine.load (image : ByteArray) : Machine Devices :=
  let flash : Mem 19 := Vector.ofFn fun i =>
    if h : i.val < image.size then BitVec.ofNat 8 image[i.val].toNat else 0xFF
  let code : Mem 16 := Vector.ofFn fun i => flash[i.val]'(by have := i.isLt; omega)
  { a := 0, b := 0, sel := false, pc := 0, ir := 0, sp := 0, lat := 0, bank := 0,
    page := 0, ssel := false, spage := 0, state := .fetch, fault := .none,
    wait := false, spw := false, write := true, code, stack := Mem.fill 13 0,
    mode := false, osp := 0, ostack := Mem.fill 13 0, imode := false, smode := false,
    epc := 0, faddr := 0, cause := 0, dev := Devices.init flash, instructions := 0 }
