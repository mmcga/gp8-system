import Gp8.Fs.Compact

/-!
# GPFS crash safety, part 11: the model's writes against the kernel's

The writes in `Fs.Ops` are transcribed from `kernel/fs.asm` by hand. This
file ties them to the kernel. For five operations on a system image (a file
replaced, a new file, a new file of two sectors, a file deleted, a file
renamed), `make test` runs the kernel on the simulator with `--flash-log`,
names each flash write the way `Prim.line` names the model's (`fs_trace` in
`tests/run_tests.c`), and checks that the kernel's writes are the lines
recorded here. The theorems below check that the model's writes, for the
slots and sectors the kernel used, are the same lines. So the order of
writes the crash theorems are about is the kernel's, for these runs.

How a flash write is named: a program of `0xFF` changes nothing and is
left out; a table slot's state byte is `live` (`0x55`) or `kill` (`0x00`);
its id, parent, type and first sector are `field`s, and its twelve name
bytes are one `field … name`; a data sector's header byte 0 is `alloc`,
byte 1 `link`, bytes 2-3 one `count`, the checksum and the seal byte one
`seal`; a data byte (or the marker of a `0xFF` data byte) is a `byte`, and
a run of them to one sector is one `bytes` line.
-/

namespace GpFs

/-- A write, as a line. -/
def Prim.line : Prim → String
  | .field i (.id _) => s!"field {i} id"
  | .field i (.parent _) => s!"field {i} parent"
  | .field i (.type _) => s!"field {i} type"
  | .field i (.first s) => s!"field {i} first {s}"
  | .field i (.name _) => s!"field {i} name"
  | .live i => s!"live {i}"
  | .kill i => s!"kill {i}"
  | .alloc s => s!"alloc {s}"
  | .byte s _ => s!"bytes {s} 1"
  | .link s t => s!"link {s} {t}"
  | .count s c => s!"count {s} {c}"
  | .seal s => s!"seal {s}"
  | .erase s => s!"erase {s}"

/-- The writes as lines, a run of `n` data bytes to sector `s` as one line
`bytes s n`. `run` is the run in progress. -/
def linesFrom : Option (Nat × Nat) → List Prim → List String
  | none, [] => []
  | some (s, n), [] => [s!"bytes {s} {n}"]
  | none, .byte s _ :: ps => linesFrom (some (s, 1)) ps
  | some (t, n), .byte s _ :: ps =>
    if s = t then linesFrom (some (t, n + 1)) ps
    else s!"bytes {t} {n}" :: linesFrom (some (s, 1)) ps
  | none, p :: ps => p.line :: linesFrom none ps
  | some (t, n), p :: ps => s!"bytes {t} {n}" :: p.line :: linesFrom none ps

def lines (ps : List Prim) : List String := linesFrom none ps

/-- `write /n` over a file of one sector (31), in slot 12. -/
def replaceLines : List String :=
  ["alloc 32", "bytes 32 3", "count 32 3", "seal 32",
   "field 13 id", "field 13 parent", "field 13 type", "field 13 first 32", "field 13 name",
   "live 13", "kill 12", "erase 31"]

theorem replace_lines :
    lines (replaceOps 12 13 0 0 "" [(32, List.replicate 3 0)] [31]) = replaceLines := by decide

/-- `write /m`, a new file of three bytes. -/
def createLines : List String :=
  ["field 13 id", "field 13 parent", "field 13 type", "field 13 name", "live 13",
   "alloc 32", "field 13 first 32", "bytes 32 3", "count 32 3", "seal 32"]

theorem create_lines :
    lines (createOps 13 0 0 "" [(32, List.replicate 3 0)]) = createLines := by decide

/-- `cp /a /m`, a new file of 3581 bytes: a full sector and one byte. -/
def bigLines : List String :=
  ["field 14 id", "field 14 parent", "field 14 type", "field 14 name", "live 14",
   "alloc 34", "field 14 first 34", "bytes 34 3580",
   "alloc 35", "link 34 35", "count 34 3580", "seal 34",
   "bytes 35 1", "count 35 1", "seal 35"]

theorem big_lines :
    lines (createOps 14 0 0 "" [(34, List.replicate 3580 0), (35, [0])]) = bigLines := by
  decide +kernel

/-- `rm /n`. -/
def deleteLines : List String := ["kill 12", "erase 31"]

theorem delete_lines : lines (deleteOps 12 [31]) = deleteLines := by decide

/-- `mv /n /m`. -/
def renameLines : List String :=
  ["field 13 id", "field 13 parent", "field 13 type", "field 13 first 31", "field 13 name",
   "live 13", "kill 12"]

theorem rename_lines : lines (renameOps 12 13 0 0 .file "" (some 31)) = renameLines := by decide

end GpFs
