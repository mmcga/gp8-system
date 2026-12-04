import Gp8.Fs.Inv

/-!
# GPFS crash safety, part 4: the writes of an update

The kernel's writes, in its order (`kernel/fs.asm`):

* `writeChain`: a file's new contents, as `fs_wbyte` and `fs_close` write
  them. Sector by sector: mark it allocated, program its bytes; when the
  next sector is needed, allocate that one first, then link to it, then
  write this one's count and seal. The last sector's count and seal come at
  `f_close`. The contents are given already cut into sectors (`pairs`:
  each sector with its bytes).
* `newEntry`: `fs_newent`, the fields of a free slot, then its state last.
* `replaceOps`: `f_close` of a file opened to replace an existing one
  (`fs_commit`): the new contents, the new entry (with the old one's id,
  parent and name), then the old entry killed, then its sectors erased.
* `createOps`: `f_open` of a new file and its writes to `f_close`: the
  entry, with no first sector (`fs_newent`); at the first byte, the first
  sector allocated and recorded in the entry (`fs_wbyte`); then the data as
  `writeChain` writes it.
* `deleteOps`: `f_delete` (`sys_fdelete`): the entry killed, then its
  sectors erased (`fs_freechain`).
* `renameOps`: `f_rename` (`sys_frename`): a new entry with the old one's
  id, type and first sector and the new parent and name, then the old
  entry killed.
-/

namespace GpFs

def secBytes (s : Nat) (d : List Byte) : List Prim := d.map (Prim.byte s)

/-- From the sector being written (`s`, bytes `d`) on. -/
def writeRest (s : Nat) (d : List Byte) : List (Nat × List Byte) → List Prim
  | [] => [.count s d.length, .seal s]
  | (t, e) :: rest =>
    [.alloc t, .link s t, .count s d.length, .seal s] ++ secBytes t e ++ writeRest t e rest

/-- New contents, sector by sector. -/
def writeChain : List (Nat × List Byte) → List Prim
  | [] => []
  | (s, d) :: rest => .alloc s :: secBytes s d ++ writeRest s d rest

/-- `fs_newent`: the new entry's fields, then its state. A file with no
data, or a directory, has first sector `0xFF`, which programs nothing. -/
def newEntry (j x parent : Nat) (ty : FType) (name : String) (first : Option Nat) : List Prim :=
  [.field j (.id x), .field j (.parent parent), .field j (.type ty)] ++
    (match first with
     | some s => [.field j (.first s)]
     | none => []) ++
    [.field j (.name name), .live j]

/-- `f_close` of file `x` (in slot `i`), opened to replace it: its new
contents in `pairs`, its new entry in slot `j`. -/
def replaceOps (i j x parent : Nat) (name : String) (pairs : List (Nat × List Byte))
    (old : List Nat) : List Prim :=
  writeChain pairs ++ newEntry j x parent .file name (pairs.head?.map Prod.fst) ++ [.kill i] ++
    old.map .erase

/-- A new file `x`, its entry in slot `j`, written with `pairs`. -/
def createOps (j x parent : Nat) (name : String) : List (Nat × List Byte) → List Prim
  | [] => newEntry j x parent .file name none
  | (s, d) :: rest => newEntry j x parent .file name none ++ [.alloc s, .field j (.first s)] ++
      (secBytes s d ++ writeRest s d rest)

/-- `f_delete` of the entry in slot `i`, whose chain is `old`. -/
def deleteOps (i : Nat) (old : List Nat) : List Prim := .kill i :: old.map .erase

/-- `f_rename` of file `x` (in slot `i`, of type `ty`, from sector
`first`) to `parent` and `name`, its new entry in slot `j`. -/
def renameOps (i j x parent : Nat) (ty : FType) (name : String) (first : Option Nat) :
    List Prim :=
  newEntry j x parent ty name first ++ [.kill i]

/-! ## What the writes do to sectors -/

/-- A sector after a list of writes: its own writes, in order. -/
theorem run_secs (f : Flash) (ps : List Prim) (s : Nat) :
    (run f ps).secs s =
      (ps.filter (fun p => p.sec = some s)).foldl (fun sc p => p.onSec sc) (f.secs s) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rw [run_cons, ih]
    by_cases h : p.sec = some s
    · simp only [List.filter_cons, h, decide_true, ite_true, List.foldl_cons]
      congr 1
      unfold apply; rw [h]; simp
    · simp only [List.filter_cons, h, decide_false]
      simp only [Bool.false_eq_true, ite_false]
      rw [apply_secs_other f p s h]

/-- The slots after writes that touch only sectors. -/
theorem run_slots_of_secs (f : Flash) (ps : List Prim) (h : ∀ p ∈ ps, p.sec ≠ none) :
    (run f ps).slots = f.slots := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rw [run_cons, ih (apply f p) (fun q hq => h q (by simp [hq])),
      apply_slots_of_sec f p (h p (by simp))]

theorem secBytes_sec (s : Nat) (d : List Byte) : ∀ p ∈ secBytes s d, p.sec = some s := by
  intro p hp; simp [secBytes] at hp; obtain ⟨b, _, rfl⟩ := hp; rfl

theorem run_secBytes (f : Flash) (s : Nat) (d : List Byte) :
    (run f (secBytes s d)).secs = upd f.secs s { f.secs s with data := (f.secs s).data ++ d } ∧
      (run f (secBytes s d)).slots = f.slots := by
  induction d generalizing f with
  | nil =>
    refine ⟨?_, rfl⟩
    funext u; by_cases hu : u = s
    · subst hu; simp [secBytes]
    · simp [secBytes, hu]
  | cons b d ih =>
    have e : secBytes s (b :: d) = .byte s b :: secBytes s d := rfl
    rw [e, run_cons]
    obtain ⟨h1, h2⟩ := ih (apply f (.byte s b))
    refine ⟨?_, ?_⟩
    · rw [h1]; funext u; by_cases hu : u = s
      · subst hu; simp [apply, Prim.sec, Prim.onSec]
      · simp [apply, Prim.sec, Prim.onSec, hu]
    · rw [h2]; rfl

/-! ## A written chain is a finished chain holding the data -/

theorem writeRest_sec (s : Nat) (d : List Byte) :
    ∀ rest : List (Nat × List Byte), ∀ p ∈ writeRest s d rest, p.sec ≠ none
  | [] => by simp [writeRest, Prim.sec]
  | (t, e) :: rest => by
    intro p hp
    simp only [writeRest, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with ((rfl | rfl | rfl | rfl) | hp) | hp
    · simp [Prim.sec]
    · simp [Prim.sec]
    · simp [Prim.sec]
    · simp [Prim.sec]
    · rw [secBytes_sec t e p hp]; simp
    · exact writeRest_sec t e rest p hp

/-- Writing on from sector `s` (allocated, holding `d`) through `rest`
(free sectors, all different) leaves a finished chain from `s`, each sector
showing its bytes, and changes no slot and no other sector. -/
theorem writeRest_chain : ∀ (rest : List (Nat × List Byte)) (g : Flash) (s : Nat) (d : List Byte),
    g.secs s = { alloc := true, data := d } →
    (s :: rest.map Prod.fst).Nodup →
    (∀ p ∈ rest, g.secs p.1 = {}) →
    let h := run g (writeRest s d rest)
    h.slots = g.slots ∧
    (∀ u, u ∉ s :: rest.map Prod.fst → h.secs u = g.secs u) ∧
    ChainOk h.secs (some s) (s :: rest.map Prod.fst) ∧
    (∀ p ∈ (s, d) :: rest, (h.secs p.1).visible = p.2 ∧ (h.secs p.1).count = some p.2.length)
  | [], g, s, d, hs, _, _ => by
    simp only [writeRest, List.map_nil]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro u hu
      have : u ≠ s := by simpa using hu
      simp [run, apply, Prim.sec, Prim.onSec, upd, this]
    · simp [ChainOk, run, apply, Prim.sec, Prim.onSec, upd, hs]
    · simp [run, apply, Prim.sec, Prim.onSec, upd, hs, Sector.visible]
  | (t, e) :: rest, g, s, d, hs, hnd, hfree => by
    have hst : s ≠ t := by
      intro h; subst h; simp at hnd
    have ht : g.secs t = {} := hfree (t, e) (by simp)
    simp only [writeRest]
    rw [run_append, run_append]
    generalize hg1 : run g [.alloc t, .link s t, .count s d.length, .seal s] = g1
    have g1s : g1.secs s =
        { alloc := true, next := some t, count := some d.length, data := d, sealed := true } := by
      subst hg1; simp [run, apply, Prim.sec, Prim.onSec, upd, hst, hs]
    have g1t : g1.secs t = { alloc := true } := by
      subst hg1; simp [run, apply, Prim.sec, Prim.onSec, upd, Ne.symm hst, ht]
    have g1o : ∀ u, u ≠ s → u ≠ t → g1.secs u = g.secs u := by
      intro u h1 h2; subst hg1; simp [run, apply, Prim.sec, Prim.onSec, upd, h1, h2]
    have g1sl : g1.slots = g.slots := by subst hg1; rfl
    obtain ⟨b1, b2⟩ := run_secBytes g1 t e
    generalize hg2 : run g1 (secBytes t e) = g2 at b1 b2
    have g2t : g2.secs t = { alloc := true, data := e } := by rw [b1]; simp [g1t]
    have g2o : ∀ u, u ≠ t → g2.secs u = g1.secs u := by intro u hu; rw [b1]; simp [hu]
    have hnd' : (t :: rest.map Prod.fst).Nodup := by
      simp only [List.map_cons] at hnd; exact (List.nodup_cons.mp hnd).2
    have hs_notin : s ∉ t :: rest.map Prod.fst := by
      simp only [List.map_cons] at hnd; exact (List.nodup_cons.mp hnd).1
    have hfree' : ∀ p ∈ rest, g2.secs p.1 = {} := by
      intro p hp
      have hpt : p.1 ≠ t := by
        intro h; apply (List.nodup_cons.mp hnd').1; rw [← h]; exact List.mem_map_of_mem hp
      have hps : p.1 ≠ s := by
        intro h; apply hs_notin; rw [← h]; simp [List.mem_map_of_mem hp]
      rw [g2o _ hpt, g1o _ hps hpt]; exact hfree p (by simp [hp])
    obtain ⟨i1, i2, i3, i4⟩ := writeRest_chain rest g2 t e g2t hnd' hfree'
    generalize hh : run g2 (writeRest t e rest) = h at i1 i2 i3 i4
    have hs_h : h.secs s = g1.secs s := by rw [i2 s hs_notin, g2o s hst]
    refine ⟨by rw [i1, b2, g1sl], ?_, ?_, ?_⟩
    · intro u hu
      have hu' : u ∉ t :: rest.map Prod.fst := by
        intro m; apply hu; exact List.mem_cons_of_mem _ (by simpa using m)
      have hus : u ≠ s := by intro e'; apply hu; simp [e']
      have hut : u ≠ t := by intro e'; apply hu; simp [e']
      rw [i2 u hu', g2o u hut, g1o u hus hut]
    · simp only [List.map_cons]
      refine ⟨rfl, by rw [hs_h, g1s], by rw [hs_h, g1s]; rfl, ?_⟩
      simpa using i3
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [hs_h, g1s]; simp [Sector.visible]
      · exact i4 p (by simpa using hp)

theorem writeChain_sec : ∀ pairs : List (Nat × List Byte), ∀ p ∈ writeChain pairs, p.sec ≠ none
  | [] => by simp [writeChain]
  | (s, d) :: rest => by
    intro p hp
    simp only [writeChain, List.cons_append, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · simp [Prim.sec]
    · rw [secBytes_sec s d p hp]; simp
    · exact writeRest_sec s d rest p hp

/-- Every write of `writeChain pairs` is to one of its sectors. -/
theorem writeChain_in : ∀ pairs : List (Nat × List Byte), ∀ p ∈ writeChain pairs,
    ∃ s, p.sec = some s ∧ s ∈ pairs.map Prod.fst := by
  intro pairs
  match pairs with
  | [] => simp [writeChain]
  | (s, d) :: rest =>
    have key : ∀ (rest : List (Nat × List Byte)) (s : Nat) (d : List Byte), ∀ p ∈ writeRest s d rest,
        ∃ u, p.sec = some u ∧ u ∈ s :: rest.map Prod.fst := by
      intro rest
      induction rest with
      | nil => intro s d p hp; simp [writeRest] at hp; rcases hp with rfl | rfl <;> exact ⟨s, rfl, by simp⟩
      | cons q rest ih =>
        intro s d p hp
        obtain ⟨t, e⟩ := q
        simp only [writeRest, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with ((rfl | rfl | rfl | rfl) | hp) | hp
        · exact ⟨t, rfl, by simp⟩
        · exact ⟨s, rfl, by simp⟩
        · exact ⟨s, rfl, by simp⟩
        · exact ⟨s, rfl, by simp⟩
        · exact ⟨t, secBytes_sec t e p hp, by simp⟩
        · obtain ⟨u, hu, hm⟩ := ih t e p hp
          exact ⟨u, hu, List.mem_cons_of_mem _ (by simpa using hm)⟩
    intro p hp
    simp only [writeChain, List.cons_append, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · exact ⟨s, rfl, by simp⟩
    · exact ⟨s, secBytes_sec s d p hp, by simp⟩
    · exact key rest s d p hp

theorem flatMap_visible : ∀ (secs : Nat → Sector) (pairs : List (Nat × List Byte)),
    (∀ p ∈ pairs, (secs p.1).visible = p.2) →
    (pairs.map Prod.fst).flatMap (fun s => (secs s).visible) = (pairs.map Prod.snd).flatten
  | _, [], _ => rfl
  | secs, p :: ps, h => by
    simp only [List.map_cons, List.flatMap_cons, List.flatten_cons]
    rw [h p (by simp), flatMap_visible secs ps (fun q hq => h q (by simp [hq]))]

/-- New contents written into free sectors: a finished chain from the first
of them, which reads as the data, and nothing else changed. -/
theorem writeChain_result (f : Flash) (pairs : List (Nat × List Byte))
    (hnd : (pairs.map Prod.fst).Nodup) (hfree : ∀ p ∈ pairs, f.secs p.1 = {})
    (hlen : pairs.length ≤ nSec) :
    let g := run f (writeChain pairs)
    g.slots = f.slots ∧
    (∀ u, u ∉ pairs.map Prod.fst → g.secs u = f.secs u) ∧
    ChainOk g.secs (pairs.head?.map Prod.fst) (pairs.map Prod.fst) ∧
    walk g.secs nSec (pairs.head?.map Prod.fst) = pairs.map Prod.fst ∧
    contents g (pairs.head?.map Prod.fst) = (pairs.map Prod.snd).flatten ∧
    (∀ s ∈ pairs.map Prod.fst, (g.secs s).count ≠ none) := by
  match pairs, hnd, hfree, hlen with
  | [], _, _, _ => simp [writeChain, ChainOk, contents, walk, nSec]
  | (s, d) :: rest, hnd, hfree, hlen =>
    simp only [writeChain]
    rw [List.cons_append, run_cons, run_append]
    obtain ⟨b1, b2⟩ := run_secBytes (apply f (.alloc s)) s d
    generalize hg1 : run (apply f (.alloc s)) (secBytes s d) = g1 at b1 b2
    have hs0 : f.secs s = {} := hfree (s, d) (by simp)
    have g1s : g1.secs s = { alloc := true, data := d } := by
      rw [b1]; simp [apply, Prim.sec, Prim.onSec, hs0]
    have g1o : ∀ u, u ≠ s → g1.secs u = f.secs u := by
      intro u hu; rw [b1]; simp [hu, apply, Prim.sec, Prim.onSec, upd]
    have hfree' : ∀ p ∈ rest, g1.secs p.1 = {} := by
      intro p hp
      have : p.1 ≠ s := by
        intro e; simp only [List.map_cons] at hnd
        apply (List.nodup_cons.mp hnd).1; rw [← e]; exact List.mem_map_of_mem hp
      rw [g1o _ this]; exact hfree p (by simp [hp])
    obtain ⟨i1, i2, i3, i4⟩ := writeRest_chain rest g1 s d g1s (by simpa using hnd) hfree'
    generalize hh : run g1 (writeRest s d rest) = h at i1 i2 i3 i4
    have hw : walk h.secs nSec (some s) = s :: rest.map Prod.fst :=
      walk_of_chainOk i3 (by simpa using hlen)
    refine ⟨by rw [i1, b2]; rfl, ?_, by simpa using i3, by simpa using hw, ?_, ?_⟩
    · intro u hu
      have hus : u ≠ s := by intro e; apply hu; simp [e]
      rw [i2 u (by simpa using hu), g1o u hus]
    · simp only [List.head?_cons, Option.map_some, contents]
      rw [hw]
      exact flatMap_visible h.secs ((s, d) :: rest) (fun p hp => (i4 p hp).1)
    · intro u hu
      simp only [List.map_cons, List.mem_cons, List.mem_map] at hu
      rcases hu with rfl | ⟨p, hp, rfl⟩
      · simp [(i4 (u, d) (by simp)).2]
      · simp [(i4 p (by simp [hp])).2]

end GpFs
