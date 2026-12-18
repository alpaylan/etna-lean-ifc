import EtnaLean.IFC.Labels
import EtnaLean.IFC.Utils
/-!
# ETNA IFC: the memory

Port of `etna-rocq-ifc/Src/Memory.v`. A memory maps each stamp (a label) to the list of frames
allocated at that stamp; a block (frame pointer) is an index into that list and the stamp. The map
is Coq's `FMapWeakList` over labels: an association list without duplicate keys, where `add`
replaces a key's entry in place or appends a new one at the end (`Map`, with the `FMapWeakList`
operations the workload uses). The functions are in `IFC.Memory` (Coq's `Memory.alloc` etc.).
-/

namespace IFC

/-- A frame: its label and its contents. -/
inductive memframe (A : Type) where
  | Fr (lab : Label) : List A → memframe A
  deriving Repr, DecidableEq, Inhabited

/-- `FMapWeakList.Make(Label).t elt`: an association list from labels, without duplicate keys. -/
structure Map (elt : Type) where
  this : List (Label × elt)
  deriving Repr, DecidableEq, Inhabited

namespace Map

def empty {elt : Type} : Map elt := ⟨[]⟩

def findRaw {elt : Type} (k : Label) : List (Label × elt) → Option elt
  | [] => none
  | (k', x) :: s => if k = k' then some x else findRaw k s

def find {elt : Type} (k : Label) (m : Map elt) : Option elt := findRaw k m.this

def addRaw {elt : Type} (k : Label) (x : elt) : List (Label × elt) → List (Label × elt)
  | [] => [(k, x)]
  | (k', y) :: l => if k = k' then (k, x) :: l else (k', y) :: addRaw k x l

def add {elt : Type} (k : Label) (x : elt) (m : Map elt) : Map elt := ⟨addRaw k x m.this⟩

def map {elt elt' : Type} (f : elt → elt') (m : Map elt) : Map elt' :=
  ⟨m.this.map fun (k, x) => (k, f x)⟩

def elements {elt : Type} (m : Map elt) : List (Label × elt) := m.this

def from_list {elt : Type} (l : List (Label × elt)) : Map elt :=
  l.foldl (fun acc kv => add kv.1 kv.2 acc) empty

end Map

/-- A block (frame pointer): the frame's index among the frames of its stamp, and the stamp. -/
abbrev block := Int × Label

abbrev mem (A : Type) := Map (List (memframe A))

namespace Memory

def stamp (b : block) : Label := b.2

def put_stamp (s : Label) (b : block) : block := (b.1, s)

def get_memframe {A : Type} (m : mem A) (b : block) : Option (memframe A) :=
  match m.find b.2 with
  | some bs => nth_error_Z bs b.1
  | none => none

def next {A : Type} (m : mem A) (s : Label) : Int :=
  match m.find s with
  | some bs => bs.length
  | none => 0

/-- `Z_seq z1 z2`: the `Z.to_nat z2` integers from `z1` (Coq's `map Z.of_nat (iota ..)`). -/
def Z_seq (z1 z2 : Int) : List Int :=
  (List.range' z1.toNat z2.toNat).map fun (n : Nat) => (n : Int)

def get_blocks_at_level {A : Type} (m : mem A) (s : Label) : List block :=
  let max := next m s
  let indices := Z_seq 0 max
  indices.map fun ind => (ind, s)

def get_blocks {A : Type} (ss : List Label) (m : mem A) : List block :=
  (ss.map (get_blocks_at_level m)).flatten

def map {A B : Type} (f : memframe A → memframe B) (m : mem A) : mem B :=
  Map.map (List.map f) m

def empty (A : Type) : mem A := Map.empty

def upd_memframe {A : Type} (m : mem A) (b : block) (fr : memframe A) : Option (mem A) :=
  let (i, s) := b
  match m.find s with
  | none => none
  | some l =>
    match update_list_Z l i fr with
    | some l' => some (m.add s l')
    | none => none

def alloc {A : Type} (m : mem A) (s : Label) (fr : memframe A) : block × mem A :=
  match m.find s with
  | some l =>
    let i : Int := l.length
    ((i, s), m.add s (l ++ [fr]))
  | none => ((0, s), m.add s [fr])

end Memory

end IFC
