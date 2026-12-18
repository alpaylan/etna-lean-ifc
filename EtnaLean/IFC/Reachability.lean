import EtnaLean.IFC.Machine
/-!
# ETNA IFC: reachability and well-formedness

Port of `etna-rocq-ifc/Src/Reachability.v`. A state is well formed when, for every label `l`,
every frame reachable from the `l`-observable roots (the registers if the PC is observable, and the
saved registers of the stack frames whose return address is observable) through `l`-observable
pointers in `l`-observable frames has a stamp that flows to `l`.

`reachable_from_root_set` is a Coq `Function` whose termination proof is admitted (its measure is
the constant `0`). Here it takes fuel: each call removes a frame from the worklist, and a frame
adds its pointers to the worklist only the first time it is visited, so the calls are bounded by
the length of the initial worklist plus the number of atoms in the memory (`reachable` passes
`1 +` that bound), and the fuel never runs out.
-/

namespace IFC
open Value Atom Ptr_atom Pointer StackFrame Stack SState

def is_low_pointer (obs : Label) (a : Atom) : Bool :=
  match a with
  | Atm (Vptr _) l => isLow l obs
  | _ => false

def extract_mframe (a : Atom) : Option mframe :=
  match a with
  | Atm (Vptr (Ptr fp _)) _ => some fp
  | _ => none

/-- Add the elements of `l` that are not in `acc` to the front of `acc`. -/
def nub_by_aux {A : Type} [DecidableEq A] : List A → List A → List A
  | [], acc => acc
  | h :: t, acc => if h ∈ acc then nub_by_aux t acc else nub_by_aux t (h :: acc)

def nub_by {A : Type} [DecidableEq A] (l : List A) : List A := nub_by_aux l []

def get_mframes_from_atoms (obs : Label) (atoms : List Atom) : List mframe :=
  nub_by ((atoms.filter (is_low_pointer obs)).filterMap extract_mframe)

def get_root_set_stack (obs : Label) (acc : List mframe) : List StackFrame → List mframe
  | [] => acc
  | SF pc rs _ _ :: s' =>
    let new_mframes := if isLow (pc_lab pc) obs then get_mframes_from_atoms obs rs else []
    let acc' := nub_by_aux new_mframes acc
    get_root_set_stack obs acc' s'

def get_root_set (obs : Label) (st : SState) : List mframe :=
  let ⟨_, _, s, r, pc⟩ := st
  let init_root_set := if isLow (pc_lab pc) obs then get_mframes_from_atoms obs r else []
  get_root_set_stack obs init_root_set (unStack s)

def reachable_from_root_set (obs : Label) (st : SState) :
    (fuel : Nat) → (visited worklist : List mframe) → List mframe
  | 0, visited, _ => visited
  | _ + 1, visited, [] => visited
  | fuel + 1, visited, h :: t =>
    if h ∈ visited then
      reachable_from_root_set obs st fuel visited t
    else
      match Memory.get_memframe (st_mem st) h with
      | some (.Fr l atoms) =>
        let newCands := if isLow l obs then get_mframes_from_atoms obs atoms else []
        let worklist' := nub_by_aux newCands t
        reachable_from_root_set obs st fuel (h :: visited) worklist'
      | _ => reachable_from_root_set obs st fuel (h :: visited) t

/-- The number of atoms in the memory (with the root set's length, a bound on the calls of
`reachable_from_root_set`). -/
def mem_atoms (m : memory) : Nat :=
  (m.elements.map fun (_, frs) => (frs.map fun (fr : frame) => match fr with | .Fr _ d => d.length).sum).sum

def reachable (obs : Label) (st : SState) : List mframe :=
  let root_set := get_root_set obs st
  reachable_from_root_set obs st (1 + root_set.length + mem_atoms (st_mem st)) [] root_set

def well_formed_label (st : SState) (l : Label) : Bool :=
  let observable := reachable l st
  observable.all fun mf => let s := Memory.stamp mf; isLow s l

/-- Every frame reachable at a label has a stamp that flows to it, for every label. -/
def well_formed (st : SState) : Bool :=
  all_labels.all (well_formed_label st)

end IFC
