import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpStore_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpStore_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpStore_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpStore_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpStore_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpStore_2
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/
open IFC Etna

/-- The target cell is observable at `lab`: the pointer's frame has a stamp that flows to `lab`
and a frame label that flows to `lab`, and the pointer label flows to the frame label (the
store's enabling condition). -/
def observableTarget (lab : Label) (m : memory) (p : Pointer) (lp : Label) : Bool :=
  match p, mlab m p with
  | .Ptr fp _, some lf => flows lp lf && flows lf lab && flows (Memory.stamp fp) lab
  | _, none => false

/-- The atom `a` is distinguishable at `lab` from the atom currently held at `p` (which exists,
i.e. the offset is in bounds). -/
def cellDiffers (lab : Label) (m : memory) (p : Pointer) (a : Atom) : Bool :=
  match load m p with
  | some old => !indist_atom lab old a
  | none => false

/-- `st` is at an unobservable PC, its instruction is `Store r1 r2`, `r1` holds a pointer into an
observable cell (with the pointer label flowing to the frame label), and `r2` holds an atom that
an observer at `lab` can tell apart from that cell's current contents. -/
def highPcObservableStore (lab : Label) (st : SState) : Bool :=
  !flows (pc_lab (st_pc st)) lab &&
  match SState_instr_lookup st with
  | some (.Store r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some a =>
      observableTarget lab (st_mem st) p lp && cellDiffers lab (st_mem st) p a
    | _, _ => false
  | _ => false

/-- b(x): the first state stores, under a PC its observer cannot see, a distinguishable atom
into a cell its observer can see. -/
def member : Input → Bool
  | .Var lab st1 _ => highPcObservableStore lab st1


end IFC.Claims.OpStore_2
