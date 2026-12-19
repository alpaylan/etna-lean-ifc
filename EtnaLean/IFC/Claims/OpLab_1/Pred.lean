import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpLab_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpLab_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpLab_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpLab_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpLab_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpLab_1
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

/-- `r` is a valid index into the register file `rs` (`0 ≤ r < length`). -/
def regInRange (rs : regSet) (r : regId) : Bool :=
  0 ≤ r && r < (rs.length : Int)

/-- The instruction at the PC is `Lab r1 r2` with both registers in range, i.e. the `Lab`
step is not stuck on this state. -/
def labEnabled (st : SState) (r1 r2 : regId) : Bool :=
  SState_instr_lookup st == some (.Lab r1 r2) &&
    regInRange (st_regs st) r1 && regInRange (st_regs st) r2

/-- The register files `rs1`, `rs2` are observably different at `lab` somewhere other than at
index `skip` (or have different lengths). -/
def regsDifferAwayFrom (lab : Label) : Nat → regSet → regSet → Bool
  | 0, _ :: t1, _ :: t2 => !indist_list indist_atom lab t1 t2
  | s + 1, a :: t1, b :: t2 => !indist_atom lab a b || regsDifferAwayFrom lab s t1 t2
  | _, [], [] => false
  | _, _, _ => true

/-- The labels of register `r` in the two register files differ. -/
def regLabelsDiffer (rs1 rs2 : regSet) (r : regId) : Bool :=
  (registerContent rs1 r).map atom_lab != (registerContent rs2 r).map atom_lab

/-- The two states are observably different in a way the high PC was hiding: different PC
addresses, observably different stacks, registers observably different outside `r2`, or
different labels in the read register `r1`. -/
def hiddenDifference (lab : Label) (st1 st2 : SState) (r1 r2 : regId) : Bool :=
  (st_pc st1).1 != (st_pc st2).1 ||
    !indist_stack lab (st_stack st1) (st_stack st2) ||
    regsDifferAwayFrom lab r2.toNat (st_regs st1) (st_regs st2) ||
    regLabelsDiffer (st_regs st1) (st_regs st2) r1

/-- b(x): both states run the same enabled `Lab r1 r2` under a PC that the observer cannot see,
and the states differ in something the high PC was hiding. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match SState_instr_lookup st1 with
    | some (.Lab r1 r2) =>
      !flows (pc_lab (st_pc st1)) lab &&
        labEnabled st1 r1 r2 && labEnabled st2 r1 r2 &&
        hiddenDifference lab st1 st2 r1 r2
    | _ => false


end IFC.Claims.OpLab_1
