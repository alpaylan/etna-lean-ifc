import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPcLab_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPcLab_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPcLab_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPcLab_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPcLab_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPcLab_1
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

/-- The register named by a `PcLab r` instruction, `none` for any other instruction. -/
def pcLabTarget : Option Instr → Option regId
  | some (.PcLab r) => some r
  | _ => none

/-- `r` names an existing register of `st` (the register file has an entry at index `r`). -/
def hasRegister (st : SState) (r : regId) : Bool :=
  (registerContent (st_regs st) r).isSome

/-- Some register at an index other than `r` is distinguishable at `lab` between `rs1` and `rs2`
(`k` is the index of the head), or the two register files have different lengths. -/
def regsDifferExcept (lab : Label) (r : regId) : Int → regSet → regSet → Bool
  | _, [], [] => false
  | k, a1 :: rs1, a2 :: rs2 =>
    (k != r && !indist_atom lab a1 a2) || regsDifferExcept lab r (k + 1) rs1 rs2
  | _, _, _ => true

/-- The two states differ, at `lab`, in something a low PC would expose: the PC index, the PC
label, the whole stack (not only its part above the first observable return address), or a
register other than `r`. -/
def exposedDifference (lab : Label) (r : regId) (st1 st2 : SState) : Bool :=
  pc_lab (st_pc st1) != pc_lab (st_pc st2) ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  regsDifferExcept lab r 0 (st_regs st1) (st_regs st2)

/-- The PC indices of the two states differ. -/
def pcIndexDiffers (st1 st2 : SState) : Bool :=
  match st_pc st1, st_pc st2 with
  | .PAtm j1 _, .PAtm j2 _ => j1 != j2

/-- b(x): `st1`'s PC is not observable at `lab`; both states are at a `PcLab` instruction whose
target register exists; and the states differ in their PC index, or (with the same target
register) in their PC label, their full stack, or a register other than the target. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    isHigh (pc_lab (st_pc st1)) lab &&
    match pcLabTarget (SState_instr_lookup st1), pcLabTarget (SState_instr_lookup st2) with
    | some r1, some r2 =>
      hasRegister st1 r1 && hasRegister st2 r2 &&
      (pcIndexDiffers st1 st2 || (r1 == r2 && exposedDifference lab r1 st1 st2))
    | _, _ => false


end IFC.Claims.OpPcLab_1
