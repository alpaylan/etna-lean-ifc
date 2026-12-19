import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpJump_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpJump_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpJump_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpJump_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpJump_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpJump_2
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

/-- The instruction at the state's PC is `Jump r`; returns `r`. -/
def jumpReg (st : SState) : Option regId :=
  match SState_instr_lookup st with
  | some (.Jump r) => some r
  | _ => none

/-- Register `r` of the state holds an integer; returns it with its label. -/
def intReg (st : SState) (r : regId) : Option (Int × Label) :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vint n) l) => some (n, l)
  | _ => none

/-- At observer `lab`, `st1`'s PC is observable, it executes `Jump r`, register `r` holds an
integer with an unobservable label in `st1`, and an integer in `st2` that differs from it: a
public-PC jump to a secret target that the two states disagree on. -/
def secretJumpTargetsDiffer (lab : Label) (st1 st2 : SState) : Bool :=
  isLow (pc_lab (st_pc st1)) lab &&
  match jumpReg st1 with
  | some r =>
    match intReg st1 r, intReg st2 r with
    | some (a1, l1), some (a2, _) => isHigh l1 lab && a1 != a2
    | _, _ => false
  | none => false

/-- b(x): a jump from an observable PC to a target held in a register whose label is not
observable, and whose integer value differs between the two states. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 => secretJumpTargetsDiffer lab st1 st2


end IFC.Claims.OpJump_2
