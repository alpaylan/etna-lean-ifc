import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_1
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

open Value Atom Ptr_atom StackFrame Stack

/-- The state's current instruction (read from its instruction memory at its PC) is `BRet`. -/
def atBRet (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some .BRet => true
  | _ => false

/-- The top stack frame of the state, if any. -/
def topFrame (st : SState) : Option StackFrame :=
  match unStack (st_stack st) with
  | sf :: _ => some sf
  | [] => none

/-- `r` is an index of the register list `rs`. -/
def inRange (rs : regSet) (r : regId) : Bool :=
  0 ≤ r && r < (rs.length : Int)

/-- The values of register `r` exist in both register lists and differ. -/
def valuesDiffer (rs1 rs2 : regSet) (r : regId) : Bool :=
  match registerContent rs1 r, registerContent rs2 r with
  | some (Atm v1 _), some (Atm v2 _) => v1 != v2
  | _, _ => false

/-- Both states return (`BRet`) through top stack frames with the same return address, the
same result register `r1` and the same result label `B`; the return address's label and `B`
are observable at `lab`; `r1` indexes both frames' saved registers; and the current values of
`r1` differ between the two states. -/
def bretLeak (lab : Label) (st1 st2 : SState) : Bool :=
  atBRet st1 && atBRet st2 &&
  match topFrame st1, topFrame st2 with
  | some (SF ret1 saved1 r1 b1), some (SF ret2 saved2 r2 b2) =>
    ret1 == ret2 && r1 == r2 && b1 == b2 &&
    isLow (pc_lab ret1) lab && isLow b1 lab &&
    inRange saved1 r1 && inRange saved2 r1 &&
    valuesDiffer (st_regs st1) (st_regs st2) r1
  | _, _ => false

/-- b(x): both states return through the same observable frame with an observable result
label, while the value in the result register differs between them. -/
def member : Input → Bool
  | .Var lab st1 st2 => bretLeak lab st1 st2


end IFC.Claims.OpBRet_1
