import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_7
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_7: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_7/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_7.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_7
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_7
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

/-- The state's current instruction is `BRet`. -/
def atBRet (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some .BRet => true
  | _ => false

/-- The top stack frame of the state, if any. -/
def topFrame (st : SState) : Option StackFrame :=
  match unStack (st_stack st) with
  | sf :: _ => some sf
  | [] => none

/-- The value held by register `r` of the state, if it exists. -/
def regValue (st : SState) (r : regId) : Option Value :=
  match registerContent (st_regs st) r with
  | some (.Atm v _) => some v
  | none => none

/-- The returning frame `SF (PAtm _ lpc') saved r1 b` exposes the returned register at the
observer: its return PC label `lpc'` and its result label `b` both flow to `lab`, its result
register `r1` exists among the saved registers, and the BRet side condition
`pc ⊑ b ⊔ lpc'` holds for the current PC label `pc`. -/
def exposingFrame (lab pc : Label) (sf : StackFrame) : Bool :=
  match sf with
  | .SF (.PAtm _ lpc') saved r1 b =>
    flows lpc' lab && flows b lab && flows pc (join b lpc') &&
      (registerContent saved r1).isSome

/-- The result register named by a stack frame. -/
def frameResultReg (sf : StackFrame) : regId :=
  match sf with
  | .SF _ _ r1 _ => r1

/-- b(x): both states are at a `BRet` with an observable PC, the (shared) top frame exposes its
result register at the observer and passes the side condition, and the two states hold
different values in the register being returned (a value secret at `lab`, since the states are
indistinguishable). -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    let pc := pc_lab (st_pc st1)
    match topFrame st1 with
    | some sf =>
      atBRet st1 && flows pc lab && exposingFrame lab pc sf &&
        (match regValue st1 (frameResultReg sf), regValue st2 (frameResultReg sf) with
         | some v1, some v2 => v1 != v2
         | _, _ => false)
    | none => false


end IFC.Claims.OpBRet_7
