import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_10
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_10: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_10/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_10.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_10
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_10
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

/-- The state is about to execute `BRet`: the instruction at its PC is `BRet`. -/
def atBRet (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some .BRet => true
  | _ => false

/-- The returned atom of a state about to return: the content of the current register named by
the top stack frame's result register (`none` if the stack is empty or the register is out of
range). -/
def returnedAtom (st : SState) : Option Atom :=
  match st_stack st with
  | .ST (.SF _ _ r1 _ :: _) => registerContent (st_regs st) r1
  | _ => none

/-- The return is enabled (BRet's side condition, written over the input's labels): the top stack
frame exists, its result register indexes both the current and the saved registers, and the
returned atom's label joined with the current PC label flows to the frame's result label joined
with the return address's label. -/
def returnEnabled (st : SState) : Bool :=
  match st_stack st with
  | .ST (.SF (.PAtm _ lpc') saved r1 b :: _) =>
    match registerContent (st_regs st) r1, registerContent saved r1 with
    | some (.Atm _ r), some _ => flows (join r (pc_lab (st_pc st))) (join b lpc')
    | _, _ => false
  | _ => false

/-- The top stack frame's return address is observable at `lab`. -/
def returnsObservable (lab : Label) (st : SState) : Bool :=
  match st_stack st with
  | .ST (.SF (.PAtm _ lpc') _ _ _ :: _) => flows lpc' lab
  | _ => false

/-- The values of the two returned atoms differ (both exist). -/
def returnedValuesDiffer (st1 st2 : SState) : Bool :=
  match returnedAtom st1, returnedAtom st2 with
  | some (.Atm v1 _), some (.Atm v2 _) => v1 != v2
  | _, _ => false

/-- b(x): both states execute an enabled `BRet` into a return address observable at `lab`, and
the registers they return hold different values (a secret, since the states are
indistinguishable). -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    atBRet st1 && atBRet st2 &&
    returnEnabled st1 && returnEnabled st2 &&
    returnsObservable lab st1 && returnsObservable lab st2 &&
    returnedValuesDiffer st1 st2


end IFC.Claims.OpBRet_10
