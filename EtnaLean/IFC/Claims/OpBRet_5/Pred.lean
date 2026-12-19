import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_5
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_5: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_5/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_5.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_5
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_5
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

open Value Atom Ptr_atom Pointer StackFrame Stack SState

/-- The state's next instruction is `BRet` and its stack's top frame is `SF (PAtm _ lpc') saved r B`:
returns that frame. -/
def bretFrame (st : SState) : Option StackFrame :=
  match SState_instr_lookup st, unStack (st_stack st) with
  | some .BRet, sf :: _ => some sf
  | _, _ => none

/-- The atom in the current register named by the top frame's result register `r`. -/
def returnedAtom (st : SState) : Option Atom :=
  match bretFrame st with
  | some (SF _ _ r _) => registerContent (st_regs st) r
  | none => none

/-- The `BRet` is enabled (written with `flows` over the input's labels): the current PC label
flows to the frame's result label `B`, the result register `r` exists among the current
registers and among the frame's saved registers. -/
def bretEnabled (st : SState) : Bool :=
  match bretFrame st with
  | some (SF _ saved r B) =>
    flows (pc_lab (st_pc st)) B && (registerContent (st_regs st) r).isSome &&
      (registerContent saved r).isSome
  | none => false

/-- The returned register's label `R` does not flow to `B ⊔ lpc'`, the join of the frame's result
label and its return address label. -/
def returnedAboveFrame (st : SState) : Bool :=
  match bretFrame st, returnedAtom st with
  | some (SF (PAtm _ lpc') _ _ B), some a => !flows (atom_lab a) (join B lpc')
  | _, _ => false

/-- The top frame's return address label and result label `B` both flow to `lab`. -/
def frameObservable (lab : Label) (st : SState) : Bool :=
  match bretFrame st with
  | some (SF (PAtm _ lpc') _ _ B) => flows lpc' lab && flows B lab
  | none => false

/-- The top frame's return address label flows to `lab`. -/
def returnAddrObservable (lab : Label) (st : SState) : Bool :=
  match bretFrame st with
  | some (SF (PAtm _ lpc') _ _ _) => flows lpc' lab
  | none => false

/-- The two states hold different atoms in the returned register. -/
def returnedDiffers (st1 st2 : SState) : Bool :=
  returnedAtom st1 != returnedAtom st2

/-- Some frame reachable at `l` from the frame `fp` in the input memory (`reachable_from_root_set`
with `fp` as the only root) has a stamp that does not flow to `l`. -/
def unstampedFrom (l : Label) (st : SState) (fp : mframe) : Bool :=
  (reachable_from_root_set l st (2 + mem_atoms (st_mem st)) [] [fp]).any
    fun mf => !flows (Memory.stamp mf) l

/-- For some label `l` to which the top frame's return address label and result label `B` flow,
the returned register holds a pointer to a frame from which a frame stamped above `l` is
reachable at `l`. -/
def returnsUnstampedPointer (st : SState) : Bool :=
  all_labels.any fun l =>
    frameObservable l st &&
      match returnedAtom st with
      | some (Atm (Vptr (Ptr fp _)) _) => unstampedFrom l st fp
      | _ => false

/-- `st`'s returned register is not below `B ⊔ lpc'` and holds a pointer exposing a frame stamped
above a label at which the top frame is observable. -/
def exposesUnstamped (st : SState) : Bool :=
  returnedAboveFrame st && returnsUnstampedPointer st

/-- b(x): `st1` executes an enabled `BRet`, and a returned register whose label is not below the
frame's `B ⊔ lpc'` becomes visible: either (observable PC) the frame is observable and the two
states return different atoms, or the returned value is a pointer that exposes a frame stamped
above some label at which the returned frame is observable (in `st1`, or in `st2` when `st2`'s
step is compared: observable PC, or unobservable PC returning to an observable one). -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    bretEnabled st1 &&
      if isLow (pc_lab (st_pc st1)) lab then
        bretEnabled st2 &&
          ((returnedAboveFrame st1 && frameObservable lab st1 && returnedDiffers st1 st2) ||
            exposesUnstamped st1 || exposesUnstamped st2)
      else if returnAddrObservable lab st1 then
        bretEnabled st2 && returnAddrObservable lab st2 &&
          (exposesUnstamped st1 || exposesUnstamped st2)
      else exposesUnstamped st1


end IFC.Claims.OpBRet_5
