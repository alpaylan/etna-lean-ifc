import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpMov_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpMov_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpMov_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpMov_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpMov_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpMov_1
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

open Value Atom Pointer

/-- The instruction at the state's PC is `Mov r1 r2` with both registers in range: the
source register `r1` holds an atom and the destination register `r2` exists. -/
def movRegs (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (.Mov r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some _, some _ => some (r1, r2)
    | _, _ => none
  | _ => none

/-- The PC is observable at `lab`, and the source register `r1` holds, in the two states,
atoms whose (common) label is not observable at `lab` and whose values differ. -/
def secretSourceDiffers (lab : Label) (st1 st2 : SState) (r1 : regId) : Bool :=
  is_low_SState st1 lab &&
  match registerContent (st_regs st1) r1, registerContent (st_regs st2) r1 with
  | some (Atm v1 k), some (Atm v2 _) => !isLow k lab && v1 != v2
  | _, _ => false

/-- The frames of the state's memory reachable at label `l` from frame `fp` alone (through
`l`-observable pointers in `l`-observable frames), with the fuel bound of `reachable`. -/
def framesReachableFrom (l : Label) (st : SState) (fp : mframe) : List mframe :=
  reachable_from_root_set l st (2 + mem_atoms (st_mem st)) [] [fp]

/-- The source register `r1` holds a pointer to frame `fp` with label `k`, and at some label
`l` above the PC label but not above `k`, a frame reachable from `fp` has a stamp that does not
flow to `l`. -/
def hiddenPointerToHighStamp (st : SState) (r1 : regId) : Bool :=
  match registerContent (st_regs st) r1 with
  | some (Atm (Vptr (Ptr fp _)) k) =>
    all_labels.any fun l =>
      flows (pc_lab (st_pc st)) l && !flows k l &&
        (framesReachableFrom l st fp).any fun f => !flows (Memory.stamp f) l
  | _ => false

/-- b(x): the PC points at an enabled `Mov r1 r2`, and either (PC observable) the source is a
secret whose value differs between the two states, or the source of the first state (or, with
an observable PC, of either state) is a pointer, hidden at some label `l` above the PC, from
which a frame whose stamp does not flow to `l` is reachable at `l`. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match movRegs st1 with
    | some (r1, _) =>
      secretSourceDiffers lab st1 st2 r1 ||
      hiddenPointerToHighStamp st1 r1 ||
      (is_low_SState st1 lab && hiddenPointerToHighStamp st2 r1)
    | none => false


end IFC.Claims.OpMov_1
