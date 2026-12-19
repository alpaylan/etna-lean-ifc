import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPSetOff_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPSetOff_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPSetOff_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPSetOff_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPSetOff_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPSetOff_1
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

/-- The state's current instruction is `PSetOff r1 r2 r3` with `r1` holding a pointer, `r2` an
integer and `r3` an existing register: the pointer's frame and the integer. -/
def psetoffOperands (st : SState) : Option (mframe × Int) :=
  match SState_instr_lookup st with
  | some (.PSetOff r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2,
        registerContent (st_regs st) r3 with
    | some (.Atm (.Vptr (.Ptr fp _)) _), some (.Atm (.Vint n) _), some _ => some (fp, n)
    | _, _, _ => none
  | _ => none

/-- The frames reachable at observer `l` from the single root frame `fp` in `st`'s memory
(through `l`-observable pointers in `l`-observable frames). -/
def reachableFromFrame (l : Label) (st : SState) (fp : mframe) : List mframe :=
  reachable_from_root_set l st (2 + mem_atoms (st_mem st)) [] [fp]

/-- For some label `l` at which `st`'s PC is observable, a frame reachable at `l` from `fp` has a
stamp that does not flow to `l`. -/
def frameReachesHighStamp (st : SState) (fp : mframe) : Bool :=
  all_labels.any fun l =>
    isLow (pc_lab (st_pc st)) l &&
      (reachableFromFrame l st fp).any fun mf => !isLow (Memory.stamp mf) l

/-- b(x): the instruction is a `PSetOff` on a pointer and an integer, and either the PC is
observable and the two states' (frame, offset) pairs differ, or the pointer's frame reaches a
frame stamped above some label at which the PC is observable (in either state). -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match psetoffOperands st1 with
    | none => false
    | some (fp1, n1) =>
      if isLow (pc_lab (st_pc st1)) lab then
        match psetoffOperands st2 with
        | some (fp2, n2) =>
          fp1 != fp2 || n1 != n2 || frameReachesHighStamp st1 fp1 || frameReachesHighStamp st2 fp2
        | none => false
      else frameReachesHighStamp st1 fp1


end IFC.Claims.OpPSetOff_1
