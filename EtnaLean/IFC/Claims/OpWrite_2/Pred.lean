import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_2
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

/-- The two states' `Write r1 r2` cell and value, read from the inputs: `some (p, lp, lf, v1, v2,
lv, lold)` when the first state's instruction is `Write r1 r2`, `r1` holds a pointer `p` (label
`lp`) in the first state, `p` names a frame (label `lf`) holding a cell whose current label is
`lold`, and `r2` holds `v1` (label `lv`) in the first state and `v2` in the second. -/
def writeOperands (st1 st2 : SState) :
    Option (Pointer × Label × Label × Value × Value × Label × Label) :=
  match SState_instr_lookup st1 with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st1) r1, registerContent (st_regs st1) r2,
        registerContent (st_regs st2) r2 with
    | some (.Atm (.Vptr p) lp), some (.Atm v1 lv), some (.Atm v2 _) =>
      match load (st_mem st1) p, mlab (st_mem st1) p with
      | some (.Atm _ lold), some lf => some (p, lp, lf, v1, v2, lv, lold)
      | _, _ => none
    | _, _, _ => none
  | _ => none

/-- The pointer's frame has a stamp observable at `obs`. -/
def stampLow (p : Pointer) (obs : Label) : Bool :=
  match p with
  | .Ptr fp _ => isLow (Memory.stamp fp) obs

/-- Leak through `Write`: the PC is observable, the write is allowed (`pc ⊔ lp ⊑ lf`), the
target frame (stamp and label) and the overwritten cell's label are observable, but the written
value's label is not and the two states' written values differ. -/
def writeLeak (obs : Label) (st1 st2 : SState) : Bool :=
  let pc := pc_lab (st_pc st1)
  match writeOperands st1 st2 with
  | some (p, lp, lf, v1, v2, lv, lold) =>
    isLow pc obs && flows (join pc lp) lf && stampLow p obs && isLow lf obs &&
      isLow lold obs && isHigh lv obs && v1 != v2
  | none => false

/-- b(x): see `writeLeak`. -/
def member (x : Input) : Bool :=
  match x with
  | .Var obs st1 st2 => writeLeak obs st1 st2


end IFC.Claims.OpWrite_2
