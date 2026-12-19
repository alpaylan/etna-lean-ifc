import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_3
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

/-- The facts of a `Write r1 r2` at the current PC of `st`: the pointer `p` in `r1` with its
label `lp`, the value `v` in `r2` with its label `lv`, the label `lv'` of the cell at `p`, and
the label `lf` of the frame of `p`. `none` unless the current instruction is a `Write`, `r1`
holds a pointer, `r2` exists, and the cell at `p` and its frame exist. -/
def writeOperands (st : SState) :
    Option (Pointer × Label × Value × Label × Label × Label) :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some (.Atm v lv) =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some (.Atm _ lv'), some lf => some (p, lp, v, lv, lv', lf)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The `Write` at `st`'s PC is enabled: `pc ⊔ lp ⊑ lv'` (the PC label joined with the
pointer's label flows to the label of the overwritten cell). -/
def writeEnabled (st : SState) : Bool :=
  match writeOperands st with
  | some (_, lp, _, _, lv', _) => flows (join (pc_lab (st_pc st)) lp) lv'
  | none => false

/-- Leak: the PC is observable, the overwritten cell (label `lv'`) and its frame (label `lf`)
are observable, but the written values are secret (`lv` not observable) and differ between the
two states. -/
def secretIntoObservableCell (lab : Label) (st1 st2 : SState) : Bool :=
  isLow (pc_lab (st_pc st1)) lab &&
  match writeOperands st1, writeOperands st2 with
  | some (_, _, v1, lv, lv', lf), some (_, _, v2, _, _, _) =>
    isLow lv' lab && isLow lf lab && !isLow lv lab && v1 != v2
  | _, _ => false

/-- The stamp of the frame a value points to, if it is a pointer. -/
def pointerStamp : Value → Option Label
  | .Vptr (.Ptr fp _) => some (Memory.stamp fp)
  | _ => none

/-- Ill-formedness at label `l`: the frame of the target pointer `p` is reachable at `l`, its
label `lf` and the overwritten cell's label `lv'` flow to `l`, and the written value is a
pointer to a frame whose stamp does not flow to `l`. -/
def badPointerAt (st : SState) (l : Label) : Bool :=
  match writeOperands st with
  | some (.Ptr fp _, _, v, _, lv', lf) =>
    decide (fp ∈ reachable l st) && isLow lf l && isLow lv' l &&
    match pointerStamp v with
    | some s => !isLow s l
    | none => false
  | none => false

/-- Some label `l` at which `badPointerAt st l` holds. -/
def badPointer (st : SState) : Bool := all_labels.any (badPointerAt st)

/-- The steps that P needs are enabled: `st1`'s, and `st2`'s too when `st1`'s PC is
observable. -/
def neededStepsEnabled (lab : Label) (st1 st2 : SState) : Bool :=
  writeEnabled st1 && (!isLow (pc_lab (st_pc st1)) lab || writeEnabled st2)

/-- b(x): a `Write` whose needed steps are enabled, and that either copies a secret,
differing value into an observable cell, or writes into a reachable cell a pointer to a frame
stamped too high (in `st1`, or in `st2` when the PC is observable). -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    neededStepsEnabled lab st1 st2 &&
    (secretIntoObservableCell lab st1 st2 || badPointer st1 ||
      (isLow (pc_lab (st_pc st1)) lab && badPointer st2))


end IFC.Claims.OpWrite_3
