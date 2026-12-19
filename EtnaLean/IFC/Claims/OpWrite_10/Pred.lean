import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_10
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_10: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_10/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_10.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_10
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_10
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

/-- What a `Write r1 r2` instruction at the state's PC reads from the input state: the target
pointer `ptr` (register `r1`) and its label `ptrLab`, the value `val` (register `r2`) and its label
`valLab`, the label `frameLab` of the target frame, and the label `oldLab` of the atom currently at
the target. -/
structure WriteOperands where
  ptr : Pointer
  ptrLab : Label
  val : Value
  valLab : Label
  frameLab : Label
  oldLab : Label

/-- The operands of the state's current instruction, when it is a `Write r1 r2` whose `r1` holds
a pointer to an existing memory cell and whose `r2` exists. -/
def writeOperands (st : SState) : Option WriteOperands :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some (.Atm v lv) =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some (.Atm _ lo), some lf => some ⟨p, lp, v, lv, lf, lo⟩
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The `Write`'s side condition holds in the state: the PC label, the pointer label and the
value label together flow to the join of the frame label and the overwritten atom's label. -/
def writeEnabled (st : SState) (w : WriteOperands) : Bool :=
  flows (join (join (pc_lab (st_pc st)) w.ptrLab) w.valLab) (join w.frameLab w.oldLab)

/-- The target cell is visible to the observer `lab`: its frame's stamp and its frame label both
flow to `lab` (so the observer compares the cell's atom). -/
def targetObservable (lab : Label) (w : WriteOperands) : Bool :=
  match w.ptr with
  | .Ptr fp _ => flows (Memory.stamp fp) lab && flows w.frameLab lab

/-- High PC: the (enabled) write of the first state goes to a cell the observer can see. -/
def highPcWriteToLowCell (lab : Label) (st1 : SState) : Bool :=
  !is_low_SState st1 lab &&
  match writeOperands st1 with
  | some w => writeEnabled st1 w && targetObservable lab w
  | none => false

/-- Low PC: both states' writes are enabled, one of them targets a cell the observer can see,
and the two writes differ in their target pointer or in the value written. -/
def lowPcDifferingWrites (lab : Label) (st1 st2 : SState) : Bool :=
  is_low_SState st1 lab &&
  match writeOperands st1, writeOperands st2 with
  | some w1, some w2 =>
    writeEnabled st1 w1 && writeEnabled st2 w2 &&
    (targetObservable lab w1 || targetObservable lab w2) &&
    (w1.ptr != w2.ptr || w1.val != w2.val)
  | _, _ => false

/-- b(x): a `Write` whose (enabled) store lands in an observer-visible cell, either under a
high PC, or under a low PC with the two states writing different targets or different values. -/
def member : Input → Bool
  | .Var lab st1 st2 => highPcWriteToLowCell lab st1 || lowPcDifferingWrites lab st1 st2


end IFC.Claims.OpWrite_10
