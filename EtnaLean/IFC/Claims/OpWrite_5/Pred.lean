import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_5
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_5: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_5/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_5.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_5
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_5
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

/-- The target of the current instruction when it is `Write r1 r2` and the step is enabled:
`r1` holds a pointer `p`, `r2` holds the atom `Atm v lv`, the cell at `p` exists, and `lv` flows
to the label of `p`'s frame (the rule's side condition). Returns `p`, the written value `v`,
and the cell's current atom. -/
def writeTarget (st : SState) : Option (Pointer × Value × Atom) :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) _), some (.Atm v lv) =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some old, some lf => if flows lv lf then some (p, v, old) else none
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The cell at `p` is observable at `obs` (its frame's stamp and label, and its current atom's
label, flow to `obs`) and the value `v` differs from the cell's current value `old`. -/
def visibleCellChange (obs : Label) (m : memory) (p : Pointer) (v : Value) (old : Atom) : Bool :=
  match p, mlab m p, old with
  | .Ptr fp _, some lf, .Atm ov ol =>
    flows (Memory.stamp fp) obs && flows lf obs && flows ol obs && v != ov
  | _, _, _ => false

/-- `st`'s enabled `Write` targets an observable cell and writes a value different from the
one it holds. -/
def writeChangesVisibleCell (obs : Label) (st : SState) : Bool :=
  match writeTarget st with
  | some (p, v, old) => visibleCellChange obs (st_mem st) p v old
  | none => false

/-- Both states' `Write` steps are enabled and their pointers differ. -/
def writeTargetsDiffer (st1 st2 : SState) : Bool :=
  match writeTarget st1, writeTarget st2 with
  | some (p1, _, _), some (p2, _, _) => p1 != p2
  | _, _ => false

/-- b(x): a `Write` that leaks. Either the PC is not observable and the write changes the value
of an observable cell (a high-context write to low memory); or the PC is observable, the two
states write through different pointers (so the pointer's label is high), and one of them
changes the value of an observable cell. -/
def member : Input → Bool
  | .Var obs st1 st2 =>
    if is_low_SState st1 obs then
      writeTargetsDiffer st1 st2 &&
        (writeChangesVisibleCell obs st1 || writeChangesVisibleCell obs st2)
    else
      writeChangesVisibleCell obs st1


end IFC.Claims.OpWrite_5
