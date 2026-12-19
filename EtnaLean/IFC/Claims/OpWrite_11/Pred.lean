import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_11
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_11: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_11/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_11.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_11
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_11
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

/-- The state's current instruction is `Write r1 r2` and its step is enabled: `r1` holds a
pointer (label `lp`) to an existing cell (old label `lv'`) of a frame labelled `lf`, `r2` holds
an atom (label `lv`), and `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lv'`. -/
def writeEnabled (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some (.Atm _ lv) =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some (.Atm _ lv'), some lf =>
        flows (join (join (pc_lab (st_pc st)) lp) lv) (join lf lv')
      | _, _ => false
    | _, _ => false
  | _ => false

/-- The state's PC label is not observable at `lab`. -/
def pcHidden (lab : Label) (st : SState) : Bool :=
  !isLow (pc_lab (st_pc st)) lab

/-- The two states differ, at `lab`, in a part that `indist` only compares when a PC is
observable: their instruction addresses, their registers, or their whole stacks. -/
def hiddenPartsDiffer (lab : Label) (st1 st2 : SState) : Bool :=
  (match st_pc st1, st_pc st2 with
   | .PAtm j1 _, .PAtm j2 _ => j1 != j2) ||
  !indist_list indist_atom lab (st_regs st1) (st_regs st2) ||
  !indist_stack lab (st_stack st1) (st_stack st2)

/-- b(x): both states are at an enabled `Write`, the PC is hidden from the observer, and the
states differ in their hidden instruction address, registers or stack. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    pcHidden lab st1 && writeEnabled st1 && writeEnabled st2 && hiddenPartsDiffer lab st1 st2


end IFC.Claims.OpWrite_11
