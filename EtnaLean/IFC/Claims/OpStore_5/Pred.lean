import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpStore_5
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpStore_5: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpStore_5/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpStore_5.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpStore_5
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpStore_5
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

/-- The instruction at the PC of `st` is a `Store r1 r2` that can run: `r1` holds a pointer
(label `lp`) to an existing address of a frame labelled `lf`, `r2` holds an atom, and the
store's side condition `lp ⊔ pc ⊑ lf` holds. -/
def storeEnabled (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Store r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some _ =>
      match mlab (st_mem st) p, load (st_mem st) p with
      | some lf, some _ => flows (join lp (pc_lab (st_pc st))) lf
      | _, _ => false
    | _, _ => false
  | _ => false

/-- The PC of `st` is not observable at `lab`. -/
def pcHidden (lab : Label) (st : SState) : Bool :=
  !isLow (pc_lab (st_pc st)) lab

/-- The instruction address of the PC of `st` (its label left out). -/
def pcAddr (st : SState) : Int :=
  match st_pc st with
  | .PAtm i _ => i

/-- The two states differ in a part that only an observable PC makes visible: the PC
addresses, or the stacks or the registers are distinguishable at `lab`. -/
def hiddenPartsDiffer (lab : Label) (st1 st2 : SState) : Bool :=
  pcAddr st1 != pcAddr st2 ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  !indist_list indist_atom lab (st_regs st1) (st_regs st2)

/-- Some register of `rs` holds a pointer observable at `l` (its label flows to `l`) into a
block whose stamp does not flow to `l`. -/
def regsPointAboveStamp (l : Label) (rs : regSet) : Bool :=
  rs.any fun a =>
    match a with
    | .Atm (.Vptr (.Ptr b _)) la => isLow la l && !isLow (Memory.stamp b) l
    | _ => false

/-- At some label `l` that the PC of `st` hides (the PC label does not flow to `l`), a
register holds an `l`-observable pointer into a block stamped above `l`. -/
def hiddenRegsPointAboveStamp (st : SState) : Bool :=
  all_labels.any fun l =>
    !isLow (pc_lab (st_pc st)) l && regsPointAboveStamp l (st_regs st)

/-- b(x): both states run an enabled `Store`, and either the PC is hidden from the observer and
the states differ in their PC address, stack or registers (parts the hidden PC lets differ), or
one state's registers, at a label its PC hides, point into a block stamped above that label. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    storeEnabled st1 && storeEnabled st2 &&
    ((pcHidden lab st1 && hiddenPartsDiffer lab st1 st2) ||
      hiddenRegsPointAboveStamp st1 || hiddenRegsPointAboveStamp st2)


end IFC.Claims.OpStore_5
