import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpStore_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpStore_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpStore_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpStore_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpStore_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpStore_1
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/

/-- The operands of the state's current instruction when it is `Store r1 r2`: the pointer held
in register `r1` and the atom held in register `r2` (`none` for another instruction, or when
`r1` does not hold a pointer or `r2` does not exist). -/
def storeOperands (st : SState) : Option (Pointer × Atom) :=
  match SState_instr_lookup st with
  | some (.Store r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) _), some a => some (p, a)
    | _, _ => none
  | _ => none

/-- The slot `p` of the memory `m` is visible to the observer `obs`: its block has a stamp that
flows to `obs`, and its frame exists and has a label that flows to `obs`. -/
def observableSlot (obs : Label) (m : memory) (p : Pointer) : Bool :=
  let ⟨fp, _⟩ := p
  isLow (Memory.stamp fp) obs &&
    match mlab m p with
    | some lf => isLow lf obs
    | none => false

/-- The slot `p` of `m` exists and holds an atom that the observer `obs` can tell apart from
`a`. -/
def slotDiffers (obs : Label) (m : memory) (p : Pointer) (a : Atom) : Bool :=
  match load m p with
  | some old => !indist_atom obs a old
  | none => false

/-- The PC is not observable, and the instruction is `Store` through a pointer to an observable
slot that currently holds an atom observably different from the register to be stored. -/
def highPcStoreLeak (obs : Label) (st : SState) : Bool :=
  !is_low_SState st obs &&
    match storeOperands st with
    | some (p, a) => observableSlot obs (st_mem st) p && slotDiffers obs (st_mem st) p a
    | none => false

/-- The PC is observable, both states execute `Store` through existing slots, the two pointers
differ (so the pointer's label is not observable), and one of the slots is observable and the
atom the one state stores there is observably different from what the other state holds there. -/
def lowPcSplitStoreLeak (obs : Label) (st1 st2 : SState) : Bool :=
  is_low_SState st1 obs &&
    match storeOperands st1, storeOperands st2 with
    | some (p1, a1), some (p2, a2) =>
      (load (st_mem st1) p1).isSome && (load (st_mem st2) p2).isSome && p1 != p2 &&
        ((observableSlot obs (st_mem st1) p1 && slotDiffers obs (st_mem st2) p1 a1) ||
         (observableSlot obs (st_mem st2) p2 && slotDiffers obs (st_mem st1) p2 a2))
    | _, _ => false

/-- b(x): a `Store` writes an observably different atom into an observable slot, either under a
non-observable PC, or under an observable PC through a pointer that differs between the two
states. -/
def member : Input → Bool
  | .Var obs st1 st2 => highPcStoreLeak obs st1 || lowPcSplitStoreLeak obs st1 st2


end IFC.Claims.OpStore_1
