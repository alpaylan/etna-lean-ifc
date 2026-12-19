import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_4
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/

/-- The observer sees the slot that pointer `p` designates in memory `m`: the block's stamp, the
frame label and the label of the atom currently stored there all flow to `lab`, and the write
context `ctx` flows to that atom's label (the write is not a sensitive upgrade). -/
def observableSlotBelow (lab ctx : Label) (m : memory) (p : Pointer) : Bool :=
  match load m p, mlab m p with
  | some (.Atm _ lOld), some lf =>
    flows (Memory.stamp p.1) lab && flows lf lab && flows lOld lab && flows ctx lOld
  | _, _ => false

/-- The register `r` holds different values in the two register sets. -/
def regValuesDiffer (rs1 rs2 : regSet) (r : regId) : Bool :=
  match registerContent rs1 r, registerContent rs2 r with
  | some (.Atm v1 _), some (.Atm v2 _) => v1 != v2
  | _, _ => false

/-- `st1` is at an observable PC on `Write r1 r2`, `r1` holds a pointer with an observable label
into a slot the observer sees (and whose label is above the write context `pc ⊔ lp`), and the
value register `r2` differs between `st1` and `st2` (so its label is secret). -/
def lowWriteOfSecret (lab : Label) (st1 st2 : SState) : Bool :=
  match SState_instr_lookup st1 with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st1) r1 with
    | some (.Atm (.Vptr p) lp) =>
      let pc := pc_lab (st_pc st1)
      flows pc lab && flows lp lab &&
        observableSlotBelow lab (join pc lp) (st_mem st1) p &&
        regValuesDiffer (st_regs st1) (st_regs st2) r2
    | _ => false
  | _ => false

/-- b(x): an observable write of a secret value that differs between the two runs into an
observable slot whose label is above the write context. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 => lowWriteOfSecret lab st1 st2


end IFC.Claims.OpWrite_4
