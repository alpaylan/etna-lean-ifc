import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPSetOff_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPSetOff_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPSetOff_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPSetOff_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPSetOff_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPSetOff_4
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

/-- The operands of `PSetOff r1 r2 r3` have the right shape in register set `rs`: `r1` holds a
pointer, `r2` holds an integer, and `r3` names an existing register. -/
def psetoffOperandsOk (rs : regSet) (r1 r2 r3 : regId) : Bool :=
  (match registerContent rs r1 with
   | some (.Atm (.Vptr _) _) => true
   | _ => false) &&
  (match registerContent rs r2 with
   | some (.Atm (.Vint _) _) => true
   | _ => false) &&
  (registerContent rs r3).isSome

/-- The register lists `rs1`, `rs2` (whose first element has index `i`) differ observably at
`lab` somewhere other than at index `r3`: an index `≠ r3` holds atoms that are not
`indist_atom`, or the lists have different lengths. -/
def regsDifferAwayFrom (lab : Label) (r3 : Int) : Int → regSet → regSet → Bool
  | _, [], [] => false
  | i, a :: as, b :: bs => (i != r3 && !indist_atom lab a b) || regsDifferAwayFrom lab r3 (i + 1) as bs
  | _, _, _ => true

/-- The two states would be told apart by an observer at `lab` if their PCs were observable,
ignoring register `r3`: their PC addresses differ, their full stacks are not indistinguishable,
or their registers differ observably away from `r3`. -/
def distinguishableOnceLow (lab : Label) (r3 : regId) (st1 st2 : SState) : Bool :=
  let .PAtm j1 _ := st_pc st1
  let .PAtm j2 _ := st_pc st2
  j1 != j2 ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  regsDifferAwayFrom lab r3 0 (st_regs st1) (st_regs st2)

/-- b(x): both states are about to execute the same `PSetOff r1 r2 r3` with well-shaped operands,
the first state's PC is not observable at `lab`, and the two states are distinguishable at `lab`
in a part that `PSetOff` does not touch (PC address, stack, registers other than `r3`). The buggy
rule lowers the PC label to `BOT`, so this hidden difference becomes visible. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match SState_instr_lookup st1, SState_instr_lookup st2 with
    | some (.PSetOff r1 r2 r3), some i2 =>
      i2 == .PSetOff r1 r2 r3 &&
      !isLow (pc_lab (st_pc st1)) lab &&
      psetoffOperandsOk (st_regs st1) r1 r2 r3 &&
      psetoffOperandsOk (st_regs st2) r1 r2 r3 &&
      distinguishableOnceLow lab r3 st1 st2
    | _, _ => false


end IFC.Claims.OpPSetOff_4
