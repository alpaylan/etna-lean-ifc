import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_11
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_11: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_11/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_11.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_11
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_11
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

/-- The state's current instruction is `BRet`. -/
def atBRet (st : SState) : Bool :=
  SState_instr_lookup st == some .BRet

/-- The top stack frame of the state, if any. -/
def topFrame (st : SState) : Option StackFrame :=
  (unStack (st_stack st)).head?

/-- The state can return: its top frame's result register `r` holds an atom in the current
registers and is an index of the frame's saved registers, and the label of that atom joined with
the PC label flows to the frame's result label joined with its return-address label. -/
def canReturn (st : SState) : Bool :=
  match topFrame st with
  | some (.SF ret saved r b) =>
    match registerContent (st_regs st) r, registerContent saved r with
    | some a, some _ =>
      flows (join (atom_lab a) (pc_lab (st_pc st))) (join b (pc_lab ret))
    | _, _ => false
  | none => false

/-- The top stack frame's return address is not observable at `lab`. -/
def highReturn (lab : Label) (st : SState) : Bool :=
  match topFrame st with
  | some (.SF ret _ _ _) => !isLow (pc_lab ret) lab
  | none => false

/-- Some index `i` that is neither result register `r1` nor `r2` holds atoms that `lab` can
tell apart in the saved registers `rs1` and `rs2` (from index `i` on). -/
def savedDiffer (lab : Label) (r1 r2 : regId) : Int → regSet → regSet → Bool
  | i, a1 :: rs1, a2 :: rs2 =>
    (i != r1 && i != r2 && !indist_atom lab a1 a2) || savedDiffer lab r1 r2 (i + 1) rs1 rs2
  | _, _, _ => false

/-- The two stacks are observably different at `lab` away from the result registers: the top
frames' return addresses differ, or their saved register sets have different lengths, or they
hold distinguishable atoms at an index that is neither frame's result register, or the frames
below the top frames are distinguishable. -/
def framesDiffer (lab : Label) (st1 st2 : SState) : Bool :=
  match unStack (st_stack st1), unStack (st_stack st2) with
  | .SF (.PAtm j1 _) rs1 r1 _ :: below1, .SF (.PAtm j2 _) rs2 r2 _ :: below2 =>
    j1 != j2 || rs1.length != rs2.length || savedDiffer lab r1 r2 0 rs1 rs2 ||
      !indist_stack lab (.ST below1) (.ST below2)
  | _, _ => false

/-- b(x): both states are about to `BRet` and can, the first state returns to an address
that is not observable, and the two frames they return to are observably different away from
the result registers. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    atBRet st1 && atBRet st2 && canReturn st1 && canReturn st2 &&
      highReturn lab st1 && framesDiffer lab st1 st2


end IFC.Claims.OpBRet_11
