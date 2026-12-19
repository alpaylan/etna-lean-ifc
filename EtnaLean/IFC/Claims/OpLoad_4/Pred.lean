import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpLoad_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpLoad_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpLoad_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpLoad_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpLoad_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpLoad_4
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/

/-- The operands a state's current instruction reads, when it is `Load r1 r2` with `r1` holding
a pointer (label `K`) to an existing cell (atom `a`) of a frame with label `C`, and `r2` an
existing register: `(r2, K, C, a)`. -/
def loadOperands (st : SState) : Option (regId × Label × Label × Atom) :=
  match SState_instr_lookup st with
  | some (.Load r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) K), some _ =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some a, some C => some (r2, K, C, a)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The integer part (code address) of a state's PC. -/
def pcIndex (st : SState) : Int :=
  match st_pc st with
  | .PAtm j _ => j

/-- Two register lists (the first at index `i`) have different lengths, or differ observably
at `obs` at some index other than `d`. -/
def regsDifferExcept (obs : Label) (d : Int) : Int → List Atom → List Atom → Bool
  | _, [], [] => false
  | i, a :: as, b :: bs =>
    (i != d && !indist_atom obs a b) || regsDifferExcept obs d (i + 1) as bs
  | _, _, _ => true

/-- The two states differ observably in something a low PC exposes: their PC addresses, the
pointer-and-frame labels `K ⊔ C` of their loads, their full stacks, their registers outside the
common destination `d`, or the atoms their loads read. -/
def exposedDifference (obs : Label) (st1 st2 : SState)
    (d1 : regId) (kc1 : Label) (a1 : Atom) (d2 : regId) (kc2 : Label) (a2 : Atom) : Bool :=
  pcIndex st1 != pcIndex st2 || kc1 != kc2 ||
    !indist_stack obs (st_stack st1) (st_stack st2) ||
    (d1 == d2 && (regsDifferExcept obs d1 0 (st_regs st1) (st_regs st2) ||
      !indist_atom obs a1 a2))

/-- b(x): `st1`'s PC is not observable at `obs`; both states execute a `Load` through a pointer
whose label `K` and frame label `C` both flow to `obs` (so the PC label `K ⊔ C` of the step is
observable, whatever the PC label was); and the states differ observably in something such a
low PC exposes. -/
def member (x : Input) : Bool :=
  match x with
  | .Var obs st1 st2 =>
    !is_low_SState st1 obs &&
    match loadOperands st1, loadOperands st2 with
    | some (d1, K1, C1, a1), some (d2, K2, C2, a2) =>
      flows (join K1 C1) obs && flows (join K2 C2) obs &&
        exposedDifference obs st1 st2 d1 (join K1 C1) a1 d2 (join K2 C2) a2
    | _, _ => false


end IFC.Claims.OpLoad_4
