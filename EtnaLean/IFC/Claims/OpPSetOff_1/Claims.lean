import EtnaLean.IFC.Claims.OpPSetOff_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpPSetOff_1: the claims

The mutant's `PSetOff` rule is `≪ TRUE , BOT , LabPC ≫` (the base: `JOIN Lab1 Lab2` for the
result label): the pointer built from r1's frame and r2's integer is labelled `L`, whatever the
operands' labels.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness` for the differing-offset disjunct, `bs_witness_wf` for the well-formedness
  disjunct at a non-observable PC).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r on valid inputs) and a collateral change in `¬r ∖ b`
  (`collateral_witness`: the outputs differ, P holds).
-/

namespace IFC.Claims.OpPSetOff_1
open IFC Etna Instr Value Atom Ptr_atom Pointer SState

/-! ## FC: fix correctness -/

/-- `Pf` holds everywhere: it is `Spec.prop_SSNI_smart` (`IFC.Sf.rules` is `default_table`). -/
theorem pf_holds (x : Input) : Pf x := by
  have h : IFC.Sf.rules = default_table := rfl
  unfold Pf Etna.Holds
  rw [h]
  exact IFC.Lib.ssni_smart_correct x

/-- **FC, PROVED** (unconditionally; the hypotheses are unused). -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

/-! ## Witnesses -/

/-- `PSetOff 0 1 0` at PC `0 @ LPC`, `r0` a pointer `Ptr fp 0 @ K1` (into a frame absent from
the empty memory), `r1` the integer `n @ K2`, empty stack. -/
def wState (LPC : Label) (fp : mframe) (K1 : Label) (n : Int) (K2 : Label) : SState :=
  St [PSetOff 0 1 0] (Memory.empty Atom) (.ST [])
    [Atm (Vptr (Ptr fp 0)) K1, Atm (Vint n) K2] (PAtm 0 LPC)

/-- A member through the first disjunct: observable PC, hidden integers `0` and `1`. -/
def bsWitness : Input := .Var .L (wState .L (0, .L) .L 0 .H) (wState .L (0, .L) .L 1 .H)

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- A member through the well-formedness disjunct: PC `M1` (hidden from `L`), and `r0` a pointer
labelled `H` into the frame `(0, H)`. The buggy result `Ptr (0, H) 0 @ L` makes that frame
reachable at `M1`. -/
def bsWitnessWF : Input := .Var .L (wState .M1 (0, .H) .H 0 .L) (wState .M1 (0, .H) .H 0 .L)

theorem bs_witness_wf : Valid bsWitnessWF ∧ member bsWitnessWF = true ∧ ¬ P bsWitnessWF := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `PSetOff 0 1 0` with a pointer labelled `H` into `(0, L)`.
Not a member (equal operands, nothing stamped high); the buggy pointer is labelled `L`, the
base pointer `H`. -/
def fsWitness : Input := .Var .L (wState .L (0, .L) .H 0 .L) (wState .L (0, .L) .H 0 .L)

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

end IFC.Claims.OpPSetOff_1
