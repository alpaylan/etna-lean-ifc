import EtnaLean.IFC.Claims.OpPGetOff_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpPGetOff_1: the claims

The mutant's `PGetOff` rule is `≪ TRUE , BOT , LabPC ≫` (the base: `Lab1` for the result label):
the offset read out of a pointer is labelled `L`, whatever the pointer's label.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r on valid inputs) and a collateral change in `¬r ∖ b`
  (`collateral_witness`: the outputs differ, P holds).
-/

namespace IFC.Claims.OpPGetOff_1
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

/-- `PGetOff 0 0` at PC `0` with label `L`, register `r0` a pointer with offset `off` labelled
`H` (into the absent frame `(0, L)`), empty memory and stack. -/
def wState (off : Int) : SState :=
  St [PGetOff 0 0] (Memory.empty Atom) (.ST []) [Atm (Vptr (Ptr (0, .L) off)) .H] (PAtm 0 .L)

/-- A member (BS is not vacuous): the hidden offsets `0` and `1`. -/
def bsWitness : Input := .Var .L (wState 0) (wState 1)

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `PGetOff 0 0` with a pointer labelled `H`. Not a member (the
offsets are equal); the buggy offset is labelled `L`, the base offset `H`. -/
def fsWitness : Input := .Var .L (wState 0) (wState 0)

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

end IFC.Claims.OpPGetOff_1
