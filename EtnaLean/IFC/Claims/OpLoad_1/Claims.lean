import EtnaLean.IFC.Claims.OpLoad_1.BS
import EtnaLean.IFC.Claims.OpLoad_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpLoad_1: the claims

The mutant's `Load` rule is `≪ TRUE , BOT , JOIN LabPC (JOIN Lab1 Lab2) ≫` (base: result label
`Lab3`): a `Load` writes the loaded value with label `bot`, whatever the label of the cell.

- **BS** (`bug_soundness`, `BS.lean`): PROVED.
- **FC** (`fix_correctness`): PROVED, from `IFC.Lib.ssni_smart_correct`, for every input.
- **FS** (`fix_soundness_refuted`, `fix_soundness_false`, `FS.lean`): REFUTED; quantified by the
  exact footprint `changed` (`Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`);
  outside the footprint P holds (`P_of_not_changed`), and on valid inputs `member ⊆ changed`
  (`member_changed`).
-/

namespace IFC.Claims.OpLoad_1
open IFC Etna

/-! ## FC -/

theorem Sf_rules_eq_default_table : IFC.Sf.rules = default_table := rfl

/-- `Pf` holds for every input: the base table is `default_table`. -/
theorem Pf_holds (x : Input) : Pf x := by
  have h := IFC.Lib.ssni_smart_correct x
  unfold Spec.prop_SSNI_smart at h
  unfold Pf Holds
  rw [Sf_rules_eq_default_table]
  exact h

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-! ## Outside the footprint P holds -/

/-- Every failure of P (so every miss of b) lies in `changed`. -/
theorem P_of_not_changed (x : Input) (h : changed x = false) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((Sb_eq_Sf_iff x).2 h)).2 (Pf_holds x)

/-- b ⊆ ¬r on valid inputs: a valid member fails P (`bug_soundness`), and P holds outside the
footprint. -/
theorem member_changed : ∀ x, Valid x → member x = true → changed x = true := by
  intro x hv hm
  cases hc : changed x
  · exact absurd (P_of_not_changed x hc) (bug_soundness x hv hm)
  · rfl

end IFC.Claims.OpLoad_1
