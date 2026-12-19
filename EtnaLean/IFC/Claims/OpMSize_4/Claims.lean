import EtnaLean.IFC.Claims.OpMSize_4.BS
import EtnaLean.IFC.Claims.OpMSize_4.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpMSize_4: the claims

The mutant's `MSize` rule is `≪ TRUE , Lab2 , Lab1 ≫` (base: new PC label `JOIN LabPC Lab1`):
an `MSize` sets the new PC label to the pointer's label `K`, dropping the current PC label.

- **BS** (`bug_soundness`, `BS.lean`): PROVED.
- **FC** (`fix_correctness`): PROVED, from `IFC.Lib.ssni_smart_correct`, for every input.
- **FS** (`fix_soundness_refuted`, `fix_soundness_false`, `FS.lean`): REFUTED; quantified by the
  exact footprint `changed` (`Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`), with
  `member ⊆ changed` (`member_changed`); outside the footprint P holds (`P_of_not_changed`).
-/

namespace IFC.Claims.OpMSize_4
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

end IFC.Claims.OpMSize_4
