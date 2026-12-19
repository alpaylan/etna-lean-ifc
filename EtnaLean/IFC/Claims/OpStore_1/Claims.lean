import EtnaLean.IFC.Claims.OpStore_1.BS
import EtnaLean.IFC.Claims.OpStore_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpStore_1: the claims

- **BS** (PROVED): `bug_soundness` (`BS.lean`).
- **FC** (PROVED, unconditional): `fix_correctness`, from `IFC.Lib.ssni_smart_correct`.
- **FS** (REFUTED): `fix_soundness_refuted` (`FS.lean`); quantified by the exact footprint
  `storeFootprint` (`fix_soundness_footprint`), with b inside its complement
  (`member_not_footprint`), and b incomplete (`member_incomplete`).
-/

namespace IFC.Claims.OpStore_1
open IFC Etna IFC.Lib

theorem Sf_rules_eq_default_table : Sf.rules = default_table := rfl

/-- P under the base table holds on every input. -/
theorem Pf_holds (x : Input) : Pf x := by
  have h := ssni_smart_correct x
  unfold Spec.prop_SSNI_smart at h
  unfold Pf Holds
  rw [Sf_rules_eq_default_table]
  exact h

/-- **Fix correctness.** -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-- b lies inside the complement of the footprint: on a valid member, P fails under the buggy
table (BS) and holds under the base table (FC), and P reads the input only through S. -/
theorem member_not_footprint : ∀ x, Valid x → member x = true → storeFootprint x = false := by
  intro x hv hm
  cases hr : storeFootprint x with
  | false => rfl
  | true =>
    exact absurd ((P_iff_Pf_of_step_eq (stepSb_eq_of_footprint x hr)).2 (Pf_holds x))
      (bug_soundness x hv hm)

end IFC.Claims.OpStore_1
