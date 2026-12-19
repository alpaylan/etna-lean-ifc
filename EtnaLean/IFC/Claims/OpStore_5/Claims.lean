import EtnaLean.IFC.Claims.OpStore_5.BS
import EtnaLean.IFC.Claims.OpStore_5.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpStore_5: the claims

- **BS** (PROVED): `bug_soundness` (`BS.lean`).
- **FC** (PROVED, unconditional): `fix_correctness`, from `IFC.Lib.ssni_smart_correct`.
- **FS** (REFUTED): `fix_soundness_refuted` (`FS.lean`); quantified by the exact footprint
  `storeFootprint` (`fix_soundness_footprint`), with b inside its complement
  (`member_not_footprint`), and b incomplete (`member_incomplete`).
-/

namespace IFC.Claims.OpStore_5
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

end IFC.Claims.OpStore_5
