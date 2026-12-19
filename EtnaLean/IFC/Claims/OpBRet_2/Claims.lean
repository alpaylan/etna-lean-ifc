import EtnaLean.IFC.Claims.OpBRet_2.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBRet_2: the claims

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`.
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fs_refuted`, `FS.lean`), quantified by the exact footprint `unchanged`
  (`step_eq_iff_unchanged`, `fs_footprint_eq`, `fs_footprint_ne`), with `member_changed`
  (b ⊆ ¬ unchanged) and the witnesses `wCollateral_collateral`, `wBaseOnly_collateral`,
  `wIncomplete_incomplete` in `¬ unchanged ∖ b`.
-/

namespace IFC.Claims.OpBRet_2
open IFC

/-- The base table satisfies SSNI_smart on every input. -/
theorem pf_holds (x : Input) : Pf x := by
  have h : IFC.Sf.rules = default_table := rfl
  unfold Pf Etna.Holds
  rw [h]
  exact IFC.Lib.ssni_smart_correct x

/-- **FC, PROVED** (unconditionally; the hypotheses are unused). -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

end IFC.Claims.OpBRet_2
