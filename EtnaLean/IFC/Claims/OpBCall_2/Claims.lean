import EtnaLean.IFC.Claims.OpBCall_2.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBCall_2: the claims

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fs_refuted`, `FS.lean`), quantified by the exact footprint `unchanged`
  (`step_eq_iff_unchanged`, `fs_footprint_eq`, `fs_footprint_ne`), with `member_changed`
  (b ⊆ ¬ unchanged) and the witnesses `wCollateral_collateral`, `wLowPC_collateral`,
  `wIncomplete_incomplete`, `wIncompleteLow_incomplete` in `¬ unchanged ∖ b`.
-/

namespace IFC.Claims.OpBCall_2
open IFC Instr Value Atom Ptr_atom SState

/-- The base table satisfies SSNI_smart on every input. -/
theorem pf_holds (x : Input) : Pf x := by
  have h : IFC.Sf.rules = default_table := rfl
  unfold Pf Etna.Holds
  rw [h]
  exact IFC.Lib.ssni_smart_correct x

/-- **FC, PROVED** (unconditionally; the hypotheses are unused). -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

/-- A member: observer `L`, a call at the non-observable PC `H` with the observable argument
label `L`, the same in both states. -/
def wMember : Input :=
  .Var .L (stCall (Memory.empty Atom) .H .L []) (stCall (Memory.empty Atom) .H .L [])

/-- BS is not vacuous: a valid member on which the buggy table answers `some false`. -/
theorem bs_witness :
    Valid wMember ∧ member wMember = true ∧
      propSSNI_smart IFC.Sb_OpBCall_2.rules wMember = some false := by
  unfold Valid; decide

end IFC.Claims.OpBCall_2
