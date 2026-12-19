import EtnaLean.IFC.Claims.OpBCall_4.FS
/-!
# IFC/OpBCall_4: the claims

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`. It is not
  vacuous (`bs_witness`).
- **FC, PROVED** (`fix_correctness`, `FC.lean`): `Pf x` for every `x`, from
  `IFC.Lib.ssni_smart_correct` (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fs_refuted`, `FS.lean`). It is quantified by the exact footprint `unchanged`
  (`step_eq_iff_unchanged`, `fs_footprint_eq`, `fs_footprint_ne`) and the factoring lemma
  `propSSNI_smart_eq_ssniOf`. On valid inputs `b ⊆ ¬ unchanged` (`member_changed`), and that
  needs Valid (`invalidMember_unchanged`). The witnesses `wCollateral_collateral`,
  `wLowPC_collateral`, `wIncomplete_incomplete` and `wIncompleteRet_incomplete` lie in
  `¬ unchanged ∖ b`.
-/

namespace IFC.Claims.OpBCall_4
open IFC Instr Value Atom Ptr_atom SState

/-- A member: both states call from the non-observable PC `H`, to different addresses (`0` and
`1`). -/
def wMember : Input :=
  .Var .L (stCall .H [])
    (St [BCall 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 1) .L, Atm (Vlab .L) .L] (PAtm 0 .H))

/-- BS is not vacuous: a valid member on which the buggy table answers `some false`. -/
theorem bs_witness :
    Valid wMember ∧ member wMember = true ∧
      propSSNI_smart IFC.Sb_OpBCall_4.rules wMember = some false := by
  unfold Valid; decide

end IFC.Claims.OpBCall_4
