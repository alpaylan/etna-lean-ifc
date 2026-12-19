import EtnaLean.IFC.Claims.OpBRet_11.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBRet_11: the claims

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fs_refuted`, `FS.lean`), quantified by the exact footprint `unchanged`
  (`step_eq_iff_unchanged`, `fs_footprint_eq`, `fs_footprint_ne`), with `member_changed`
  (b ⊆ ¬ unchanged), the factoring lemma `P_iff_Pf_of_Sb_eq_Sf` (so P holds outside the
  footprint, `P_of_unchanged`) and the witnesses `wCollateral_collateral`,
  `wIncomplete_incomplete` in `¬ unchanged ∖ b`.
-/

namespace IFC.Claims.OpBRet_11
open IFC Instr Value Atom Ptr_atom StackFrame Stack SState

/-- The base table satisfies SSNI_smart on every input. -/
theorem pf_holds (x : Input) : Pf x := by
  have h : IFC.Sf.rules = default_table := rfl
  unfold Pf Etna.Holds
  rw [h]
  exact IFC.Lib.ssni_smart_correct x

/-- **FC, PROVED** (unconditionally; the hypotheses are unused). -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

/-- Outside the footprint P holds, so every failure of P (every miss of b) is in `¬ unchanged`. -/
theorem P_of_unchanged (x : Input) (h : unchanged x = true) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((step_eq_iff_unchanged x).2 h)).2 (pf_holds x)

/-- BS is not vacuous: at observer `L`, two states at PC `0 @ H` returning to `0 @ H` and
`1 @ H` (saved registers `[0 @ L]`, result register `0`): valid, in b (the return addresses
differ), and `propSSNI_smart` answers `some false`. -/
def bsWitness : Input :=
  .Var .L
    (St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .H) [Atm (Vint 0) .L] 0 .L])
      [Atm (Vint 0) .L] (PAtm 0 .H))
    (St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 1 .H) [Atm (Vint 0) .L] 0 .L])
      [Atm (Vint 0) .L] (PAtm 0 .H))

theorem bs_witness :
    Valid bsWitness ∧ member bsWitness = true ∧
      propSSNI_smart IFC.Sb_OpBRet_11.rules bsWitness = some false := by
  unfold Valid; decide

end IFC.Claims.OpBRet_11
