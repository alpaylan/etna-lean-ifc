import EtnaLean.IFC.Claims.OpBCall_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBCall_1: the claims

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  in either disjunct of b (`bs_witness_high`, `bs_witness_low`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fs_refuted`, `FS.lean`), quantified by the exact footprint `unchanged`
  (`step_eq_iff_unchanged`, `fs_footprint_eq`, `fs_footprint_ne`), with `member_changed`
  (b ⊆ ¬ unchanged on valid inputs) and the witnesses `wCollateral_collateral`,
  `wIncomplete_incomplete` in `¬ unchanged ∖ b`.
-/

namespace IFC.Claims.OpBCall_1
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

/-- A member by disjunct (a): the same call from the non-observable PC `H`, observer `L`. -/
def wMemberHigh : Input := .Var .L (stCall .H .L []) (stCall .H .L [])

theorem bs_witness_high :
    Valid wMemberHigh ∧ member wMemberHigh = true ∧
      propSSNI_smart IFC.Sb_OpBCall_1.rules wMemberHigh = some false := by
  unfold Valid; decide

/-- A member by disjunct (b): observer `L`, PC `L`, label register labelled `H` holding `L` in
st1 and `H` in st2. -/
def wMemberLow : Input :=
  .Var .L (stCall .L .H [])
    (St [BCall 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .L, Atm (Vlab .H) .H] (PAtm 0 .L))

theorem bs_witness_low :
    Valid wMemberLow ∧ member wMemberLow = true ∧
      propSSNI_smart IFC.Sb_OpBCall_1.rules wMemberLow = some false := by
  unfold Valid; decide

end IFC.Claims.OpBCall_1
