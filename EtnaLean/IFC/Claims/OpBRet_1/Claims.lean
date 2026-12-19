import EtnaLean.IFC.Claims.OpBRet_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBRet_1: the claims

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  with st1's PC observable or not (`bs_witness_low`, `bs_witness_high`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fs_refuted`, `FS.lean`), quantified by the exact footprint `unchanged`
  (`step_eq_iff_unchanged`, `fs_footprint_eq`, `fs_footprint_ne`), with the direction of the
  change (`sf_refines_sb`, `fstep_Sb_of_Sf`), `member_changed` (b ⊆ ¬ unchanged on valid
  inputs), the factoring `P_iff_Pf_of_Sb_eq_Sf` / `P_of_unchanged`, and the witnesses
  `wCollateral_collateral`, `wIncomplete_incomplete` in `¬ unchanged ∖ b`.
-/

namespace IFC.Claims.OpBRet_1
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

/-! ## Factoring: P reads the table only through S -/

theorem propSSNI_smart_eq_of_steps_eq {t t' : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t st1 = fstep t' st1) (h2 : fstep t st2 = fstep t' st2) :
    propSSNI_smart t (.Var lab st1 st2) = propSSNI_smart t' (.Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

/-- On the same outputs, P is Pf. -/
theorem P_iff_Pf_of_Sb_eq_Sf (x : Input) (h : Sb x = Sf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_eq_of_steps_eq h.1 h.2]

/-- Outside the footprint P holds, so every failure of P lies in `¬ unchanged`. -/
theorem P_of_unchanged (x : Input) (h : unchanged x = true) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((step_eq_iff_unchanged x).2 h)).2 (pf_holds x)

/-! ## BS is not vacuous -/

/-- A `BRet` to the observable frame `SF (PAtm 0 L) [0@L] 0 L` from PC `pc`, the result register
holding `n` at `R`. -/
def stRet (pc R : Label) (n : Int) : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vint n) R] (PAtm 0 pc)

/-- A member with st1's PC observable: the result register is secret (`H`) and holds `0` vs `1`. -/
def wMemberLow : Input := .Var .L (stRet .L .H 0) (stRet .L .H 1)

theorem bs_witness_low :
    Valid wMemberLow ∧ member wMemberLow = true ∧
      propSSNI_smart IFC.Sb_OpBRet_1.rules wMemberLow = some false := by
  unfold Valid; decide

/-- A member with st1's PC secret: the result register is observable (`L`) and holds `0` vs `1`. -/
def wMemberHigh : Input := .Var .L (stRet .H .L 0) (stRet .H .L 1)

theorem bs_witness_high :
    Valid wMemberHigh ∧ member wMemberHigh = true ∧
      propSSNI_smart IFC.Sb_OpBRet_1.rules wMemberHigh = some false := by
  unfold Valid; decide

end IFC.Claims.OpBRet_1
