import EtnaLean.IFC.Claims.OpBRet_5.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBRet_5: the claims

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  in each of b's ways and `propSSNI_smart`'s three branches (`bs_witness_leak`,
  `bs_witness_exposure_low`, `bs_witness_exposure_return`, `bs_witness_exposure_stay`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fs_refuted`, `FS.lean`), quantified by the exact footprint `unchanged`
  (`step_eq_iff_unchanged`, `fs_footprint_eq`, `fs_footprint_ne`), with `member_changed`
  (b ⊆ ¬ unchanged), the factoring `P_iff_Pf_of_Sb_eq_Sf` / `P_of_unchanged`, and the collateral
  witnesses `wCollateral_collateral`, `wBaseOnly_collateral` in `¬ unchanged ∖ b`.
-/

namespace IFC.Claims.OpBRet_5
open IFC Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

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

/-- A `BRet` from PC `pc` to the frame `SF (PAtm 0 ret) [0@L] 0 B`, the result register holding
`a`; empty memory. -/
def stRet (pc ret B : Label) (a : Atom) : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 ret) [Atm (Vint 0) .L] 0 B]) [a] (PAtm 0 pc)

/-- (a), the leak: PC, return address and `B` at `L`, the result register secret (`H`), `0` vs
`1`. -/
def wLeak : Input := .Var .L (stRet .L .L .L (Atm (Vint 0) .H)) (stRet .L .L .L (Atm (Vint 1) .H))

theorem bs_witness_leak :
    Valid wLeak ∧ member wLeak = true ∧ propSSNI_smart IFC.Sb_OpBRet_5.rules wLeak = some false := by
  unfold Valid; decide

/-- A pointer, labelled `H`, to the block `(0, H)` (stamped `H`). -/
def ptrH : Atom := Atm (Vptr (Ptr (0, .H) 0)) .H

/-- (b), exposure at an observable PC: the secret pointer is returned at `L`. -/
def wExposureLow : Input := .Var .L (stRet .L .L .L ptrH) (stRet .L .L .L ptrH)

theorem bs_witness_exposure_low :
    Valid wExposureLow ∧ member wExposureLow = true ∧
      propSSNI_smart IFC.Sb_OpBRet_5.rules wExposureLow = some false := by
  unfold Valid; decide

/-- (b), exposure from the unobservable PC `M1` returning to the observable `L`: the pointer is
returned at `B = M1`, where it reaches a frame stamped `H`. -/
def wExposureReturn : Input := .Var .L (stRet .M1 .L .M1 ptrH) (stRet .M1 .L .M1 ptrH)

theorem bs_witness_exposure_return :
    Valid wExposureReturn ∧ member wExposureReturn = true ∧
      propSSNI_smart IFC.Sb_OpBRet_5.rules wExposureReturn = some false := by
  unfold Valid; decide

/-- (b), exposure while the PC stays unobservable (`M1` to `M1`). -/
def wExposureStay : Input := .Var .L (stRet .M1 .M1 .M1 ptrH) (stRet .M1 .M1 .M1 ptrH)

theorem bs_witness_exposure_stay :
    Valid wExposureStay ∧ member wExposureStay = true ∧
      propSSNI_smart IFC.Sb_OpBRet_5.rules wExposureStay = some false := by
  unfold Valid; decide

end IFC.Claims.OpBRet_5
