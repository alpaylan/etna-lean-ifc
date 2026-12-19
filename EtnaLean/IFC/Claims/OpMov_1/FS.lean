import EtnaLean.IFC.Claims.OpMov_1.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpMov_1: fix soundness

- FS as stated is REFUTED (`fix_soundness_refuted`): a `Mov` of a secret at an observable PC,
  the state against itself, is not a member (nothing differs), but the buggy step writes the
  value with label `L` and the base step with the source label `H`.
- Quantified by an exact footprint, a pure input condition: `changed x` (some state is at an
  enabled `Mov` whose source label is not `L`, `movChanges`). `Sb x = Sf x ↔ changed x = false`
  (`Sb_eq_Sf_iff`, no `Valid` needed). b ⊆ changed on valid inputs (`member_changed`). P reads
  the table only through S (`P_iff_Pf_of_Sb_eq_Sf`). `changed ∖ member` has collateral change
  (`collateral_witness`).
-/

namespace IFC.Claims.OpMov_1
open IFC Etna Instr Value Atom Pointer Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `Mov 0 0` from PC label `L` with register `0 = 0@H`, empty memory and stack: the buggy step
writes `0@L`, the base step `0@H`. -/
def fsWitnessState : SState :=
  St [Mov 0 0] ⟨[]⟩ (ST []) [Atm (Vint 0) .H] (PAtm 0 .L)

/-- Observer `L`, the state against itself: not a member (the secret values are equal). -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-! ## FS quantified: the exact footprint -/

/-- The footprint's complement (¬r): some state of the input is on the changed branch
(`movChanges`, `Step.lean`). -/
def changed : Input → Bool
  | .Var _ st1 st2 => movChanges st1 || movChanges st2

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → changed x = true → Sb x ≠ Sf x :=
  fun x _ h he => by rw [(Sb_eq_Sf_iff x).1 he] at h; cases h

/-- FS restricted to the footprint. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → member x = false → changed x = false → Sb x = Sf x :=
  fun x hv _ h => fs_footprint_same x hv h

theorem movChanges_of_label {st : SState} {r1 r2 : regId} {v : Value} {k : Label}
    (hm : movRegs st = some (r1, r2)) (hr : registerContent (st_regs st) r1 = some (Atm v k))
    (hk : k ≠ .L) : movChanges st = true := by
  simp [movChanges, hm, hr, hk]

theorem ne_L_of_not_flows {k l : Label} (h : flows k l = false) : k ≠ .L := by
  rintro rfl; rw [Lib.flows_L] at h; cases h

/-- b ⊆ ¬r on valid inputs: a member's source label is not `L` (it does not flow to `lab`, or
to `l`). In disjunct (b) on the second state, that state is at the same `Mov`
(`movRegs_of_indist_low`). -/
theorem member_changed : ∀ x, Valid x → member x = true → changed x = true := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm
  obtain ⟨r1, r2, hm1, hcase⟩ := member_spec hm
  simp only [changed, Bool.or_eq_true]
  rcases hcase with h | h | ⟨hl, h⟩
  · obtain ⟨v1, k, -, -, -, h1, -, hk, -⟩ := secretSourceDiffers_spec h
    exact Or.inl (movChanges_of_label hm1 h1 (ne_L_of_not_flows hk))
  · obtain ⟨fp, i, k, l, f, hr, -, hk, -⟩ := hiddenPointerToHighStamp_spec h
    exact Or.inl (movChanges_of_label hm1 hr (ne_L_of_not_flows hk))
  · have hind : indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
        (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) = true := by
      simp only [Valid, validB, Bool.and_eq_true] at hv; exact hv.1.1
    have hm2 := movRegs_of_indist_low hind hl hm1
    obtain ⟨fp, i, k, l, f, hr, -, hk, -⟩ := hiddenPointerToHighStamp_spec h
    exact Or.inr (movChanges_of_label hm2 hr (ne_L_of_not_flows hk))

/-! ## Factoring: P reads the table only through S -/

theorem propSSNI_smart_eq_of_steps_eq {t t' : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t st1 = fstep t' st1) (h2 : fstep t st2 = fstep t' st2) :
    propSSNI_smart t (.Var lab st1 st2) = propSSNI_smart t' (.Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

theorem P_iff_Pf_of_Sb_eq_Sf (x : Input) (h : Sb x = Sf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_eq_of_steps_eq h.1 h.2]

/-! ## Inside `changed ∖ member` -/

/-- Collateral change: `fsWitness` changes the output, and P holds there (both results are
equal). -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpMov_1.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

end IFC.Claims.OpMov_1
