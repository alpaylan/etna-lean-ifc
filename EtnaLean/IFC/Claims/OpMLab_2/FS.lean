import EtnaLean.IFC.Claims.OpMLab_2.Step
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpMLab_2: fix soundness (refuted) and its exact footprint

The buggy `MLab` rule gives the new PC label `L`, the base one `LabPC` (the old PC label). They
differ exactly when the PC label is not `L`, so outside members the step still changes whenever a
state runs an enabled `MLab` from a non-`L` PC (`fix_soundness_refuted`). The exact footprint
`changed` is that pure input condition (`Sb_eq_Sf_iff`), and it contains every member
(`member_changed`). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so P holds outside
`changed` (`P_of_not_changed`). `changed ∖ member` has collateral change (`collateral_witness`)
and predicate incompleteness (`incompleteness_result_witness`, `incompleteness_wf_witness`,
`incompleteness_instr_witness`).
-/

namespace IFC.Claims.OpMLab_2
open IFC Etna Instr Value Atom Pointer Ptr_atom SState StackFrame Stack

/-! ## FS: refuted -/

/-- One `L`-stamped frame with label `L` and no data. -/
def oneLFrame : memory := ⟨[(.L, [.Fr .L []])]⟩

/-- An `MLab 0 0` from PC label `M1` on register `0` = a pointer at `L` into `oneLFrame`,
observed at `L`, against itself: not a member (the two states are equal), but the buggy step
gives the PC label `L` and the base step `M1`. -/
def fsWitnessState : SState :=
  St [MLab 0 0] oneLFrame (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L] (PAtm 0 .M1)

def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The state's instruction is `MLab ra rd` with its operands present (the step is not stuck),
and the PC label is not `L`: the buggy new PC label `L` differs from the base one `LabPC`. -/
def mlabPCLabelChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.MLab ra rd) => mlabOperandsPresent st ra rd && pc_lab (st_pc st) != .L
  | _ => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => mlabPCLabelChanges st1 || mlabPCLabelChanges st2

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpMLab_2.rules st = fstep IFC.Sf.rules st ↔ mlabPCLabelChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp [mlabPCLabelChanges, hi, fstep]
  | some instr =>
    cases instr
    case MLab ra rd =>
      cases hp : mlabOperandsPresent (St im μ σ r (PAtm j LPC)) ra rd
      · rw [fstep_mlab_stuck hi hp, fstep_mlab_stuck hi hp]
        simp only [mlabPCLabelChanges, hi, hp, Bool.false_and]
      · obtain ⟨p, K, C, r', hr, hc, hu⟩ := mlabOperandsPresent_some hp
        rw [fstep_mlab_Sb hi hr hc hu, fstep_mlab_Sf hi hr hc hu]
        simp only [mlabPCLabelChanges, hi, hp, st_pc, pc_lab, Bool.true_and, Option.some.injEq,
          SState.St.injEq, Ptr_atom.PAtm.injEq, true_and, bne_eq_false_iff_eq]
        exact eq_comm
    all_goals
      simp only [mlabPCLabelChanges, hi, iff_true]
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some] <;> rfl

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → ¬ changed x = false → Sb x ≠ Sf x :=
  fun x _ h he => h ((Sb_eq_Sf_iff x).1 he)

/-- b ⊆ ¬r: a member's first state runs an enabled `MLab` from a hidden PC, and a hidden PC
label is not `L`. -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨⟨hhigh, hboth⟩, _⟩ := hm
  unfold bothAtMLab at hboth
  split at hboth
  · rename_i ra rd _ _ hi1 _
    simp only [Bool.and_eq_true] at hboth
    have hc : mlabPCLabelChanges st1 = true := by
      simp only [mlabPCLabelChanges, hi1, hboth.1.2, Bool.true_and, bne_iff_ne, ne_eq]
      intro hpc
      rw [hpc] at hhigh
      cases lab <;> simp_all [isLow, flows]
    simp [changed, hc]
  · cases hboth

/-- `propSSNI_smart` reads the table only through the steps of the two states. -/
theorem propSSNI_smart_eq_of_steps_eq {t t' : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t st1 = fstep t' st1) (h2 : fstep t st2 = fstep t' st2) :
    propSSNI_smart t (.Var lab st1 st2) = propSSNI_smart t' (.Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

/-- Factoring: P reads the input only through S, so on the same outputs P is Pf. -/
theorem P_iff_Pf_of_Sb_eq_Sf (x : Input) (h : Sb x = Sf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_eq_of_steps_eq h.1 h.2]

/-- `Pf` holds for every input: the base table is `default_table`. -/
theorem Pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

/-- Outside the footprint P holds, so every failure of P (every miss of b) is in `changed`. -/
theorem P_of_not_changed (x : Input) (h : changed x = false) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((Sb_eq_Sf_iff x).2 h)).2 (Pf_holds x)

/-- Collateral change in `changed ∖ member`: `fsWitness` changes the output, and P holds. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpMLab_2.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- Two states at `MLab 0 0` from PC label `H`, observed at `L`, that differ only in the label of
the pointer in register `0` (`L` against `M1`): nothing outside the destination differs, so b
does not fire, but the results `Vlab L @ L` and `Vlab L @ M1` differ under the lowered PC
(OUTCOME.md's gap (1)). -/
def incompletenessResultWitness : Input :=
  .Var .L (St [MLab 0 0] oneLFrame (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L] (PAtm 0 .H))
    (St [MLab 0 0] oneLFrame (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .M1] (PAtm 0 .H))

/-- Predicate incompleteness in `changed ∖ member`: P fails through the destination register. -/
theorem incompleteness_result_witness :
    Valid incompletenessResultWitness ∧ member incompletenessResultWitness = false ∧
      changed incompletenessResultWitness = true ∧
      propSSNI_smart IFC.Sb_OpMLab_2.rules incompletenessResultWitness = some false :=
  ⟨(by decide : validB incompletenessResultWitness = true), by decide, by decide, by decide⟩

/-- An `MLab 0 1` from PC label `H` with register `0` a pointer at label `L` to a frame stamped
`H`: well formed (the registers are roots only at `H`), but after the buggy step the PC is `L`,
the registers are roots at `L`, and they reach the `H`-stamped frame (OUTCOME.md's gap (2)). -/
def incompletenessWfState : SState :=
  St [MLab 0 1] ⟨[(.H, [.Fr .L []])]⟩ (ST [])
    [Atm (Vptr (Ptr (0, .H) 0)) .L, Atm (Vint 0) .L] (PAtm 0 .H)

def incompletenessWfWitness : Input := .Var .L incompletenessWfState incompletenessWfState

/-- Predicate incompleteness in `changed ∖ member`: P fails through well-formedness, not
indistinguishability. -/
theorem incompleteness_wf_witness :
    Valid incompletenessWfWitness ∧ member incompletenessWfWitness = false ∧
      changed incompletenessWfWitness = true ∧
      propSSNI_smart IFC.Sb_OpMLab_2.rules incompletenessWfWitness = some false :=
  ⟨(by decide : validB incompletenessWfWitness = true), by decide, by decide, by decide⟩

/-- Two states of the instruction memory `[MLab 0 0, MLab 0 1]` from PC label `H`, at the two
different instructions (PCs `0` and `1`): b requires the same `MLab`, but the lowered PCs `1@L`
and `2@L` differ (OUTCOME.md's gap (3)). -/
def incompletenessInstrWitness : Input :=
  .Var .L (St [MLab 0 0, MLab 0 1] oneLFrame (ST [])
      [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint 0) .L] (PAtm 0 .H))
    (St [MLab 0 0, MLab 0 1] oneLFrame (ST [])
      [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint 0) .L] (PAtm 1 .H))

/-- Predicate incompleteness in `changed ∖ member`: P fails through the PCs of the results. -/
theorem incompleteness_instr_witness :
    Valid incompletenessInstrWitness ∧ member incompletenessInstrWitness = false ∧
      changed incompletenessInstrWitness = true ∧
      propSSNI_smart IFC.Sb_OpMLab_2.rules incompletenessInstrWitness = some false :=
  ⟨(by decide : validB incompletenessInstrWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P :
    ¬ P incompletenessResultWitness ∧ ¬ P incompletenessWfWitness ∧
      ¬ P incompletenessInstrWitness :=
  ⟨fun h => h incompleteness_result_witness.2.2.2, fun h => h incompleteness_wf_witness.2.2.2,
    fun h => h incompleteness_instr_witness.2.2.2⟩

end IFC.Claims.OpMLab_2
