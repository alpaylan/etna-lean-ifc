import EtnaLean.IFC.Claims.OpBNZ_1.Step
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBNZ_1: fix soundness (refuted) and its exact footprint

The buggy `BNZ` rule gives the new PC label `L`, the base one `K ⊔ LPC` (condition label joined
with the old PC label). They differ exactly when `K ≠ L` or `LPC ≠ L`, so outside members the
step still changes whenever a state runs a `BNZ` on an integer from a non-`L` PC or on a
non-`L` condition (`fix_soundness_refuted`). The exact footprint `changed` is that pure input
condition (`Sb_eq_Sf_iff`), and it contains every member (`member_changed`). P reads the table only
through S (`P_iff_Pf_of_Sb_eq_Sf`), so P holds outside `changed` (`P_of_not_changed`).
`changed ∖ member` has collateral change (`collateral_witness`) and predicate incompleteness
(`incompleteness_wf_witness`, `incompleteness_target_witness`).
-/

namespace IFC.Claims.OpBNZ_1
open IFC Etna Instr Value Atom Pointer Ptr_atom SState StackFrame Stack

/-! ## FS: refuted -/

/-- A `BNZ 1 0` from PC label `M1` on register `0 = 0@L`, observed at `L`, against itself: not a
member (the two states are equal), but the buggy step gives the PC label `L` and the base step
`L ⊔ M1 = M1`. -/
def fsWitnessState : SState :=
  St [BNZ 1 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .L] (PAtm 0 .M1)

def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The state's instruction is `BNZ n r` on an integer register `r` at label `K`, and `K` or the
PC label is not `L`: the buggy new PC label `L` differs from the base one `K ⊔ LPC`. -/
def bnzPCLabelChanges (st : SState) : Bool :=
  match bnzOnInt st with
  | some (_, _, k) => k != .L || pc_lab (st_pc st) != .L
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => bnzPCLabelChanges st1 || bnzPCLabelChanges st2

theorem L_eq_join_iff (a b : Label) : Label.L = join a b ↔ a = .L ∧ b = .L := by
  cases a <;> cases b <;> decide

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpBNZ_1.rules st = fstep IFC.Sf.rules st ↔ bnzPCLabelChanges st = false := by
  cases h : bnzOnInt st with
  | none => simp [bnzPCLabelChanges, h, fstep_Sb_eq_Sf_of_bnzOnInt_none h]
  | some b =>
    obtain ⟨n, m, k⟩ := b
    obtain ⟨rc, hi, hr⟩ := bnzOnInt_eq_some h
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    rw [fstep_bnz_Sb hi hr, fstep_bnz_Sf hi hr]
    simp only [bnzPCLabelChanges, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, L_eq_join_iff, Bool.or_eq_false_iff, bne_eq_false_iff_eq]

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → ¬ changed x = false → Sb x ≠ Sf x :=
  fun x _ h he => h ((Sb_eq_Sf_iff x).1 he)

/-- b ⊆ ¬r: a member's first state is on the changed branch. In case (A) its condition label is
hidden, so it is not `L`; in case (B) its PC label is hidden, so it is not `L`. -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member] at hm
  split at hm
  · rename_i n m1 k _ _ _ h1 _
    have hc : bnzPCLabelChanges st1 = true := by
      simp only [bnzPCLabelChanges, h1, Bool.or_eq_true, bne_iff_ne, ne_eq]
      split at hm
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
        left; rintro rfl; cases lab <;> simp_all [isLow, flows]
      · right; intro hpc
        simp only [is_low_SState, hpc] at *
        cases lab <;> simp_all [isLow, flows]
    simp [changed, hc]
  · cases hm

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
      propSSNI_smart IFC.Sb_OpBNZ_1.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- A `BNZ 1 0` from PC label `H` with register `1` a pointer at label `L` to a frame stamped
`H`: well formed (the registers are roots only at `H`), but after the buggy step the PC is `L`,
the registers are roots at `L`, and they reach the `H`-stamped frame (OUTCOME.md's gap (1)). -/
def incompletenessWfState : SState :=
  St [BNZ 1 0] ⟨[(.H, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST [])
    [Atm (Vint 0) .L, Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

def incompletenessWfWitness : Input := .Var .L incompletenessWfState incompletenessWfState

/-- Predicate incompleteness in `changed ∖ member`: P fails through well-formedness, not
indistinguishability, and b does not cover it. -/
theorem incompleteness_wf_witness :
    Valid incompletenessWfWitness ∧ member incompletenessWfWitness = false ∧
      changed incompletenessWfWitness = true ∧
      propSSNI_smart IFC.Sb_OpBNZ_1.rules incompletenessWfWitness = some false :=
  ⟨(by decide : validB incompletenessWfWitness = true), by decide, by decide, by decide⟩

/-- Two states at `BNZ 2 0` from PC label `H` whose condition registers `0@H` and `1@H` agree at
`L` (hidden labels): the registers and stacks are indistinguishable, so b's case (B) does not
fire, but the targets `1` and `2` differ under the lowered PC (OUTCOME.md's gap (2)). -/
def incompletenessTargetWitness : Input :=
  .Var .L (St [BNZ 2 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .H] (PAtm 0 .H))
    (St [BNZ 2 0] (Memory.empty Atom) (ST []) [Atm (Vint 1) .H] (PAtm 0 .H))

/-- Predicate incompleteness in `changed ∖ member`: P fails through the PCs of the results. -/
theorem incompleteness_target_witness :
    Valid incompletenessTargetWitness ∧ member incompletenessTargetWitness = false ∧
      changed incompletenessTargetWitness = true ∧
      propSSNI_smart IFC.Sb_OpBNZ_1.rules incompletenessTargetWitness = some false :=
  ⟨(by decide : validB incompletenessTargetWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P : ¬ P incompletenessWfWitness ∧ ¬ P incompletenessTargetWitness :=
  ⟨fun h => h incompleteness_wf_witness.2.2.2, fun h => h incompleteness_target_witness.2.2.2⟩

end IFC.Claims.OpBNZ_1
