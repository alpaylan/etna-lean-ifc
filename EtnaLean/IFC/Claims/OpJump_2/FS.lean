import EtnaLean.IFC.Claims.OpJump_2.Step
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpJump_2: fix soundness (refuted) and its exact footprint

The buggy `Jump` rule keeps the PC label `LPC`, the base one gives `LPC ⊔ l` (`l` the label of
the target register). They differ exactly when `l` does not flow to `LPC`, so outside members the
step still changes whenever a state jumps through an integer register whose label is not below
its PC label (`fix_soundness_refuted`). The exact footprint `changed` is that pure input
condition (`Sb_eq_Sf_iff`), and it contains every member (`member_changed`). P reads the table
only through S (`P_iff_Pf_of_Sb_eq_Sf`), so P holds outside `changed` (`P_of_not_changed`).
`changed ∖ member` has collateral change (`collateral_witness`).
-/

namespace IFC.Claims.OpJump_2
open IFC Etna Instr Value Atom Ptr_atom SState

/-! ## FS: refuted -/

/-- A `Jump 0` from PC `0@L` through register `0 = 0@H`, observed at `L`, against itself: not a
member (the two targets are equal), but the buggy step gives the PC label `L` and the base step
`L ⊔ H = H`. -/
def fsWitnessState : SState :=
  St [Jump 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .H] (PAtm 0 .L)

def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The state's instruction is `Jump r` on an integer register `r` at label `l`, and `l` does not
flow to the PC label: the buggy new PC label `LPC` differs from the base one `LPC ⊔ l`. -/
def jumpPCLabelChanges (st : SState) : Bool :=
  match jumpAtom st with
  | some (_, l) => !flows l (pc_lab (st_pc st))
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => jumpPCLabelChanges st1 || jumpPCLabelChanges st2

theorem eq_join_iff_flows (pc l : Label) : pc = join pc l ↔ flows l pc = true := by
  cases pc <;> cases l <;> decide

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpJump_2.rules st = fstep IFC.Sf.rules st ↔ jumpPCLabelChanges st = false := by
  cases h : jumpAtom st with
  | none => simp [jumpPCLabelChanges, h, fstep_Sb_eq_Sf_of_jumpAtom_none h]
  | some b =>
    obtain ⟨a, l⟩ := b
    obtain ⟨ra, hi, hr⟩ := jumpAtom_eq_some h
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    rw [fstep_jump_Sb hi hr, fstep_jump_Sf hi hr]
    simp only [jumpPCLabelChanges, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, eq_join_iff_flows, Bool.not_eq_false']

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → ¬ changed x = false → Sb x ≠ Sf x :=
  fun x _ h he => h ((Sb_eq_Sf_iff x).1 he)

/-- b ⊆ ¬r: a member's first state is on the changed branch. Its PC label flows to `lab` and
its register label does not, so the register label does not flow to the PC label. -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member, secretJumpTargetsDiffer, Bool.and_eq_true] at hm
  obtain ⟨hlow, hm⟩ := hm
  split at hm
  · rename_i ra hj
    split at hm
    · rename_i a1 l1 a2 l2 h1 h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      have hflow : flows l1 (pc_lab (st_pc st1)) = false := by
        cases hf : flows l1 (pc_lab (st_pc st1))
        · rfl
        · have := IFC.Lib.flows_trans hf hlow
          simp only [isLow] at hm
          rw [hm.1] at this
          cases this
      have hc : jumpPCLabelChanges st1 = true := by
        simp only [jumpPCLabelChanges, jumpAtom, hj, h1, hflow, Bool.not_false]
      simp [changed, hc]
    · cases hm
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

/-- Outside the footprint P holds, so every failure of P is in `changed`. -/
theorem P_of_not_changed (x : Input) (h : changed x = false) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((Sb_eq_Sf_iff x).2 h)).2 (Pf_holds x)

/-- Collateral change in `changed ∖ member`: `fsWitness` changes the output, and P holds. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpJump_2.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

end IFC.Claims.OpJump_2
