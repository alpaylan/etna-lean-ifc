import EtnaLean.IFC.Claims.OpBNZ_2.Step
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBNZ_2: bug soundness, fix correctness, fix soundness

- BS (`bug_soundness`, PROVED): on a valid member, the buggy `BNZ` drops the PC label of both
  states to the observable condition labels `k1`, `k2`, so `propSSNI_smart` takes its high→low
  branch and compares the stepped states under an observable PC, where `hiddenPartsDiffer` names
  a failing conjunct of `indist` (registers, stacks, or the PC atoms through `k1 ≠ k2`).
- FC (`fix_correctness`, PROVED): `IFC.Lib.ssni_smart_correct`, for every input.
- FS (`fix_soundness_refuted`, REFUTED), quantified by an exact footprint (`changed`: some state's
  instruction is `BNZ n r` on an integer register whose label `k` the PC label does not flow to),
  a pure input condition (`fs_footprint_same`, `fs_footprint_changed`), with `member ⊆ changed`
  (`member_changed`). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so outside the
  footprint P holds (`P_of_not_changed`). Inside `changed ∖ member` there is collateral change
  (`collateral_witness`: S changes, P holds) and predicate incompleteness
  (`incompleteness_pc_witness`: the two new PC indices differ; `incompleteness_wf_witness`: the
  stepped state is not well formed).
-/

namespace IFC.Claims.OpBNZ_2
open IFC Etna Instr Value Atom Pointer Ptr_atom SState StackFrame Stack

/-! ## BS -/

/-- `lowBnzConds` names the two observable condition labels. -/
theorem lowBnzConds_eq_some {lab : Label} {st1 st2 : SState} {k1 k2 : Label}
    (h : lowBnzConds lab st1 st2 = some (k1, k2)) :
    bnzCondLabel st1 = some k1 ∧ bnzCondLabel st2 = some k2 ∧
      flows k1 lab = true ∧ flows k2 lab = true := by
  unfold lowBnzConds at h
  split at h
  · rename_i k1' k2' h1 h2
    split at h
    · rename_i hl
      cases h
      simp only [isLow, Bool.and_eq_true] at hl
      exact ⟨h1, h2, hl.1, hl.2⟩
    · cases h
  · cases h

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  obtain ⟨im1, μ1, σ1, r1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, r2, ⟨j2, LPC2⟩⟩ := st2
  simp only [member, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hhigh, hm⟩ := hm
  split at hm
  · rename_i k1 k2 hl
    obtain ⟨h1, h2, hl1, hl2⟩ := lowBnzConds_eq_some hl
    obtain ⟨n1, rc1, m1, hi1, hr1⟩ := bnzCondLabel_eq_some h1
    obtain ⟨n2, rc2, m2, hi2, hr2⟩ := bnzCondLabel_eq_some h2
    simp only [st_regs] at hr1 hr2
    simp only [is_low_SState, st_pc, pc_lab, isLow] at hhigh
    have hdiff : ∀ p1 p2 : Int,
        (PAtm p1 k1 == PAtm p2 k2 && indist_stack lab σ1 σ2 &&
          indist_list indist_atom lab r1 r2) = false := by
      intro p1 p2
      simp only [hiddenPartsDiffer, st_stack, st_regs] at hm
      cases hs : indist_stack lab σ1 σ2 <;> cases hr : indist_list indist_atom lab r1 r2 <;>
        simp_all
    have hind : ∀ p1 p2 : Int,
        indist lab (St im1 μ1 σ1 r1 (PAtm p1 k1)) (St im2 μ2 σ2 r2 (PAtm p2 k2)) = false := by
      intro p1 p2
      simp only [indist, st_imem, st_mem, st_pc, pc_lab, st_stack, st_regs, isLow, hl1,
        Bool.true_or, ite_true, hdiff, Bool.and_false]
    have hv' : (indist lab (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) (St im2 μ2 σ2 r2 (PAtm j2 LPC2)) &&
        well_formed (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) &&
        well_formed (St im2 μ2 σ2 r2 (PAtm j2 LPC2))) = true := hv
    apply hP
    simp only [propSSNI_smart, hv', ite_true]
    simp only [fstep_bnz_Sb hi1 hr1, fstep_bnz_Sb hi2 hr2, is_low_SState, st_pc, pc_lab, isLow,
      hhigh, hl1, hl2, hind, Bool.false_and, ite_true, Bool.false_eq_true, ite_false]
  · cases hm

/-! ## FC -/

/-- `Pf` holds for every input: the base table is `default_table`. -/
theorem Pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-! ## FS: refuted -/

/-- A `BNZ 1 0` from PC label `H` on register `0 = 0@L`, observed at `L`, against itself: not a
member (the two states are equal), but the buggy step lowers the PC label to `L` and the base
step keeps it at `H`. -/
def fsWitnessState : SState :=
  St [BNZ 1 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .L] (PAtm 0 .H)

def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The state's instruction is `BNZ n r`, register `r` holds an integer at label `k`, and the PC
label does not flow to `k`: the buggy new PC label `k` differs from the base one `k ⊔ LPC`. -/
def bnzLowersPC (st : SState) : Bool :=
  match bnzCondLabel st with
  | some k => !flows (pc_lab (st_pc st)) k
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => bnzLowersPC st1 || bnzLowersPC st2

theorem join_eq_left_iff (a b : Label) : join a b = a ↔ flows b a = true := by
  cases a <;> cases b <;> decide

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpBNZ_2.rules st = fstep IFC.Sf.rules st ↔ bnzLowersPC st = false := by
  cases h : bnzCondLabel st with
  | none => simp [bnzLowersPC, h, fstep_Sb_eq_Sf_of_bnzCondLabel_none h]
  | some k =>
    obtain ⟨n, rc, m, hi, hr⟩ := bnzCondLabel_eq_some h
    obtain ⟨im, μ, σ, r, ⟨pj, LPC⟩⟩ := st
    rw [fstep_bnz_Sb hi hr, fstep_bnz_Sf hi hr]
    simp only [bnzLowersPC, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, Bool.not_eq_false']
    rw [eq_comm, join_eq_left_iff]

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → ¬ changed x = false → Sb x ≠ Sf x :=
  fun x _ h he => h ((Sb_eq_Sf_iff x).1 he)

/-- b ⊆ ¬r: a member's first state is on the changed branch (its hidden PC label cannot flow to
the observable condition label). -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hhigh, hm⟩ := hm
  split at hm
  · rename_i k1 k2 hl
    obtain ⟨h1, _, hl1, _⟩ := lowBnzConds_eq_some hl
    simp only [is_low_SState, isLow] at hhigh
    have : flows (pc_lab (st_pc st1)) k1 = false := by
      cases hf : flows (pc_lab (st_pc st1)) k1
      · rfl
      · rw [IFC.Lib.flows_trans hf hl1] at hhigh; cases hhigh
    simp [changed, bnzLowersPC, h1, this]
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

/-- Outside the footprint P holds, so every failure of P (every miss of b) is in `changed`. -/
theorem P_of_not_changed (x : Input) (h : changed x = false) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((Sb_eq_Sf_iff x).2 h)).2 (Pf_holds x)

/-- Collateral change in `changed ∖ member`: `fsWitness` changes the output, and P holds. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpBNZ_2.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- Two `BNZ 1 0` instructions, register `0 = 0@L`, PC label `H`, observed at `L`; the first
state is at index 0 and the second at index 1. Everything b looks at agrees (registers, stacks,
condition labels), but the buggy steps land on the observable PCs `1@L` and `2@L`. -/
def incompletenessPcWitness : Input :=
  .Var .L (St [BNZ 1 0, BNZ 1 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .L] (PAtm 0 .H))
    (St [BNZ 1 0, BNZ 1 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .L] (PAtm 1 .H))

/-- Predicate incompleteness in `changed ∖ member` (OUTCOME.md's gap (1)): the two new PC
indices differ. -/
theorem incompleteness_pc_witness :
    Valid incompletenessPcWitness ∧ member incompletenessPcWitness = false ∧
      changed incompletenessPcWitness = true ∧
      propSSNI_smart IFC.Sb_OpBNZ_2.rules incompletenessPcWitness = some false :=
  ⟨(by decide : validB incompletenessPcWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_pc_not_P : ¬ P incompletenessPcWitness :=
  fun h => h incompleteness_pc_witness.2.2.2

/-- A `BNZ 1 0` from PC label `H` with register `1` a pointer at label `L` to a frame stamped
`H`: well formed (the registers are roots only at `H`), but after the buggy step the PC is `L`,
the registers are roots at `L`, and they reach the `H`-stamped frame. -/
def incompletenessWfState : SState :=
  St [BNZ 1 0] ⟨[(.H, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST [])
    [Atm (Vint 0) .L, Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

def incompletenessWfWitness : Input := .Var .L incompletenessWfState incompletenessWfState

/-- Predicate incompleteness in `changed ∖ member` (OUTCOME.md's gap (2)): P fails through
well-formedness, not indistinguishability. -/
theorem incompleteness_wf_witness :
    Valid incompletenessWfWitness ∧ member incompletenessWfWitness = false ∧
      changed incompletenessWfWitness = true ∧
      propSSNI_smart IFC.Sb_OpBNZ_2.rules incompletenessWfWitness = some false :=
  ⟨(by decide : validB incompletenessWfWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_wf_not_P : ¬ P incompletenessWfWitness :=
  fun h => h incompleteness_wf_witness.2.2.2

end IFC.Claims.OpBNZ_2
