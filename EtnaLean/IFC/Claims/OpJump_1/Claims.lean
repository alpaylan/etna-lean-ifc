import EtnaLean.IFC.Claims.OpJump_1.Step
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpJump_1: bug soundness, fix correctness, fix soundness

- BS (`bug_soundness`, PROVED): on a valid member, the buggy `Jump` sets the PC label of both
  states to `bot`, observable at every label, so `propSSNI_smart` (from a low PC, or from a high
  PC through its high→low branch) compares the stepped states under an observable PC, where the
  member's difference (targets, stacks or registers) is a failing conjunct of `indist`.
- FC (`fix_correctness`, PROVED): `IFC.Lib.ssni_smart_correct`, for every input.
- FS (`fix_soundness_refuted`, REFUTED), quantified by an exact footprint (`changed`: some state's
  instruction is `Jump r` through an integer register at label `l`, and the base PC label
  `pc_lab ⊔ l` is not `bot`), a pure input condition (`fs_footprint_same`,
  `fs_footprint_changed`), with `member ⊆ changed` on valid inputs (`member_changed`). P reads the
  table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so outside the footprint P holds
  (`P_of_not_changed`). Inside `changed ∖ member` there is collateral change
  (`collateral_witness`: S changes, P holds) and predicate incompleteness
  (`incompleteness_wf_witness`, `incompleteness_bret_witness`: P fails, b misses it).
-/

namespace IFC.Claims.OpJump_1
open IFC Etna Instr Value Atom Pointer Ptr_atom SState StackFrame Stack

/-! ## BS -/

theorem isLow_bot (lab : Label) : isLow bot lab = true := by cases lab <;> rfl

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  obtain ⟨im1, μ1, σ1, r1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, r2, ⟨j2, LPC2⟩⟩ := st2
  simp only [member] at hm
  split at hm
  · rename_i a1 a2 h1 h2
    obtain ⟨l1, hj1⟩ := jumpTarget_eq_some h1
    obtain ⟨l2, hj2⟩ := jumpTarget_eq_some h2
    obtain ⟨ra1, hi1, hr1⟩ := jumpAtom_eq_some hj1
    obtain ⟨ra2, hi2, hr2⟩ := jumpAtom_eq_some hj2
    simp only [st_regs] at hr1 hr2
    have hdiff : (PAtm a1 bot == PAtm a2 bot && indist_stack lab σ1 σ2 &&
        indist_list indist_atom lab r1 r2) = false := by
      simp only [pcGuardedPartsDiffer, st_stack, st_regs] at hm
      cases hs : indist_stack lab σ1 σ2 <;> cases hr : indist_list indist_atom lab r1 r2 <;>
        simp_all
    have hind : indist lab (St im1 μ1 σ1 r1 (PAtm a1 bot)) (St im2 μ2 σ2 r2 (PAtm a2 bot)) =
        false := by
      simp only [indist, st_imem, st_mem, st_pc, pc_lab, st_stack, st_regs, isLow_bot,
        Bool.true_or, ite_true, hdiff, Bool.and_false]
    have hv' : (indist lab (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) (St im2 μ2 σ2 r2 (PAtm j2 LPC2)) &&
        well_formed (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) &&
        well_formed (St im2 μ2 σ2 r2 (PAtm j2 LPC2))) = true := hv
    apply hP
    simp only [propSSNI_smart, hv', ite_true, fstep_jump_Sb hi1 hr1, fstep_jump_Sb hi2 hr2]
    cases is_low_SState (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) lab <;>
      simp only [is_low_SState, st_pc, pc_lab, isLow_bot, hind, Bool.false_and, ite_true,
        Bool.false_eq_true, ite_false]
  · cases hm

/-! ## FC -/

/-- `Pf` holds for every input: the base table is `default_table`. -/
theorem Pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-! ## FS: refuted -/

/-- A `Jump 0` from PC label `L` through register `0 = 0@H`, observed at `L`, against itself:
not a member (the two states are equal), but the buggy step gives the PC label `L` and the base
step `L ⊔ H = H`. -/
def fsWitnessState : SState :=
  St [Jump 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .H] (PAtm 0 .L)

def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The state's instruction is `Jump r`, register `r` holds an integer at label `l`, and the base
new PC label `LPC ⊔ l` is not `bot` (the buggy one is always `bot`). -/
def jumpRaisesPC (st : SState) : Bool :=
  match jumpAtom st with
  | some (_, l) => join (pc_lab (st_pc st)) l != bot
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => jumpRaisesPC st1 || jumpRaisesPC st2

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpJump_1.rules st = fstep IFC.Sf.rules st ↔ jumpRaisesPC st = false := by
  cases h : jumpAtom st with
  | none => simp [jumpRaisesPC, h, fstep_Sb_eq_Sf_of_jumpAtom_none h]
  | some j =>
    obtain ⟨a, l⟩ := j
    obtain ⟨ra, hi, hr⟩ := jumpAtom_eq_some h
    obtain ⟨im, μ, σ, r, ⟨pj, LPC⟩⟩ := st
    rw [fstep_jump_Sb hi hr, fstep_jump_Sf hi hr]
    simp only [jumpRaisesPC, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, bne_eq_false_iff_eq]
    exact eq_comm

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → ¬ changed x = false → Sb x ≠ Sf x :=
  fun x _ h he => h ((Sb_eq_Sf_iff x).1 he)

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

/-- b ⊆ ¬r on valid inputs: a member fails P (BS), and P holds outside the footprint. -/
theorem member_changed : ∀ x, Valid x → member x = true → changed x = true := by
  intro x hv hm
  cases hc : changed x
  · exact absurd (P_of_not_changed x hc) (bug_soundness x hv hm)
  · rfl

/-- Collateral change in `changed ∖ member`: `fsWitness` changes the output, and P holds. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpJump_1.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- A `Jump 0` from PC label `H` with register `1` a pointer at label `L` to a frame stamped `H`:
well formed (the registers are roots only at `H`), but after the buggy jump the PC is `L`, the
registers are roots at `L`, and they reach the `H`-stamped frame. -/
def incompletenessWfState : SState :=
  St [Jump 0] ⟨[(.H, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST [])
    [Atm (Vint 0) .L, Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

def incompletenessWfWitness : Input := .Var .L incompletenessWfState incompletenessWfState

/-- Predicate incompleteness in `changed ∖ member` (OUTCOME.md's gap (1)): P fails through
well-formedness of the result, which b does not cover. -/
theorem incompleteness_wf_witness :
    Valid incompletenessWfWitness ∧ member incompletenessWfWitness = false ∧
      changed incompletenessWfWitness = true ∧
      propSSNI_smart IFC.Sb_OpJump_1.rules incompletenessWfWitness = some false :=
  ⟨(by decide : validB incompletenessWfWitness = true), by decide, by decide, by decide⟩

/-- Two states at high PCs over the program `[Jump 0, BRet]` with the same stack, one frame
returning to `5@L`: the first is at the `Jump` (to `0`), the second at the `BRet`. Both steps
lower the PC to `L`, and the results differ in PC (`0` against `5`) and stack length. -/
def incompletenessBRetFrame : StackFrame := SF (PAtm 5 .L) [Atm (Vint 0) .L] 0 .H

def incompletenessBRetWitness : Input :=
  .Var .L
    (St [Jump 0, BRet] (Memory.empty Atom) (ST [incompletenessBRetFrame]) [Atm (Vint 0) .L]
      (PAtm 0 .H))
    (St [Jump 0, BRet] (Memory.empty Atom) (ST [incompletenessBRetFrame]) [Atm (Vint 0) .L]
      (PAtm 1 .H))

/-- Predicate incompleteness in `changed ∖ member` (OUTCOME.md's gap (2)): the second state is not
at a `Jump`, so b does not apply, but its `BRet` also returns to an observable PC and P fails. -/
theorem incompleteness_bret_witness :
    Valid incompletenessBRetWitness ∧ member incompletenessBRetWitness = false ∧
      changed incompletenessBRetWitness = true ∧
      propSSNI_smart IFC.Sb_OpJump_1.rules incompletenessBRetWitness = some false :=
  ⟨(by decide : validB incompletenessBRetWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P : ¬ P incompletenessWfWitness ∧ ¬ P incompletenessBRetWitness :=
  ⟨fun h => h incompleteness_wf_witness.2.2.2, fun h => h incompleteness_bret_witness.2.2.2⟩

end IFC.Claims.OpJump_1
