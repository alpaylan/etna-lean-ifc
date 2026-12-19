import EtnaLean.IFC.Claims.OpJump_3.Step
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpJump_3: bug soundness, fix correctness, fix soundness

- BS (`bug_soundness`, PROVED): on a valid member, the buggy `Jump` drops the PC label of both
  states to the observable register label, so `propSSNI_smart` compares the stepped states under
  an observable PC, where `lowViewDiffers` is exactly a failing conjunct of `indist`.
- FC (`fix_correctness`, PROVED): `IFC.Lib.ssni_smart_correct`, for every input.
- FS (`fix_soundness_refuted`, REFUTED), quantified by an exact footprint (`changed`: some state's
  instruction is `Jump r` through an integer register whose label `l` the PC label does not flow
  to), a pure input condition (`fs_footprint_same`, `fs_footprint_changed`), with
  `member ⊆ changed` (`member_changed`). P reads the table only through S
  (`propSSNI_smart_eq_of_steps_eq`), so outside the footprint P holds (`P_of_not_changed`).
  Inside `changed ∖ member` there is collateral change (`collateral_witness`: S changes, P holds)
  and predicate incompleteness (`incompleteness_witness`: P fails, b misses it).
-/

namespace IFC.Claims.OpJump_3
open IFC Etna Instr Value Atom Pointer Ptr_atom SState StackFrame Stack

/-! ## BS -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  obtain ⟨im1, μ1, σ1, r1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, r2, ⟨j2, LPC2⟩⟩ := st2
  simp only [member] at hm
  split at hm
  · rename_i jr1 jr2 h1 h2
    obtain ⟨a1, l1⟩ := jr1
    obtain ⟨a2, l2⟩ := jr2
    obtain ⟨ra1, hi1, hr1⟩ := jumpRegister_eq_some h1
    obtain ⟨ra2, hi2, hr2⟩ := jumpRegister_eq_some h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', is_low_SState, st_pc, pc_lab] at hm
    obtain ⟨⟨⟨hhigh, hl1⟩, hl2⟩, hdiff⟩ := hm
    have hdiff' : (PAtm a1 l1 == PAtm a2 l2 && indist_stack lab σ1 σ2 &&
        indist_list indist_atom lab r1 r2) = false := by
      simp only [lowViewDiffers, st_stack, st_regs] at hdiff
      cases hs : indist_stack lab σ1 σ2 <;> cases hr : indist_list indist_atom lab r1 r2 <;>
        simp_all
    simp only [st_regs] at hr1 hr2
    simp only [isLow] at hhigh hl1 hl2
    have hind : indist lab (St im1 μ1 σ1 r1 (PAtm a1 l1)) (St im2 μ2 σ2 r2 (PAtm a2 l2)) = false := by
      simp only [indist, st_imem, st_mem, st_pc, pc_lab, st_stack, st_regs, isLow, hl1,
        Bool.true_or, ite_true, hdiff', Bool.and_false]
    have hv' : (indist lab (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) (St im2 μ2 σ2 r2 (PAtm j2 LPC2)) &&
        well_formed (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) &&
        well_formed (St im2 μ2 σ2 r2 (PAtm j2 LPC2))) = true := hv
    apply hP
    simp only [propSSNI_smart, hv', ite_true]
    simp only [fstep_jump_Sb hi1 hr1, fstep_jump_Sb hi2 hr2, is_low_SState, st_pc, pc_lab, isLow,
      hhigh, hl1, hl2, hind, Bool.false_and, ite_true, Bool.false_eq_true, ite_false]
  · cases hm

/-! ## FC -/

/-- `Pf` holds for every input: the base table is `default_table`. -/
theorem Pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-! ## FS: refuted -/

/-- A `Jump 0` from PC label `M1` through register `0 = 0@L`, observed at `L`, against itself:
not a member (the two states are equal), but the buggy step lowers the PC label to `L` and the
base step keeps it at `M1`. -/
def fsWitnessState : SState :=
  St [Jump 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .L] (PAtm 0 .M1)

def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The state's instruction is `Jump r`, register `r` holds an integer at label `l`, and the PC
label does not flow to `l`: the buggy new PC label `l` differs from the base one `LPC ⊔ l`. -/
def jumpLowersPC (st : SState) : Bool :=
  match jumpRegister st with
  | some (_, l) => !flows (pc_lab (st_pc st)) l
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => jumpLowersPC st1 || jumpLowersPC st2

theorem join_eq_right_iff (a b : Label) : join a b = b ↔ flows a b = true := by
  cases a <;> cases b <;> decide

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpJump_3.rules st = fstep IFC.Sf.rules st ↔ jumpLowersPC st = false := by
  cases h : jumpRegister st with
  | none => simp [jumpLowersPC, h, fstep_Sb_eq_Sf_of_jumpRegister_none h]
  | some j =>
    obtain ⟨a, l⟩ := j
    obtain ⟨ra, hi, hr⟩ := jumpRegister_eq_some h
    obtain ⟨im, μ, σ, r, ⟨pj, LPC⟩⟩ := st
    rw [fstep_jump_Sb hi hr, fstep_jump_Sf hi hr]
    simp only [jumpLowersPC, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, Bool.not_eq_false']
    rw [eq_comm, join_eq_right_iff]

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → ¬ changed x = false → Sb x ≠ Sf x :=
  fun x _ h he => h ((Sb_eq_Sf_iff x).1 he)

/-- b ⊆ ¬r: a member's first state is on the changed branch (its hidden PC label cannot flow to
the observable register label). -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member] at hm
  split at hm
  · rename_i jr1 jr2 h1 _
    obtain ⟨a1, l1⟩ := jr1
    simp only [Bool.and_eq_true, Bool.not_eq_true', is_low_SState, isLow] at hm
    obtain ⟨⟨⟨hhigh, hl1⟩, _⟩, _⟩ := hm
    have : flows (pc_lab (st_pc st1)) l1 = false := by
      cases hf : flows (pc_lab (st_pc st1)) l1
      · rfl
      · rw [IFC.Lib.flows_trans hf hl1] at hhigh; cases hhigh
    simp [changed, jumpLowersPC, h1, this]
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
      propSSNI_smart IFC.Sb_OpJump_3.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- A `Jump 0` from PC label `H` with register `1` a pointer at label `L` to a frame stamped `H`:
well formed (the registers are roots only at `H`), but after the buggy jump the PC is `L`, the
registers are roots at `L`, and they reach the `H`-stamped frame. -/
def incompletenessState : SState :=
  St [Jump 0] ⟨[(.H, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST [])
    [Atm (Vint 0) .L, Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

def incompletenessWitness : Input := .Var .L incompletenessState incompletenessState

/-- Predicate incompleteness in `changed ∖ member`: P fails through well-formedness, not
indistinguishability, and b does not cover it. -/
theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      changed incompletenessWitness = true ∧
      propSSNI_smart IFC.Sb_OpJump_3.rules incompletenessWitness = some false :=
  ⟨(by decide : validB incompletenessWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P : ¬ P incompletenessWitness :=
  fun h => h incompleteness_witness.2.2.2

end IFC.Claims.OpJump_3
