import EtnaLean.IFC.Claims.OpMSize_4.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpMSize_4: fix soundness

- FS as stated is REFUTED (`fix_soundness_refuted`): an `MSize` at a hidden PC through an
  observable pointer, the state against itself, is not a member, but the buggy step lowers the
  PC label and the base step does not.
- Quantified by an exact footprint, a pure input condition: `changed x` (some state is at an
  enabled `MSize`, i.e. `msizeOperands` is `some (_, K, _, _)`, whose PC label does not flow to
  `K`). `Sb x = Sf x ↔ changed x = false` (`Sb_eq_Sf_iff`, no `Valid` needed).
  b ⊆ changed (`member_changed`). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`).
  `changed ∖ member` has collateral change (`collateral_witness`) and predicate incompleteness
  (`incompleteness_witness`, a well-formedness failure).
-/

namespace IFC.Claims.OpMSize_4
open IFC Etna Instr Value Atom Pointer Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `MSize 0 0` from PC label `H` through register `0 = ptr((0, L), 0)@L` into a frame labelled
`L`: the buggy step lowers the PC label to `L`, the base step keeps `H`. -/
def fsWitnessState : SState :=
  St [MSize 0 0] ⟨[(.L, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L]
    (PAtm 0 .H)

/-- Observer `L`, the state against itself: not a member (nothing differs). -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-! ## FS quantified: the exact footprint -/

/-- The state is at an enabled `MSize` through a pointer labelled `K`, and its PC label does not
flow to `K`: the buggy new PC label `K` differs from the base one `LPC ⊔ K`. -/
def msizeChanges (st : SState) : Bool :=
  match msizeOperands st with
  | some (_, K, _, _) => !flows (pc_lab (st_pc st)) K
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => msizeChanges st1 || msizeChanges st2

theorem join_eq_right_iff (a b : Label) : join a b = b ↔ flows a b = true := by
  cases a <;> cases b <;> decide

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpMSize_4.rules st = fstep IFC.Sf.rules st ↔ msizeChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases h : msizeOperands (St im μ σ r (PAtm j LPC)) with
  | none => simp [msizeChanges, h, fstep_Sb_eq_Sf_of_msizeOperands_none h]
  | some o =>
    obtain ⟨d, K, C, n⟩ := o
    obtain ⟨r', -, hb, hf⟩ := fstep_msize_of_msizeOperands h
    rw [hb, hf]
    simp only [msizeChanges, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, Bool.not_eq_false']
    rw [eq_comm, join_eq_right_iff]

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

/-- b ⊆ ¬r: a member's first state is on the changed branch (its hidden PC label cannot flow to
the observable pointer label `K`). -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member, Bool.and_eq_true, Bool.not_eq_true', isLow] at hm
  obtain ⟨hhigh, hm⟩ := hm
  split at hm
  · rename_i k1 _ _ h1 _ _
    obtain ⟨_, _, _, ho1, hk1, -⟩ := msizeOperands_of_msizeLowPtrLabel h1
    have : flows (pc_lab (st_pc st1)) k1 = false := by
      cases hf : flows (pc_lab (st_pc st1)) k1
      · rfl
      · rw [IFC.Lib.flows_trans hf hk1] at hhigh; cases hhigh
    simp [changed, msizeChanges, ho1, this]
  · cases hm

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

/-- Collateral change: `fsWitness` changes the output, and P holds there. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpMSize_4.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- `MSize 1 0` from PC label `H` through register `1 = ptr((0, H), 0)@L` into a frame labelled
`L` but stamped `H`: well formed (the registers are roots only at `H`), but after the buggy step
the PC label is `L`, the registers are roots at `L`, and register `1` still reaches the
`H`-stamped frame. -/
def incompletenessState : SState :=
  St [MSize 1 0] ⟨[(.H, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST [])
    [Atm (Vint 0) .L, Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

def incompletenessWitness : Input := .Var .L incompletenessState incompletenessState

/-- Predicate incompleteness: P fails through well-formedness of the results, not
indistinguishability, and b does not cover it (OUTCOME.md's gap (3)). -/
theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      changed incompletenessWitness = true ∧
      propSSNI_smart IFC.Sb_OpMSize_4.rules incompletenessWitness = some false :=
  ⟨(by decide : validB incompletenessWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P : ¬ P incompletenessWitness :=
  fun h => h incompleteness_witness.2.2.2

end IFC.Claims.OpMSize_4
