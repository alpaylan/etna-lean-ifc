import EtnaLean.IFC.Claims.OpLoad_3.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpLoad_3: fix soundness

- FS as stated is REFUTED (`fix_soundness_refuted`): a `Load` at an observable PC through a
  hidden pointer, the state against itself, is not a member (nothing differs), but the base step
  raises the PC label and the buggy step does not.
- Quantified by an exact footprint, a pure input condition: `changed x` (some state is at an
  enabled `Load`, i.e. `loadOperands` is `some (_, K, C, _)`, and `K ⊔ C` does not flow to its PC
  label). `Sb x = Sf x ↔ changed x = false` (`Sb_eq_Sf_iff`, no `Valid` needed).
  b ⊆ changed (`member_changed`). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`).
  `changed ∖ member` has collateral change (`collateral_witness`) and predicate incompleteness
  (`incompleteness_witness`, a well-formedness failure).
-/

namespace IFC.Claims.OpLoad_3
open IFC Etna Instr Value Atom Pointer Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `Load 0 0` from PC label `L` through register `0 = ptr((0, L), 0)@H` into a frame labelled
`L`: the base step raises the PC label to `H`, the buggy step keeps `L`. -/
def fsWitnessState : SState :=
  St [Load 0 0] ⟨[(.L, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .H]
    (PAtm 0 .L)

/-- Observer `L`, the state against itself: not a member (the loaded atoms are equal). -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-! ## FS quantified: the exact footprint -/

/-- The state is at an enabled `Load` through a pointer labelled `K` into a frame labelled `C`,
and `K ⊔ C` does not flow to its PC label: the buggy new PC label `LPC` differs from the base
one `LPC ⊔ (K ⊔ C)`. -/
def loadChanges (st : SState) : Bool :=
  match loadOperands st with
  | some (_, K, C, _) => !flows (join K C) (pc_lab (st_pc st))
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => loadChanges st1 || loadChanges st2

theorem join_eq_left_iff (a b : Label) : join a b = a ↔ flows b a = true := by
  cases a <;> cases b <;> decide

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpLoad_3.rules st = fstep IFC.Sf.rules st ↔ loadChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases h : loadOperands (St im μ σ r (PAtm j LPC)) with
  | none => simp [loadChanges, h, fstep_Sb_eq_Sf_of_loadOperands_none h]
  | some o =>
    obtain ⟨d, K, C, a⟩ := o
    obtain ⟨r', -, hb, hf⟩ := fstep_load_of_loadOperands h
    rw [hb, hf]
    simp only [loadChanges, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, Bool.not_eq_false']
    rw [eq_comm, join_eq_left_iff]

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

/-- b ⊆ ¬r: a member's first state is on the changed branch (the hidden `K ⊔ C` cannot flow to
the observable PC label). -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member] at hm
  split at hm
  · rename_i r1 r2 hi
    simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨⟨hlow, hd1⟩, -⟩, hm⟩ := hm
    simp only [is_low_SState, isLow] at hlow
    split at hm
    · rename_i K1 C1 a1 _ _ _ hs1 _
      simp only [Bool.and_eq_true, isHigh, isLow, Bool.not_eq_true'] at hm
      have : flows (join K1 C1) (pc_lab (st_pc st1)) = false := by
        cases hf : flows (join K1 C1) (pc_lab (st_pc st1))
        · rfl
        · rw [IFC.Lib.flows_trans hf hlow] at hm; cases hm.1
      simp [changed, loadChanges, loadOperands_of_loadSource hi hd1 hs1, this]
    · cases hm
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
      propSSNI_smart IFC.Sb_OpLoad_3.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- `Load 0 0` from PC label `L` through register `0 = ptr((0, L), 0)@L` into a frame labelled
`H` (stamped `L`) that holds `ptr((0, H), 0)@L`, a pointer to an `H`-stamped frame. Well formed:
at `L` the `H`-labelled frame's contents are not followed. After the buggy step the PC label is
still `L`, so register `0`, now `ptr((0, H), 0)@L`, is a root at `L` and reaches the `H`-stamped
frame. -/
def incompletenessState : SState :=
  St [Load 0 0]
    ⟨[(.L, [.Fr .H [Atm (Vptr (Ptr (0, .H) 0)) .L]]), (.H, [.Fr .H [Atm (Vint 0) .L]])]⟩ (ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) .L] (PAtm 0 .L)

def incompletenessWitness : Input := .Var .L incompletenessState incompletenessState

/-- Predicate incompleteness: P fails through well-formedness of the results, not
indistinguishability, and b does not cover it (OUTCOME.md's gap). -/
theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      changed incompletenessWitness = true ∧
      propSSNI_smart IFC.Sb_OpLoad_3.rules incompletenessWitness = some false :=
  ⟨(by decide : validB incompletenessWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P : ¬ P incompletenessWitness :=
  fun h => h incompleteness_witness.2.2.2

end IFC.Claims.OpLoad_3
