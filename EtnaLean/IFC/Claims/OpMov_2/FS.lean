import EtnaLean.IFC.Claims.OpMov_2.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpMov_2: fix soundness

- FS as stated is REFUTED (`fix_soundness_refuted`): a `Mov` at a hidden PC, the state against
  itself, is not a member, but the buggy step lowers the PC label to `L` and the base step keeps
  it.
- Quantified by an exact footprint, a pure input condition: `changed x` (some state is at an
  enabled `Mov`, `movAt`, with a PC label other than `L`). `Sb x = Sf x ↔ changed x = false`
  (`Sb_eq_Sf_iff`, no `Valid` needed). b ⊆ changed (`member_changed`). P reads the table only
  through S (`P_iff_Pf_of_Sb_eq_Sf`). `changed ∖ member` has collateral change
  (`collateral_witness`) and predicate incompleteness (`incompleteness_witness`, a
  well-formedness failure).
-/

namespace IFC.Claims.OpMov_2
open IFC Etna Instr Value Atom Pointer Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `Mov 0 0` from PC label `H` with register `0 = 0@L`, empty memory and stack: the buggy step
lowers the PC label to `L`, the base step keeps `H`. -/
def fsWitnessState : SState :=
  St [Mov 0 0] ⟨[]⟩ (ST []) [Atm (Vint 0) .L] (PAtm 0 .H)

/-- Observer `L`, the state against itself: not a member (nothing differs). -/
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

/-- b ⊆ ¬r: a member's first state is on the changed branch (its PC label is hidden, so it is
not `L`). -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member] at hm
  split at hm
  · rename_i r1 r2 hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', is_low_SState, isLow] at hm
    obtain ⟨⟨⟨hhigh, hm1⟩, -⟩, -⟩ := hm
    have hne : pc_lab (st_pc st1) ≠ .L := fun h => by
      rw [h, Lib.flows_L] at hhigh; cases hhigh
    simp [changed, movChanges, hi, hm1, hne]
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
      propSSNI_smart IFC.Sb_OpMov_2.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- `Mov 0 0` from PC label `H` with register `0 = ptr((0, H), 0)@L` into a frame labelled `L`
but stamped `H`: well formed (the registers are roots only at `H`), but after the buggy step the
PC label is `L`, the registers are roots at `L`, and register `0` still reaches the `H`-stamped
frame. -/
def incompletenessState : SState :=
  St [Mov 0 0] ⟨[(.H, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST [])
    [Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

def incompletenessWitness : Input := .Var .L incompletenessState incompletenessState

/-- Predicate incompleteness: P fails through well-formedness of the results, not
indistinguishability, and b does not cover it (OUTCOME.md's gap (1)). -/
theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      changed incompletenessWitness = true ∧
      propSSNI_smart IFC.Sb_OpMov_2.rules incompletenessWitness = some false :=
  ⟨(by decide : validB incompletenessWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P : ¬ P incompletenessWitness :=
  fun h => h incompleteness_witness.2.2.2

/-- Code `[Mov 0 0, Mov 1 1]`, registers `[0@L, 0@L]`, empty memory and stack; the first state
at PC `0@H`, the second at `1@H`. Both buggy steps lower the PC to `L`, at addresses `1` and
`2`. -/
def otherMovState (j : Int) : SState :=
  St [Mov 0 0, Mov 1 1] ⟨[]⟩ (ST []) [Atm (Vint 0) .L, Atm (Vint 0) .L] (PAtm j .H)

def otherMovWitness : Input := .Var .L (otherMovState 0) (otherMovState 1)

/-- Predicate incompleteness: the second state runs a different `Mov`, so b (which requires the
same `Mov r1 r2` in both states) misses it, but the lowered PCs differ (OUTCOME.md's gap (2)). -/
theorem incompleteness_other_mov_witness :
    Valid otherMovWitness ∧ member otherMovWitness = false ∧
      changed otherMovWitness = true ∧
      propSSNI_smart IFC.Sb_OpMov_2.rules otherMovWitness = some false :=
  ⟨(by decide : validB otherMovWitness = true), by decide, by decide, by decide⟩

end IFC.Claims.OpMov_2
