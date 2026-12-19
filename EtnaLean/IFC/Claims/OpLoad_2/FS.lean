import EtnaLean.IFC.Claims.OpLoad_2.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpLoad_2: fix soundness

- FS as stated is REFUTED (`fix_soundness_refuted`): a `Load` at a hidden PC through an observable
  pointer into an observable frame, the state against itself, is not a member, but the buggy
  step lowers the PC label to `L` and the base step keeps `H`.
- Quantified by an exact footprint, a pure input condition: `changed x` (some state is at an
  enabled `Load`, i.e. `loadOperands` is `some (K, C, _, _)`, and not all of its PC label, `K` and
  `C` are `L`). `Sb x = Sf x ↔ changed x = false` (`Sb_eq_Sf_iff`, no `Valid` needed).
  b ⊆ changed (`member_changed`). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`).
  `changed ∖ member` has collateral change (`collateral_witness`) and predicate incompleteness
  (`incompleteness_witness`, a well-formedness failure).
-/

namespace IFC.Claims.OpLoad_2
open IFC Etna Instr Value Atom Pointer Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `Load 0 0` from PC label `H` through register `0 = ptr((0, L), 0)@L` into a frame labelled
`L`: the buggy step lowers the PC label to `L`, the base step keeps `H`. -/
def fsWitnessState : SState :=
  St [Load 0 0] ⟨[(.L, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L]
    (PAtm 0 .H)

/-- Observer `L`, the state against itself: not a member (nothing differs). -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-! ## FS quantified: the exact footprint -/

/-- The state is at an enabled `Load` through a pointer labelled `K` into a frame labelled `C`,
and `LPC ⊔ (K ⊔ C)` is not `bot` (not all three are `L`): the buggy new PC label `bot` differs
from the base one `LPC ⊔ (K ⊔ C)`. -/
def loadChanges (st : SState) : Bool :=
  match loadOperands st with
  | some (K, C, _, _) => join (pc_lab (st_pc st)) (join K C) != bot
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => loadChanges st1 || loadChanges st2

/-- `LPC ⊔ (K ⊔ C) = bot` exactly when all three labels are `L`. -/
theorem join_eq_bot_iff (a b c : Label) : join a (join b c) = bot ↔ a = .L ∧ b = .L ∧ c = .L := by
  cases a <;> cases b <;> cases c <;> decide

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpLoad_2.rules st = fstep IFC.Sf.rules st ↔ loadChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases h : loadOperands (St im μ σ r (PAtm j LPC)) with
  | none => simp [loadChanges, h, fstep_Sb_eq_Sf_of_loadOperands_none h]
  | some o =>
    obtain ⟨K, C, a, d⟩ := o
    obtain ⟨_, r', -, -, hb, hf⟩ := fstep_load_of_loadOperands h
    rw [hb, hf]
    simp only [loadChanges, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, bne_eq_false_iff_eq]
    exact eq_comm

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

/-- b ⊆ ¬r: a member's first state is on the changed branch. From an observable PC, `K` or `C`
is hidden, so not `L`; from a hidden PC, the PC label is not `L`. -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member] at hm
  split at hm
  · rename_i K1 C1 a1 d1 _ _ _ _ h1 _
    have hne : join (pc_lab (st_pc st1)) (join K1 C1) ≠ bot := by
      rw [ne_eq, join_eq_bot_iff]
      rintro ⟨hp, hk, hc⟩
      split at hm
      · simp [secretCellRead, hk, hc, isLow, Lib.flows_L] at hm
      · rename_i hl
        simp [is_low_SState, hp, isLow, Lib.flows_L] at hl
    simp [changed, loadChanges, h1, hne]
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
      propSSNI_smart IFC.Sb_OpLoad_2.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- `Load 1 0` from PC label `H` through register `1 = ptr((0, H), 0)@L` into a frame labelled
`L` but stamped `H`: well formed (the registers are roots only at `H`), but after the buggy step
the PC label is `L`, the registers are roots at `L`, and register `1` still reaches the
`H`-stamped frame. -/
def incompletenessState : SState :=
  St [Load 1 0] ⟨[(.H, [.Fr .L [Atm (Vint 0) .L]])]⟩ (ST [])
    [Atm (Vint 0) .L, Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

def incompletenessWitness : Input := .Var .L incompletenessState incompletenessState

/-- Predicate incompleteness: P fails through well-formedness of the results, not
indistinguishability, and b does not cover it (OUTCOME.md's gap (a)). -/
theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      changed incompletenessWitness = true ∧
      propSSNI_smart IFC.Sb_OpLoad_2.rules incompletenessWitness = some false :=
  ⟨(by decide : validB incompletenessWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P : ¬ P incompletenessWitness :=
  fun h => h incompleteness_witness.2.2.2

end IFC.Claims.OpLoad_2
