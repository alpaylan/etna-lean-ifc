import EtnaLean.IFC.Claims.OpLoad_1.Step
/-!
# IFC/OpLoad_1: fix soundness

- FS as stated is REFUTED (`fix_soundness_refuted`): a `Load` of a cell labelled `H`, the state
  against itself, is not a member (nothing differs), but the buggy step writes the loaded value
  with label `bot` and the base step with label `H`.
- Quantified by an exact footprint, a pure input condition: `changed x` (some state is at an
  enabled `Load`, `loadedAtom st = some (Atm _ Ll)`, with `Ll ≠ bot`).
  `Sb x = Sf x ↔ changed x = false` (`Sb_eq_Sf_iff`, no `Valid` needed). P reads the table only
  through S (`P_iff_Pf_of_Sb_eq_Sf`). `changed ∖ member` has collateral change
  (`collateral_witness`) and predicate incompleteness (`incompleteness_witness`, a
  well-formedness failure).
-/

namespace IFC.Claims.OpLoad_1
open IFC Etna Instr Value Atom Pointer Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `Load 0 0` at PC `0@L` through register `0 = ptr((0, L), 0)@L` from a frame labelled `L`
whose cell is `0@H`: the buggy step writes `0@L` into register 0, the base step `0@H`. -/
def fsWitnessState : SState :=
  St [Load 0 0] ⟨[(.L, [.Fr .L [Atm (Vint 0) .H]])]⟩ (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L]
    (PAtm 0 .L)

/-- Observer `L`, the state against itself: not a member (the cell values are equal). -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-! ## FS quantified: the exact footprint -/

/-- The state is at an enabled `Load` whose loaded atom's label is not `bot`: the buggy result
label `bot` differs from the base one (the loaded label). -/
def loadChanges (st : SState) : Bool :=
  match loadedAtom st with
  | some (Atm _ Ll) => Ll != bot
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => loadChanges st1 || loadChanges st2

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpLoad_1.rules st = fstep IFC.Sf.rules st ↔ loadChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases h : loadedAtom (St im μ σ r (PAtm j LPC)) with
  | none => simp [loadChanges, h, fstep_Sb_eq_Sf_of_loadedAtom_none h]
  | some a =>
    obtain ⟨v, Ll⟩ := a
    obtain ⟨d, pcl, rb, rf, hub, huf, hb, hf⟩ := fstep_load_of_loadedAtom h
    rw [hb, hf]
    simp only [loadChanges, h, bne_eq_false_iff_eq, Option.some.injEq, SState.St.injEq, true_and,
      and_true]
    constructor
    · rintro rfl
      have := (registerContent_update hub).symm.trans (registerContent_update huf)
      simp only [Option.some.injEq, Atom.Atm.injEq, true_and] at this
      exact this.symm
    · rintro rfl
      exact Option.some.inj (hub.symm.trans huf)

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
      propSSNI_smart IFC.Sb_OpLoad_1.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

/-- OUTCOME.md's hand-built miss, with one instruction: `Load 0 1` at PC `0@L` through register
`0 = ptr((0, L), 0)@L`, whose cell `ptr((0, H), 0)@H` points into the `H`-stamped frame. Well
formed (the cell's label `H` hides the pointer at `L`), but the buggy step writes
`ptr((0, H), 0)@L` into register 1, an `L`-root reaching an `H`-stamped frame. -/
def incompletenessState : SState :=
  St [Load 0 1]
    ⟨[(.L, [.Fr .L [Atm (Vptr (Ptr (0, .H) 0)) .H]]), (.H, [.Fr .H [Atm (Vint 0) .L]])]⟩
    (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint 0) .L] (PAtm 0 .L)

def incompletenessWitness : Input := .Var .L incompletenessState incompletenessState

/-- Predicate incompleteness: P fails through well-formedness of the result, not
indistinguishability, and b does not cover it (OUTCOME.md's gap). -/
theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      changed incompletenessWitness = true ∧
      propSSNI_smart IFC.Sb_OpLoad_1.rules incompletenessWitness = some false :=
  ⟨(by decide : validB incompletenessWitness = true), by decide, by decide, by decide⟩

theorem incompleteness_not_P : ¬ P incompletenessWitness :=
  fun h => h incompleteness_witness.2.2.2

end IFC.Claims.OpLoad_1
