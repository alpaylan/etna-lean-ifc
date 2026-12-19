import EtnaLean.IFC.Claims.OpStore_5.Step
/-!
# IFC/OpStore_5: fix soundness, refuted, and its exact footprint

S is one step of both states. The two tables differ only in the PC label of the `Store` rule
(base: the PC label; buggy: `L`), so a state steps differently exactly when it runs an enabled
`Store` (`storeEnabled`, from b) under a PC label other than `L` (`storeChangesPc`). The
footprint `storeFootprint x` (neither state is `storeChangesPc`) is a pure input condition on the
instruction at the PC and the labels its rule reads.

b lies inside the complement of the footprint (`member_not_footprint`, proved directly: both
disjuncts of b force a PC label other than `L`). The complement minus b has both kinds of inputs:
collateral change (`fix_soundness_refuted`, where P holds) and predicate incompleteness
(`member_incomplete`, where P fails through a memory chain that b leaves out).
-/

namespace IFC.Claims.OpStore_5
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom StackFrame Stack SState Instr Variation

/-- S under the buggy table: one step of both states. -/
def stepSb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep Sb_OpStore_5.rules st1, fstep Sb_OpStore_5.rules st2)

/-- S under the base table: one step of both states. -/
def stepSf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep Sf.rules st1, fstep Sf.rules st2)

/-- The state runs an enabled `Store` under a PC label other than `L`: the buggy table lowers
the PC label to `L`, the base table keeps it. -/
def storeChangesPc (st : SState) : Bool :=
  storeEnabled st && pc_lab (st_pc st) != .L

/-- The footprint r: neither state is `storeChangesPc`. -/
def storeFootprint : Input → Bool
  | .Var _ st1 st2 => !storeChangesPc st1 && !storeChangesPc st2

/-! ## One state -/

theorem fstep_eq_of_storeChangesPc_false {st : SState} (h : storeChangesPc st = false) :
    fstep Sb_OpStore_5.rules st = fstep Sf.rules st := by
  cases he : storeEnabled st with
  | false => exact fstep_eq_of_storeEnabled_false he
  | true =>
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    simp only [storeChangesPc, he, Bool.true_and, st_pc, pc_lab, bne_eq_false_iff_eq] at h
    subst h
    obtain ⟨μ', hb, hf⟩ := fstep_Sb_of_storeEnabled he
    rw [hb, hf]

theorem fstep_ne_of_storeChangesPc {st : SState} (h : storeChangesPc st = true) :
    fstep Sb_OpStore_5.rules st ≠ fstep Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [storeChangesPc, st_pc, pc_lab, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨μ', hb, hf⟩ := fstep_Sb_of_storeEnabled h.1
  rw [hb, hf]
  intro he
  simp only [Option.some.injEq, SState.St.injEq, Ptr_atom.PAtm.injEq, true_and] at he
  exact h.2 he.symm

/-! ## The exact footprint -/

theorem stepSb_eq_of_footprint : ∀ x, storeFootprint x = true → stepSb x = stepSf x := by
  rintro ⟨lab, st1, st2⟩ h
  simp only [storeFootprint, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [stepSb, stepSf, fstep_eq_of_storeChangesPc_false h.1,
    fstep_eq_of_storeChangesPc_false h.2]

theorem stepSb_ne_of_not_footprint : ∀ x, storeFootprint x = false → stepSb x ≠ stepSf x := by
  rintro ⟨lab, st1, st2⟩ h he
  simp only [stepSb, stepSf, Prod.mk.injEq] at he
  simp only [storeFootprint, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
  rcases h with h | h
  · exact fstep_ne_of_storeChangesPc h he.1
  · exact fstep_ne_of_storeChangesPc h he.2

/-- **Fix soundness, quantified (exact footprint).** On valid inputs (in fact on all inputs), the
outputs agree exactly on the footprint r = `storeFootprint`. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → (storeFootprint x = true ↔ stepSb x = stepSf x) := by
  intro x _
  constructor
  · exact stepSb_eq_of_footprint x
  · intro he
    cases hr : storeFootprint x with
    | true => rfl
    | false => exact absurd he (stepSb_ne_of_not_footprint x hr)

/-! ## b inside the complement of the footprint -/

theorem pc_ne_L_of_pcHidden {lab : Label} {st : SState} (h : pcHidden lab st = true) :
    pc_lab (st_pc st) ≠ .L := by
  intro he
  simp only [pcHidden, he, isLow, flows_L, Bool.not_true] at h
  cases h

theorem pc_ne_L_of_hiddenRegsPointAboveStamp {st : SState}
    (h : hiddenRegsPointAboveStamp st = true) : pc_lab (st_pc st) ≠ .L := by
  intro he
  obtain ⟨l, -, hl⟩ := List.any_eq_true.1 h
  simp only [he, isLow, flows_L, Bool.not_true, Bool.false_and] at hl
  cases hl

theorem storeChangesPc_of {st : SState} (he : storeEnabled st = true)
    (hpc : pc_lab (st_pc st) ≠ .L) : storeChangesPc st = true := by
  simp only [storeChangesPc, he, Bool.true_and, bne_iff_ne, ne_eq]
  exact hpc

/-- b ⊆ ¬r, on every input: both states run an enabled `Store`, and each disjunct of b forces
the PC label of st1 or of st2 to differ from `L`. -/
theorem member_not_footprint : ∀ x, member x = true → storeFootprint x = false := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member, Bool.and_eq_true, Bool.or_eq_true] at hm
  obtain ⟨⟨he1, he2⟩, hm⟩ := hm
  simp only [storeFootprint, Bool.and_eq_false_iff, Bool.not_eq_false']
  rcases hm with (⟨hp, -⟩ | hb) | hb
  · exact Or.inl (storeChangesPc_of he1 (pc_ne_L_of_pcHidden hp))
  · exact Or.inl (storeChangesPc_of he1 (pc_ne_L_of_hiddenRegsPointAboveStamp hb))
  · exact Or.inr (storeChangesPc_of he2 (pc_ne_L_of_hiddenRegsPointAboveStamp hb))

/-! ## P reads the input only through the outputs of S (factoring lemma) -/

theorem propSSNI_smart_congr {t t' : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t st1 = fstep t' st1) (h2 : fstep t st2 = fstep t' st2) :
    propSSNI_smart t (Var lab st1 st2) = propSSNI_smart t' (Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

theorem P_iff_Pf_of_step_eq {x : Input} (h : stepSb x = stepSf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepSb, stepSf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_congr h.1 h.2]

/-! ## Witnesses -/

/-- One state paired with itself (observer `L`): a `Store` under a PC labelled `H` of a pointer
(stamp `L`) into its own frame (label `H`). The buggy table lowers the PC label to `L`, the base
table keeps `H`; nothing observable differs and no stamp is above any level, so P holds. -/
def fsWitness : Input :=
  let st := St [Store 0 0] ⟨[(.L, [.Fr .H [Atm (Vint 0) .L]])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) .L] (PAtm 0 .H)
  .Var .L st st

/-- **Fix soundness: REFUTED.** -/
theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ stepSb fsWitness ≠ stepSf fsWitness :=
  ⟨by unfold Valid; decide, by decide, by decide⟩

/-- The witness is collateral change: P holds there. -/
theorem fsWitness_P : propSSNI_smart Sb_OpStore_5.rules fsWitness = some true := by decide

/-- OUTCOME.md's gap (observer `H`, one state paired with itself): a `Store` under a PC labelled
`M2` through register 0 (`Ptr (0,M2) 0 @ M2`, into a frame labelled `M2`); register 1 holds
`Ptr (0,L) 0 @ M1` into a frame labelled `M1` that holds `Ptr (0,M2) 0 @ L`. No register points
directly above a hidden level, so b is false. After the step the PC is `L`, register 1 is a root
at `M1`, and through the `M1` frame the block `(0,M2)` is reachable at `M1`: the result is not
well formed, and P fails. -/
def incompleteWitness : Input :=
  let st := St [Store 0 0]
    ⟨[(.L, [.Fr .M1 [Atm (Vptr (Ptr (0, .M2) 0)) .L]]), (.M2, [.Fr .M2 [Atm (Vint 0) .L]])]⟩
    (.ST []) [Atm (Vptr (Ptr (0, .M2) 0)) .M2, Atm (Vptr (Ptr (0, .L) 0)) .M1] (PAtm 0 .M2)
  .Var .H st st

theorem incompleteWitness_propSSNI :
    propSSNI_smart Sb_OpStore_5.rules incompleteWitness = some false := by decide

/-- b is incomplete (not claimed complete): a valid input outside b on which P fails. -/
theorem member_incomplete :
    Valid incompleteWitness ∧ member incompleteWitness = false ∧ ¬ P incompleteWitness :=
  ⟨by unfold Valid; decide, by decide, fun h => h incompleteWitness_propSSNI⟩

theorem incompleteWitness_not_footprint : storeFootprint incompleteWitness = false := by decide

end IFC.Claims.OpStore_5
