import EtnaLean.IFC.Claims.OpStore_4.Store
/-!
# IFC/OpStore_4: fix soundness, refuted, and its exact footprint

S is one step of both states. The two tables differ only in the `Store` rule's result label
(base: the stored value's own label `lv`; buggy: `bot`), with the same side condition
`lp ⊔ pc ⊑ lf`. So a state steps differently exactly when it is about to execute a `Store` that
succeeds (registers, frame and slot exist, side condition holds) of an atom whose label is not
`bot` (`storeRelabels`): then both tables step, to memories that differ at the written slot
(`fstep_ne_of_storeRelabels`); otherwise the two steps are equal
(`fstep_eq_of_storeRelabels_false`). The footprint `storeFootprint x` (neither state is
`storeRelabels`) is a pure input condition on the instruction at the PC and the labels its rule
reads.

`fix_soundness_refuted` is a valid input outside b whose outputs differ (and where P holds:
collateral change); `member_incomplete` is a valid input outside b where P fails (predicate
incompleteness: the store breaks `well_formed`, not `indist`).
-/

namespace IFC.Claims.OpStore_4
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom StackFrame Stack SState Instr Variation

/-- S under the buggy table: one step of both states. -/
def stepSb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep Sb_OpStore_4.rules st1, fstep Sb_OpStore_4.rules st2)

/-- S under the base table: one step of both states. -/
def stepSf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep Sf.rules st1, fstep Sf.rules st2)

/-- The state is about to execute `Store r1 r2` through a pointer (label `lp`) to an existing
slot of a frame labelled `lf`, the side condition `lp ⊔ pc ⊑ lf` holds, and the atom in `r2` has
a label `lv` other than `bot`. -/
def storeRelabels (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Store r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some (.Atm _ lv) =>
      match mlab (st_mem st) p with
      | some lf =>
        (load (st_mem st) p).isSome && flows (join lp (pc_lab (st_pc st))) lf && lv != bot
      | none => false
    | _, _ => false
  | _ => false

/-- The footprint r: neither state is `storeRelabels`. -/
def storeFootprint : Input → Bool
  | .Var _ st1 st2 => !storeRelabels st1 && !storeRelabels st2

/-! ## One state -/

/-- The `Store` case of `fstep_eq_of_storeRelabels_false`. -/
theorem fstep_store_eq_of_storeRelabels_false {im : imem} {μ : memory} {σ : Stack} {r : regSet}
    {j : Int} {LPC : Label} {r1 r2 : regId} (hi : nth_error_Z im j = some (Store r1 r2))
    (h : storeRelabels (St im μ σ r (PAtm j LPC)) = false) :
    fstep Sb_OpStore_4.rules (St im μ σ r (PAtm j LPC)) =
      fstep Sf.rules (St im μ σ r (PAtm j LPC)) := by
  simp only [storeRelabels, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem,
    pc_lab, hi] at h
  cases h1 : registerContent r r1 with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1]
  | some a1 =>
  obtain ⟨v1, lp⟩ := a1
  cases v1
  case Vptr p =>
    cases h2 : registerContent r r2 with
    | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2]
    | some a2 =>
    obtain ⟨v, lv⟩ := a2
    cases hl : mlab μ p with
    | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl]
    | some lf =>
    rw [fstep_store (run_tmr_Sb_store lp lf lv LPC) hi h1 h2 hl,
      fstep_store (run_tmr_Sf_store lp lf lv LPC) hi h1 h2 hl]
    simp only [h1, h2, hl, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
    cases hf : flows (join lp LPC) lf with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [hf] at h
      rcases h with (h | h) | h
      · have hld : load μ p = none := by simpa using h
        rw [store_eq_none_of_load hld, store_eq_none_of_load hld]
      · cases h
      · rw [h]
  all_goals simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1]

theorem fstep_eq_of_storeRelabels_false {st : SState} (h : storeRelabels st = false) :
    fstep Sb_OpStore_4.rules st = fstep Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some instr =>
  cases instr
  case Store r1 r2 => exact fstep_store_eq_of_storeRelabels_false hi h
  all_goals
    simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
      Option.bind_some]
    all_goals rfl

theorem fstep_ne_of_storeRelabels {st : SState} (h : storeRelabels st = true) :
    fstep Sb_OpStore_4.rules st ≠ fstep Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  unfold storeRelabels at h
  split at h
  · rename_i r1 r2 hi
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    split at h
    · rename_i p lp v lv h1 h2
      simp only [st_regs] at h1 h2
      split at h
      · rename_i lf hl
        simp only [st_mem, st_pc, pc_lab, Bool.and_eq_true, bne_iff_ne, ne_eq,
          Option.isSome_iff_exists] at hl h
        obtain ⟨⟨⟨old, hld⟩, hflow⟩, hlv⟩ := h
        obtain ⟨μb, hsb⟩ := store_of_load hld (Atm v bot)
        obtain ⟨μf, hsf⟩ := store_of_load hld (Atm v lv)
        rw [fstep_store (run_tmr_Sb_store lp lf lv LPC) hi h1 h2 hl,
          fstep_store (run_tmr_Sf_store lp lf lv LPC) hi h1 h2 hl]
        simp only [hflow, ite_true, hsb, hsf, Option.map_some]
        intro he
        simp only [Option.some.injEq, St.injEq] at he
        obtain ⟨-, rfl, -⟩ := he
        have := (load_store_same hsb).symm.trans (load_store_same hsf)
        simp only [Option.some.injEq, Atm.injEq, true_and] at this
        exact hlv this.symm
      · cases h
    · cases h
  · cases h

/-! ## The exact footprint -/

theorem stepSb_eq_of_footprint : ∀ x, storeFootprint x = true → stepSb x = stepSf x := by
  rintro ⟨obs, st1, st2⟩ h
  simp only [storeFootprint, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [stepSb, stepSf, fstep_eq_of_storeRelabels_false h.1,
    fstep_eq_of_storeRelabels_false h.2]

theorem stepSb_ne_of_not_footprint : ∀ x, storeFootprint x = false → stepSb x ≠ stepSf x := by
  rintro ⟨obs, st1, st2⟩ h he
  simp only [stepSb, stepSf, Prod.mk.injEq] at he
  simp only [storeFootprint, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
  rcases h with h | h
  · exact fstep_ne_of_storeRelabels h he.1
  · exact fstep_ne_of_storeRelabels h he.2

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

/-! ## P reads the input only through the outputs of S -/

theorem propSSNI_smart_congr {t t' : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t st1 = fstep t' st1) (h2 : fstep t st2 = fstep t' st2) :
    propSSNI_smart t (Var lab st1 st2) = propSSNI_smart t' (Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

theorem P_iff_Pf_of_step_eq {x : Input} (h : stepSb x = stepSf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepSb, stepSf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_congr h.1 h.2]

/-! ## Witnesses -/

/-- A `Store` under an observable PC (observer `L`) of `Vint 0 @ H` into an observable slot, the
state paired with itself: b is false (the two stored values are equal), the base table stores
`Vint 0 @ H`, the buggy one `Vint 0 @ L`. -/
def fsWitness : Input :=
  let st := St [Store 0 1] ⟨[(.L, [.Fr .L [Atm (Vint 0) .L]])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint 0) .H] (PAtm 0 .L)
  .Var .L st st

/-- **Fix soundness: REFUTED.** -/
theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ stepSb fsWitness ≠ stepSf fsWitness :=
  ⟨by unfold Valid; decide, by decide, by decide⟩

/-- The witness is collateral change: P holds there. -/
theorem fsWitness_P : propSSNI_smart Sb_OpStore_4.rules fsWitness = some true := by decide

/-- A `Store` under an observable PC (observer `L`) of a pointer labelled `H` to a block stamped
`H`, into the slot of a frame (stamp and label `L`) that register 0 points to with label `L`;
the state paired with itself, so b is false. The buggy table stores the pointer with label `L`,
so it becomes reachable at `L` with a stamp that does not flow to `L`: the result is not well
formed, and P fails. -/
def incompleteWitness : Input :=
  let st := St [Store 0 1] ⟨[(.L, [.Fr .L [Atm (Vint 0) .L]])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vptr (Ptr (0, .H) 0)) .H] (PAtm 0 .L)
  .Var .L st st

theorem incompleteWitness_propSSNI :
    propSSNI_smart Sb_OpStore_4.rules incompleteWitness = some false := by decide

/-- b is incomplete (not claimed complete): a valid input outside b on which P fails. -/
theorem member_incomplete :
    Valid incompleteWitness ∧ member incompleteWitness = false ∧ ¬ P incompleteWitness :=
  ⟨by unfold Valid; decide, by decide, fun h => h incompleteWitness_propSSNI⟩

theorem incompleteWitness_not_footprint : storeFootprint incompleteWitness = false := by decide

end IFC.Claims.OpStore_4
