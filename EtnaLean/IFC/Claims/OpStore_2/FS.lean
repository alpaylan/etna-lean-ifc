import EtnaLean.IFC.Claims.OpStore_2.Store
/-!
# IFC/OpStore_2: fix soundness, refuted, and its exact footprint

S is one step of both states. The two tables differ only in the `Store` rule's side condition
(base: `lp ⊔ pc ⊑ lf`; buggy: `lp ⊑ lf`), so a state steps differently exactly when it is about
to execute a `Store` that would succeed (registers, frame and slot exist), whose buggy side
condition `lp ⊑ lf` holds and whose PC label does not flow to the frame label (`storeBlocked`):
then the base table is stuck and the buggy one steps (`fstep_eq_of_storeBlocked_false`,
`fstep_ne_of_storeBlocked`). The footprint `storeFootprint x` (neither state is `storeBlocked`)
is a pure input condition on the instruction at the PC and the labels its rule reads.

`fix_soundness_refuted` is a valid input outside b whose outputs differ (and where P holds:
collateral change); `member_incomplete` is a valid input outside b where P fails (predicate
incompleteness: the store breaks `well_formed`, not `indist`).
-/

namespace IFC.Claims.OpStore_2
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom StackFrame Stack SState Instr Variation

/-- S under the buggy table: one step of both states. -/
def stepSb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep Sb_OpStore_2.rules st1, fstep Sb_OpStore_2.rules st2)

/-- S under the base table: one step of both states. -/
def stepSf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep Sf.rules st1, fstep Sf.rules st2)

/-- The state is about to execute `Store r1 r2` through a pointer (label `lp`) to an existing
slot of a frame labelled `lf`, with `lp ⊑ lf` (the buggy side condition) but `pc ⋢ lf` (so the
base side condition `lp ⊔ pc ⊑ lf` fails). -/
def storeBlocked (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Store r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some _ =>
      match mlab (st_mem st) p with
      | some lf =>
        (load (st_mem st) p).isSome && flows lp lf && !flows (pc_lab (st_pc st)) lf
      | none => false
    | _, _ => false
  | _ => false

/-- The footprint r: neither state is `storeBlocked`. -/
def storeFootprint : Input → Bool
  | .Var _ st1 st2 => !storeBlocked st1 && !storeBlocked st2

/-! ## One state -/

theorem fstep_eq_of_storeBlocked_false {st : SState} (h : storeBlocked st = false) :
    fstep Sb_OpStore_2.rules st = fstep Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some instr =>
  cases instr
  case Store r1 r2 =>
    simp only [storeBlocked, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem,
      pc_lab, hi] at h
    simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
      Option.bind_some]
    cases h1 : registerContent r r1 with
    | none => simp
    | some a1 =>
    obtain ⟨v1, lp⟩ := a1
    cases v1
    case Vptr p =>
      cases h2 : registerContent r r2 with
      | none => simp
      | some a2 =>
      obtain ⟨v, lv⟩ := a2
      cases hl : mlab μ p with
      | none => simp [hl]
      | some lf =>
      simp only [hl, Option.bind_some, run_tmr_Sb_store, run_tmr_Sf_store, flows_join]
      cases hp : flows lp lf
      · simp
      · cases hc : flows LPC lf
        · have hld : load μ p = none := by simpa [h1, h2, hl, hp, hc] using h
          simp [store_eq_none_of_load hld]
        · simp
    all_goals simp
  all_goals
    simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
      Option.bind_some]
    all_goals rfl

theorem fstep_ne_of_storeBlocked {st : SState} (h : storeBlocked st = true) :
    fstep Sf.rules st = none ∧ ∃ st', fstep Sb_OpStore_2.rules st = some st' := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  unfold storeBlocked at h
  split at h
  · rename_i r1 r2 hi
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    split at h
    · rename_i p lp a h1 h2
      simp only [st_regs] at h1 h2
      split at h
      · rename_i lf hl
        simp only [st_mem, st_pc, pc_lab, Bool.and_eq_true, Bool.not_eq_true',
          Option.isSome_iff_exists] at hl h
        obtain ⟨⟨⟨old, hld⟩, hp⟩, hc⟩ := h
        obtain ⟨μ', hs⟩ := store_of_load hld a
        have hflow : flows (join lp LPC) lf = false := by simp [flows_join, hc]
        exact ⟨fstep_Sf_store_blocked hi h1 h2 hl hflow, _, fstep_Sb_store hi h1 h2 hl hp hs⟩
      · cases h
    · cases h
  · cases h

/-! ## The exact footprint -/

theorem stepSb_eq_of_footprint : ∀ x, storeFootprint x = true → stepSb x = stepSf x := by
  rintro ⟨obs, st1, st2⟩ h
  simp only [storeFootprint, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [stepSb, stepSf, fstep_eq_of_storeBlocked_false h.1, fstep_eq_of_storeBlocked_false h.2]

theorem stepSb_ne_of_not_footprint : ∀ x, storeFootprint x = false → stepSb x ≠ stepSf x := by
  rintro ⟨obs, st1, st2⟩ h he
  simp only [stepSb, stepSf, Prod.mk.injEq] at he
  simp only [storeFootprint, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
  rcases h with h | h
  · obtain ⟨hf, st', hb⟩ := fstep_ne_of_storeBlocked h
    rw [he.1, hf] at hb; cases hb
  · obtain ⟨hf, st', hb⟩ := fstep_ne_of_storeBlocked h
    rw [he.2, hf] at hb; cases hb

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

/-- A `Store` under a high PC (observer `L`) of the atom the observable slot already holds,
through an `L` pointer into an `L` frame: the base table is stuck (`L ⊔ H ⋢ L`), the buggy one
steps (`L ⊑ L`) and changes nothing observable. -/
def fsWitness : Input :=
  let st := St [Store 0 1] ⟨[(.L, [.Fr .L [Atm (Vint 0) .L]])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint 0) .L] (PAtm 0 .H)
  .Var .L st st

/-- **Fix soundness: REFUTED.** -/
theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ stepSb fsWitness ≠ stepSf fsWitness :=
  ⟨by unfold Valid; decide, by decide, by decide⟩

/-- The witness is collateral change: P holds there. -/
theorem fsWitness_P : propSSNI_smart Sb_OpStore_2.rules fsWitness = some true := by decide

/-- A `Store` under a PC labelled `M2` (high for the observer `L`) of a pointer labelled `M1` to a
block stamped `H`, through an `L` pointer, into the slot (stamp and label `L`, holding an `M1`
integer) that an `M1`-observable stack frame points to. At `L` the new atom is indistinguishable
from the old one, so b is false, but the stored pointer is reachable at `M1` with a stamp that
does not flow to `M1`: the result is not well formed, and P fails. -/
def incompleteWitness : Input :=
  let st := St [Store 0 1] ⟨[(.L, [.Fr .L [Atm (Vint 0) .M1]])]⟩
    (.ST [SF (PAtm 0 .M1) [Atm (Vptr (Ptr (0, .L) 0)) .L] 0 .L])
    [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vptr (Ptr (0, .H) 0)) .M1] (PAtm 0 .M2)
  .Var .L st st

theorem incompleteWitness_propSSNI :
    propSSNI_smart Sb_OpStore_2.rules incompleteWitness = some false := by decide

/-- b is incomplete (not claimed complete): a valid input outside b on which P fails. -/
theorem member_incomplete :
    Valid incompleteWitness ∧ member incompleteWitness = false ∧ ¬ P incompleteWitness :=
  ⟨by unfold Valid; decide, by decide, fun h => h incompleteWitness_propSSNI⟩

theorem incompleteWitness_not_footprint : storeFootprint incompleteWitness = false := by decide

end IFC.Claims.OpStore_2
