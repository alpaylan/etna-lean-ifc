import EtnaLean.IFC.Claims.OpAlloc_3.Common
/-!
# IFC/OpAlloc_3: fix soundness and its exact footprint

The two tables differ only in `Alloc`'s result label (`K'` against `K ⊔ K'`). So one step of a
state is the same under both tables except at a well-typed `Alloc` whose size label `K` does not
flow to the frame-label register's label `K'`, where both step and the new pointers' labels
differ (`fstep_Sb_eq_Sf_iff`). That gives the exact footprint of the fix on inputs
(`Sb_eq_Sf_iff`), a pure condition on the instruction at each state's PC and the registers it
reads. b lies inside the changed part (`changed_of_member`), which is strictly larger: FS is
refuted by `fs_witness`, a valid input outside b whose steps differ and on which SSNI_smart
holds under both tables (a collateral change).
-/

namespace IFC.Claims.OpAlloc_3
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- `st` is at a well-typed `Alloc r1 r2 r3` (b's `allocOperandLabels`) whose size label `K` does
not flow to the label `K'` of `r2`: there the base table labels the new pointer `K ⊔ K'` and the
buggy one `K'`, and the two differ. -/
def allocLabelChanges (st : SState) : Bool :=
  match allocOperandLabels st with
  | some (K, K') => !flows K K'
  | none => false

/-- The footprint of the fix: neither state is at an `Alloc` whose result label changes. -/
def allocLabelUnchanged : Input → Prop
  | .Var _ st1 st2 => allocLabelChanges st1 = false ∧ allocLabelChanges st2 = false

theorem list_set_eq_set_iff {α : Type} {l : List α} {n : Nat} (h : n < l.length) {a b : α} :
    l.set n a = l.set n b ↔ a = b := by
  constructor
  · intro e
    have := congrArg (·[n]?) e
    simpa [h] using this
  · rintro rfl; rfl

theorem eq_join_iff_flows (K K' : Label) : K' = join K K' ↔ flows K K' = true := by
  cases K <;> cases K' <;> decide

/-- One step of a state is the same under both tables iff its `Alloc` result label does not
change. -/
theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpAlloc_3.rules st = fstep IFC.Sf.rules st ↔ allocLabelChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp [fstep, allocLabelChanges, allocOperandLabels, hi]
  | some ins =>
    cases ins
    case Alloc r1 r2 r3 =>
      simp only [allocLabelChanges, allocOperandLabels, hi, st_regs, fstep, Option.bind_eq_bind,
        Option.bind_some]
      cases h1 : registerContent r r1 with
      | none => simp
      | some a1 =>
        obtain ⟨v1, K⟩ := a1
        cases h2 : registerContent r r2 with
        | none => cases v1 <;> simp
        | some a2 =>
          obtain ⟨v2, K'⟩ := a2
          cases v1 with
          | Vint i =>
            cases v2 with
            | Vlab Ll =>
              simp only [run_tmr_alloc_Sb, run_tmr_alloc_Sf]
              by_cases hi0 : 0 ≤ i
              · obtain ⟨dfp, μ', ha, -⟩ :=
                  alloc_of_nonneg hi0 Ll (join K (join K' LPC)) (Atm (Vint 0) bot) μ
                simp only [ha]
                cases h3 : registerContent r r3 with
                | none => simp [registerUpdate_of_none h3]
                | some a3 =>
                  have h3' : (registerContent r r3).isSome := by simp [h3]
                  simp [registerUpdate_of_isSome h3', hi0]
                  rw [list_set_eq_set_iff (registerContent_isSome_iff.1 h3').2]
                  simp only [Atm.injEq, true_and]
                  exact eq_join_iff_flows K K'
              · simp only [alloc_of_neg (Int.lt_of_not_ge hi0)]
                cases registerContent r r3 <;> simp [hi0]
            | _ => simp
          | _ => simp
    all_goals
      refine iff_of_true ?_ (by simp [allocLabelChanges, allocOperandLabels, hi])
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
      try rfl

/-- **Exact footprint of the fix**: the steps agree iff neither state is at an `Alloc` whose
result label changes (no validity needed). -/
theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ allocLabelUnchanged x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, allocLabelUnchanged, Prod.mk.injEq, fstep_Sb_eq_Sf_iff]

theorem fix_soundness_footprint (x : Input) (_ : Valid x) (hr : allocLabelUnchanged x) :
    Sb x = Sf x :=
  (Sb_eq_Sf_iff x).2 hr

theorem fix_changes_off_footprint (x : Input) (_ : Valid x) (hr : ¬ allocLabelUnchanged x) :
    Sb x ≠ Sf x :=
  fun h => hr ((Sb_eq_Sf_iff x).1 h)

/-- b is inside the changed part: `member ⊆ ¬ allocLabelUnchanged` (`K ⋢ pc ⊔ K'` implies
`K ⋢ K'`). -/
theorem changed_of_member (x : Input) (hb : member x = true) : ¬ allocLabelUnchanged x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member] at hb
  rintro ⟨hc1, -⟩
  simp only [allocLabelChanges] at hc1
  split at hb
  case h_2 => cases hb
  rename_i K K' hops
  simp only [sizeLabelHidden, Bool.and_eq_true, Bool.not_eq_true'] at hb
  simp only [hops, Bool.not_eq_false'] at hc1
  rw [flows_trans hc1 (flows_join_right _ _)] at hb
  cases hb.1

/-! ## FS is refuted -/

/-- A high-PC `Alloc` with an `M1` size and an `L` label register: outside b (`M1` flows to the
PC label `H`), but the new pointer's label is `L` under the buggy table and `M1` under the base
one. -/
def fsWitnessState : SState :=
  St [Alloc 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .M1, Atm (Vlab .L) .L] (PAtm 0 .H)

def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

/-- **FS refuted**: a valid input outside b where the steps differ. SSNI_smart holds on it under
both tables, so the change is collateral. -/
theorem fs_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness ∧
      P fsWitness ∧ Pf fsWitness := by
  refine ⟨by simp only [Valid]; decide, by decide, by decide, ?_, ?_⟩ <;>
    simp only [P, Pf, Etna.Holds] <;> decide

end IFC.Claims.OpAlloc_3
