import EtnaLean.IFC.Claims.OpLab_1.BS
/-!
# IFC/OpLab_1: the footprint of the fix

The two tables' steps differ exactly on a `Lab r1 r2` that runs (both registers exist) from a PC
whose label is not `L`: the buggy new PC is labelled `L`, the base one keeps the old label
(`fstep_eq_iff`). `labChanges` is that condition, a pure input condition on the instruction at the
PC, the register file's length and the PC label.
-/

namespace IFC.Claims.OpLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- The state is at a `Lab r1 r2` that runs (both registers in range) from a PC labelled other
than `L`. -/
def labChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Lab r1 r2) =>
    regInRange (st_regs st) r1 && regInRange (st_regs st) r2 && pc_lab (st_pc st) != bot
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `Lab` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => labChanges st1 || labChanges st2

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpLab_1.rules st = fstep IFC.Sf.rules st ↔ labChanges st = false := by
  by_cases hb : ∃ r1 r2, SState_instr_lookup st = some (Lab r1 r2)
  · obtain ⟨r1, r2, hi⟩ := hb
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    rw [fstep_lab_Sb hi, fstep_lab_Sf hi]
    simp only [labChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, pc_lab, hi]
    cases h1 : regInRange r r1 with
    | false =>
      have hc : registerContent r r1 = none := by
        cases hc : registerContent r r1 with
        | none => rfl
        | some a => rw [(regInRange_iff r r1).2 ⟨a, hc⟩] at h1; cases h1
      simp [labStep, hc]
    | true =>
      obtain ⟨⟨v, K⟩, hc⟩ := (regInRange_iff r r1).1 h1
      cases h2 : regInRange r r2 with
      | false => simp [labStep, hc, registerUpdate_of_not_inRange _ h2]
      | true =>
        simp only [labStep, hc, registerUpdate_of_inRange _ h2, Option.map_some, bugPcLab, id,
          Option.some.injEq, SState.St.injEq, Ptr_atom.PAtm.injEq, true_and, Bool.true_and,
          bne_eq_false_iff_eq]
        exact eq_comm
  · have hb' : ∀ r1 r2, SState_instr_lookup st ≠ some (Lab r1 r2) :=
      fun r1 r2 h => hb ⟨r1, r2, h⟩
    rw [fstep_eq_of_not_lab hb', iff_true_left rfl]
    unfold labChanges
    split
    · rename_i r1 r2 h; exact absurd h (hb' r1 r2)
    · rfl

theorem footprint_eq (x : Input) (h : stepChanged x = false) : Sb x = Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_false_iff] at h
  simp only [Sb, Sf, (fstep_eq_iff st1).2 h.1, (fstep_eq_iff st2).2 h.2]

theorem footprint_ne (x : Input) (h : stepChanged x = true) : Sb x ≠ Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_true] at h
  intro he
  simp only [Sb, Sf, Prod.mk.injEq] at he
  rcases h with h | h
  · rw [(fstep_eq_iff st1).1 he.1] at h; cases h
  · rw [(fstep_eq_iff st2).1 he.2] at h; cases h

/-- FS under the footprint hypothesis. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → member x = false → stepChanged x = false → Sb x = Sf x :=
  fun x _ _ h => footprint_eq x h

/-- b ⊆ ¬r: every member is at a changed step (already in its first state): its PC is not
observable, so its label is not `L`. -/
theorem member_stepChanged (x : Input) (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨r1, r2, hhigh, e1, _, _⟩ := member_spec h
  obtain ⟨hi, h1, h2⟩ := labEnabled_spec e1
  have hpc : (pc_lab (st_pc st1) != bot) = true := by
    rw [bne_iff_ne]; intro he; rw [he, Lib.flows_bot] at hhigh; cases hhigh
  simp [stepChanged, labChanges, hi, h1, h2, hpc]

end IFC.Claims.OpLab_1
