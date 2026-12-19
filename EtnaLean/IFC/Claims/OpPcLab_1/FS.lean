import EtnaLean.IFC.Claims.OpPcLab_1.BS
/-!
# IFC/OpPcLab_1: the footprint of the fix

The two tables' steps differ exactly on a `PcLab r1` that runs (`r1` exists) from a PC whose
label is not `L`: the buggy new PC is labelled `L`, the base one keeps the PC label
(`fstep_eq_iff`). Everything else in the result (memory, stack, the write `Vlab LPC @ L` to `r1`,
the PC index) is the same. `pcLabChanges` is that condition, a pure input condition on the
instruction at the PC, the existence of its target register and the PC label.
-/

namespace IFC.Claims.OpPcLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- The state is at a `PcLab r1` whose target register exists, and its PC label is not `L`. -/
def pcLabChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.PcLab r1) => (registerContent (st_regs st) r1).isSome && pc_lab (st_pc st) != bot
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `PcLab` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => pcLabChanges st1 || pcLabChanges st2

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpPcLab_1.rules st = fstep IFC.Sf.rules st ↔ pcLabChanges st = false := by
  by_cases hb : ∃ r1, SState_instr_lookup st = some (PcLab r1)
  · obtain ⟨r1, hi⟩ := hb
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    rw [fstep_pcLab_Sb hi, fstep_pcLab_Sf hi]
    simp only [pcLabChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi,
      pc_lab, pcLabStep, ← registerUpdate_isSome r r1 (Atm (Vlab LPC) bot)]
    cases registerUpdate r r1 (Atm (Vlab LPC) bot) with
    | none => simp
    | some r' =>
      simp only [Option.map_some, Option.some.injEq, SState.St.injEq, PAtm.injEq, true_and,
        Option.isSome_some, Bool.true_and, bne_eq_false_iff_eq]
      exact eq_comm
  · have hb' : ∀ r1, SState_instr_lookup st ≠ some (PcLab r1) := fun r1 h => hb ⟨r1, h⟩
    rw [fstep_eq_of_not_pcLab hb', iff_true_left rfl]
    unfold pcLabChanges
    split
    · rename_i r1 h; exact absurd h (hb' r1)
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

/-- b ⊆ ¬r: every member is at a changed step (already in its first state: a PC label that does
not flow to `lab` is not `L`). -/
theorem member_stepChanged (x : Input) (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨r1, _, hi, _, hhigh, hr1, _, _⟩ := member_spec h
  have hne : (pc_lab (st_pc st1) != bot) = true := by
    rw [bne_iff_ne]; intro he; rw [he, Lib.flows_bot] at hhigh; cases hhigh
  simp only [hasRegister] at hr1
  simp [stepChanged, pcLabChanges, hi, hr1, hne]

end IFC.Claims.OpPcLab_1
