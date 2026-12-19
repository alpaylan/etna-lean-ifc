import EtnaLean.IFC.Claims.OpNop_1.BS
/-!
# IFC/OpNop_1: the footprint of the fix

The two tables' steps differ exactly on a `Nop` under a PC label other than `L`: the buggy step
labels the new PC `L`, the base step keeps the old label (`fstep_eq_iff`). `nopChanges` is that
condition, a pure input condition on the instruction at the PC and the PC label.
-/

namespace IFC.Claims.OpNop_1
open IFC Etna Instr Ptr_atom SState

/-- The state is at a `Nop` and its PC label is not `L`. -/
def nopChanges (st : SState) : Bool := atNop st && pc_lab (st_pc st) != bot

/-- The footprint r is `stepChanged = false`: neither state is at a changed `Nop` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => nopChanges st1 || nopChanges st2

theorem nopStep_eq_iff (st : SState) :
    nopStep bot st = nopStep (pc_lab (st_pc st)) st ↔ pc_lab (st_pc st) = bot := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [nopStep, st_pc, pc_lab, SState.St.injEq, Ptr_atom.PAtm.injEq, true_and]
  exact eq_comm

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpNop_1.rules st = fstep IFC.Sf.rules st ↔ nopChanges st = false := by
  cases h : atNop st
  · simp [nopChanges, h, fstep_eq_of_not_nop h]
  · simp [nopChanges, h, fstep_nop_Sb h, fstep_nop_Sf h, nopStep_eq_iff]

/-- Outside the footprint the two tables step alike (no validity needed). -/
theorem footprint_eq {x : Input} (h : stepChanged x = false) : Sb x = Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_false_iff] at h
  simp only [Sb, Sf, (fstep_eq_iff st1).2 h.1, (fstep_eq_iff st2).2 h.2]

/-- Inside the footprint they step differently (no validity needed). -/
theorem footprint_ne {x : Input} (h : stepChanged x = true) : Sb x ≠ Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_true] at h
  simp only [Sb, Sf, ne_eq, Prod.mk.injEq]
  rintro ⟨e1, e2⟩
  rcases h with h | h
  · simp [(fstep_eq_iff st1).1 e1] at h
  · simp [(fstep_eq_iff st2).1 e2] at h

/-- **FS, RESTRICTED** to the complement of the footprint. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → member x = false → stepChanged x = false → Sb x = Sf x :=
  fun _ _ _ h => footprint_eq h

/-- b ⊆ ¬r: a member's first state is at a `Nop` under an unobservable, hence non-`L`, PC. -/
theorem member_stepChanged {x : Input} (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, _⟩, hh⟩, _⟩ := h
  have hne : pc_lab (st_pc st1) ≠ bot := by
    intro e
    simp [pcHigh, is_low_SState, e, Lib.flows_bot] at hh
  simp [stepChanged, nopChanges, h1, hne]

end IFC.Claims.OpNop_1
