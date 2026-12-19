import EtnaLean.IFC.Claims.OpNop_1.Pred
/-!
# IFC/OpNop_1: one step under the buggy and the base table

The two tables differ only in the PC label of `OpNop` (no side condition, no result label, in
both):
- buggy (`IFC.Sb_OpNop_1.rules`): the new PC is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it keeps the PC label (`LabPC`).

So a `Nop` step is `nopStep pcl st` under either table (`fstep_nop_Sb`, `fstep_nop_Sf`): the
state with its PC index advanced by one and its PC labelled `pcl`, everything else unchanged.
-/

namespace IFC.Claims.OpNop_1
open IFC Etna Instr Ptr_atom SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpNop_1.rules st1, fstep IFC.Sb_OpNop_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The result of a `Nop` step whose rule gives the PC label `pcl`. -/
def nopStep (pcl : Label) : SState → SState
  | St im μ σ r (PAtm j _) => St im μ σ r (PAtm (j + 1) pcl)

/-- Unfold a `Nop` step, given the rule's value at the state's PC label. -/
theorem fstep_nop {t : table} {st : SState} {pcl : Label}
    (hrt : run_tmr t .OpNop #v[] (pc_lab (st_pc st)) = some (none, pcl))
    (h : atNop st = true) : fstep t st = some (nopStep pcl st) := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [atNop, beq_iff_eq] at h
  simp only [st_pc, pc_lab] at hrt
  simp only [fstep, h, Option.bind_eq_bind, Option.bind_some, hrt, nopStep]

theorem fstep_nop_Sb {st : SState} (h : atNop st = true) :
    fstep IFC.Sb_OpNop_1.rules st = some (nopStep bot st) :=
  fstep_nop rfl h

theorem fstep_nop_Sf {st : SState} (h : atNop st = true) :
    fstep IFC.Sf.rules st = some (nopStep (pc_lab (st_pc st)) st) :=
  fstep_nop rfl h

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_nop {st : SState} (h : atNop st = false) :
    fstep IFC.Sb_OpNop_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [atNop, SState_instr_lookup, instr_lookup, st_imem, st_pc, beq_eq_false_iff_ne] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case Nop => exact absurd hi h
    all_goals
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

end IFC.Claims.OpNop_1
