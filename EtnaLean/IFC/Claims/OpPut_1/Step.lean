import EtnaLean.IFC.Claims.OpPut_1.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpPut_1: one step under the buggy and the base table

The two tables differ only in the PC label of `OpPut` (side condition `TRUE`, result label
`BOT`, in both):
- buggy (`IFC.Sb_OpPut_1.rules`): the new PC is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it keeps the current PC label (`LabPC`).

So a `Put x r1` step is `putStep newPcLab …` under either table (`fstep_put_Sb`,
`fstep_put_Sf`), where `newPcLab` is the label of the new PC.
-/

namespace IFC.Claims.OpPut_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpPut_1.rules st1, fstep IFC.Sb_OpPut_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- A `Put x r1` step from PC index `j`: register `r1` gets `Vint x` labelled `L`, and the new
PC is `(j + 1, newPcLab)`; `none` when `r1` does not exist. -/
def putStep (newPcLab : Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int)
    (x : Int) (r1 : regId) : Option SState :=
  (registerUpdate r r1 (Atm (Vint x) bot)).map fun r' => St im μ σ r' (PAtm (j + 1) newPcLab)

/-- Unfold a `Put` step to `putStep`, given the rule's value. -/
theorem fstep_put {t : table} {newPcLab : Label} {im : imem} {μ : memory} {σ : Stack}
    {r : regSet} {j : Int} {LPC : Label} {x : Int} {r1 : regId}
    (hrt : run_tmr t .OpPut #v[] LPC = some (some bot, newPcLab))
    (hi : nth_error_Z im j = some (Put x r1)) :
    fstep t (St im μ σ r (PAtm j LPC)) = putStep newPcLab im μ σ r j x r1 := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, putStep, hrt]
  cases registerUpdate r r1 (Atm (Vint x) bot) <;> rfl

theorem fstep_put_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {x : Int} {r1 : regId} (hi : nth_error_Z im j = some (Put x r1)) :
    fstep IFC.Sb_OpPut_1.rules (St im μ σ r (PAtm j LPC)) = putStep bot im μ σ r j x r1 :=
  fstep_put rfl hi

theorem fstep_put_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {x : Int} {r1 : regId} (hi : nth_error_Z im j = some (Put x r1)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = putStep LPC im μ σ r j x r1 :=
  fstep_put rfl hi

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_put {st : SState}
    (h : ∀ x r1, SState_instr_lookup st ≠ some (Put x r1)) :
    fstep IFC.Sb_OpPut_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case Put x r1 => exact absurd hi (h x r1)
    all_goals
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

/-- A register update succeeds exactly when the register exists. -/
theorem registerUpdate_isSome (r : regSet) (i : regId) (a : Atom) :
    (registerUpdate r i a).isSome = (registerContent r i).isSome := by
  simp only [registerUpdate, registerContent, Lib.update_list_Z_eq, Lib.nth_error_Z_eq]
  by_cases h0 : 0 ≤ i
  · by_cases hlt : i.toNat < r.length
    · simp [h0, hlt]
    · simp [h0, hlt]
  · simp [h0]

/-- Writing an existing register succeeds. -/
theorem registerUpdate_some {r : regSet} {i : regId} (a : Atom)
    (h : (registerContent r i).isSome = true) : ∃ r', registerUpdate r i a = some r' :=
  Option.isSome_iff_exists.1 (by rw [registerUpdate_isSome]; exact h)

end IFC.Claims.OpPut_1
