import EtnaLean.IFC.Claims.OpPcLab_1.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpPcLab_1: one step under the buggy and the base table

The two tables differ only in the PC label of `OpPcLab` (side condition `TRUE`, result label
`BOT`, in both):
- buggy (`IFC.Sb_OpPcLab_1.rules`): the new PC is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it keeps the current PC label (`LabPC`).

So a `PcLab` step is `pcLabStep newPcLab …` under either table (`fstep_pcLab_Sb`,
`fstep_pcLab_Sf`), where `newPcLab` is the label of the new PC.
-/

namespace IFC.Claims.OpPcLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpPcLab_1.rules st1, fstep IFC.Sb_OpPcLab_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- A `PcLab r1` step from PC `(j, LPC)`: register `r1` gets `Vlab LPC` labelled `L`, and the new
PC is `(j + 1, newPcLab)`; `none` when `r1` does not exist. -/
def pcLabStep (newPcLab : Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int)
    (LPC : Label) (r1 : regId) : Option SState :=
  (registerUpdate r r1 (Atm (Vlab LPC) bot)).map fun r' => St im μ σ r' (PAtm (j + 1) newPcLab)

/-- Unfold a `PcLab` step to `pcLabStep`, given the rule's value. -/
theorem fstep_pcLab {t : table} {newPcLab : Label} {im : imem} {μ : memory} {σ : Stack}
    {r : regSet} {j : Int} {LPC : Label} {r1 : regId}
    (hrt : run_tmr t .OpPcLab #v[] LPC = some (some bot, newPcLab))
    (hi : nth_error_Z im j = some (PcLab r1)) :
    fstep t (St im μ σ r (PAtm j LPC)) = pcLabStep newPcLab im μ σ r j LPC r1 := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, pcLabStep, hrt, pc_lab]
  cases registerUpdate r r1 (Atm (Vlab LPC) bot) <;> rfl

theorem fstep_pcLab_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 : regId} (hi : nth_error_Z im j = some (PcLab r1)) :
    fstep IFC.Sb_OpPcLab_1.rules (St im μ σ r (PAtm j LPC)) = pcLabStep bot im μ σ r j LPC r1 :=
  fstep_pcLab rfl hi

theorem fstep_pcLab_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 : regId} (hi : nth_error_Z im j = some (PcLab r1)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = pcLabStep LPC im μ σ r j LPC r1 :=
  fstep_pcLab rfl hi

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_pcLab {st : SState}
    (h : ∀ r1, SState_instr_lookup st ≠ some (PcLab r1)) :
    fstep IFC.Sb_OpPcLab_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case PcLab r1 => exact absurd hi (h r1)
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

end IFC.Claims.OpPcLab_1
