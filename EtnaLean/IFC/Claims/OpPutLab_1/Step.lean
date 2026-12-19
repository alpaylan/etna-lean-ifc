import EtnaLean.IFC.Claims.OpPutLab_1.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpPutLab_1: one step under the buggy and the base table

The two tables differ only in the PC label of `OpPutLab` (side condition `TRUE`, result label
`BOT`, in both):
- buggy (`IFC.Sb_OpPutLab_1.rules`): the new PC is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it keeps the current PC label (`LabPC`).

So a `PutLab l r1` step is `putLabStep newPcLab …` under either table (`fstep_putLab_Sb`,
`fstep_putLab_Sf`), where `newPcLab` is the label of the new PC.
-/

namespace IFC.Claims.OpPutLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpPutLab_1.rules st1, fstep IFC.Sb_OpPutLab_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- A `PutLab l r1` step from PC index `j`: register `r1` gets `Vlab l` labelled `L`, and the
new PC is `(j + 1, newPcLab)`; `none` when `r1` does not exist. -/
def putLabStep (newPcLab : Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int)
    (l : Label) (r1 : regId) : Option SState :=
  (registerUpdate r r1 (Atm (Vlab l) bot)).map fun r' => St im μ σ r' (PAtm (j + 1) newPcLab)

/-- Unfold a `PutLab` step to `putLabStep`, given the rule's value. -/
theorem fstep_putLab {t : table} {newPcLab : Label} {im : imem} {μ : memory} {σ : Stack}
    {r : regSet} {j : Int} {LPC l : Label} {r1 : regId}
    (hrt : run_tmr t .OpPutLab #v[] LPC = some (some bot, newPcLab))
    (hi : nth_error_Z im j = some (PutLab l r1)) :
    fstep t (St im μ σ r (PAtm j LPC)) = putLabStep newPcLab im μ σ r j l r1 := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, putLabStep, hrt]
  cases registerUpdate r r1 (Atm (Vlab l) bot) <;> rfl

theorem fstep_putLab_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC l : Label} {r1 : regId} (hi : nth_error_Z im j = some (PutLab l r1)) :
    fstep IFC.Sb_OpPutLab_1.rules (St im μ σ r (PAtm j LPC)) = putLabStep bot im μ σ r j l r1 :=
  fstep_putLab rfl hi

theorem fstep_putLab_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC l : Label} {r1 : regId} (hi : nth_error_Z im j = some (PutLab l r1)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = putLabStep LPC im μ σ r j l r1 :=
  fstep_putLab rfl hi

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_putLab {st : SState}
    (h : ∀ l r1, SState_instr_lookup st ≠ some (PutLab l r1)) :
    fstep IFC.Sb_OpPutLab_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case PutLab l r1 => exact absurd hi (h l r1)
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

end IFC.Claims.OpPutLab_1
