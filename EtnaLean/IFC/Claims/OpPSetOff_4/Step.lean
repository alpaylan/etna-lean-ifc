import EtnaLean.IFC.Claims.OpPSetOff_4.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpPSetOff_4: one step under the buggy and the base table

The two tables differ only in the PC label of `OpPSetOff` (side condition `TRUE`, result label
`JOIN Lab1 Lab2`, in both):
- buggy (`IFC.Sb_OpPSetOff_4.rules`): the new PC is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it keeps the current PC label (`LabPC`).

So a `PSetOff` step whose operands have the right shape is `pSetOffStep newPcLab …` under either
table (`fstep_pSetOff_Sb`, `fstep_pSetOff_Sf`), where `newPcLab` is the label of the new PC.
-/

namespace IFC.Claims.OpPSetOff_4
open IFC Etna Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpPSetOff_4.rules st1, fstep IFC.Sb_OpPSetOff_4.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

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

/-- A `PSetOff _ _ r3` step from PC index `j`, with pointer frame `fp`, new offset `n` and result
label `rl`: register `r3` gets `Vptr (Ptr fp n) @ rl`, and the new PC is `(j + 1, newPcLab)`;
`none` when `r3` does not exist. -/
def pSetOffStep (newPcLab : Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int)
    (r3 : regId) (fp : mframe) (n : Int) (rl : Label) : Option SState :=
  (registerUpdate r r3 (Atm (Vptr (Ptr fp n)) rl)).map fun r' => St im μ σ r' (PAtm (j + 1) newPcLab)

/-- Unfold a `PSetOff` step with well-shaped operands to `pSetOffStep`, given the rule's value. -/
theorem fstep_pSetOff {t : table} {newPcLab : Label} {im : imem} {μ : memory} {σ : Stack}
    {r : regSet} {j : Int} {LPC : Label} {r1 r2 r3 : regId} {fp : mframe} {o n : Int}
    {K1 K2 : Label}
    (hrt : run_tmr t .OpPSetOff #v[K1, K2] LPC = some (some (join K1 K2), newPcLab))
    (hi : nth_error_Z im j = some (PSetOff r1 r2 r3))
    (h1 : registerContent r r1 = some (Atm (Vptr (Ptr fp o)) K1))
    (h2 : registerContent r r2 = some (Atm (Vint n) K2)) :
    fstep t (St im μ σ r (PAtm j LPC)) =
      pSetOffStep newPcLab im μ σ r j r3 fp n (join K1 K2) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, pSetOffStep, h1, h2, hrt, pc_lab]
  cases registerUpdate r r3 (Atm (Vptr (Ptr fp n)) (join K1 K2)) <;> rfl

theorem fstep_pSetOff_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 r3 : regId} {fp : mframe} {o n : Int} {K1 K2 : Label}
    (hi : nth_error_Z im j = some (PSetOff r1 r2 r3))
    (h1 : registerContent r r1 = some (Atm (Vptr (Ptr fp o)) K1))
    (h2 : registerContent r r2 = some (Atm (Vint n) K2)) :
    fstep IFC.Sb_OpPSetOff_4.rules (St im μ σ r (PAtm j LPC)) =
      pSetOffStep bot im μ σ r j r3 fp n (join K1 K2) :=
  fstep_pSetOff rfl hi h1 h2

theorem fstep_pSetOff_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 r3 : regId} {fp : mframe} {o n : Int} {K1 K2 : Label}
    (hi : nth_error_Z im j = some (PSetOff r1 r2 r3))
    (h1 : registerContent r r1 = some (Atm (Vptr (Ptr fp o)) K1))
    (h2 : registerContent r r2 = some (Atm (Vint n) K2)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      pSetOffStep LPC im μ σ r j r3 fp n (join K1 K2) :=
  fstep_pSetOff rfl hi h1 h2

/-- The operand shapes `psetoffOperandsOk` checks, as equations. -/
theorem psetoffOperandsOk_iff {rs : regSet} {r1 r2 r3 : regId} :
    psetoffOperandsOk rs r1 r2 r3 = true ↔
      (∃ p K1, registerContent rs r1 = some (Atm (Vptr p) K1)) ∧
      (∃ n K2, registerContent rs r2 = some (Atm (Vint n) K2)) ∧
      (registerContent rs r3).isSome = true := by
  unfold psetoffOperandsOk
  split <;> split <;> simp_all

/-- On a state not at a `PSetOff` whose operands have the right shape, the two tables step
alike (both are stuck on a badly shaped `PSetOff`). -/
theorem fstep_eq_of_not_pSetOff {st : SState}
    (h : ∀ r1 r2 r3, SState_instr_lookup st = some (PSetOff r1 r2 r3) →
      psetoffOperandsOk (st_regs st) r1 r2 r3 = false) :
    fstep IFC.Sb_OpPSetOff_4.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case PSetOff r1 r2 r3 =>
      have hb := h r1 r2 r3 hi
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
        Option.bind_eq_bind, Option.bind_some]
      unfold psetoffOperandsOk at hb
      split
      · rename_i fp _ K1 n K2 h1 h2
        rw [h1, h2] at hb
        have h3 : (registerContent r r3).isSome = false := by simpa using hb
        have hu : ∀ a, registerUpdate r r3 a = none := fun a =>
          Option.not_isSome_iff_eq_none.1 (by rw [registerUpdate_isSome, h3]; decide)
        simp only [run_tmr]
        simp [hu]
        rfl
      · rfl
    all_goals
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

end IFC.Claims.OpPSetOff_4
