import EtnaLean.IFC.Claims.OpLab_1.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpLab_1: one step under the buggy and the base table

The two tables differ only in the PC result label of `OpLab` (side condition `TRUE`, result label
`BOT`, in both):
- buggy (`IFC.Sb_OpLab_1.rules`): the new PC is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it keeps the old PC label `LabPC`.

So a `Lab` step is `labStep pcLab …` under either table (`fstep_lab_Sb`, `fstep_lab_Sf`), where
`pcLab` gives the new PC label from the old one.
-/

namespace IFC.Claims.OpLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpLab_1.rules st1, fstep IFC.Sb_OpLab_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The buggy PC label after a `Lab`: `L`, whatever the PC label before. -/
def bugPcLab (_ : Label) : Label := bot

/-- A `Lab r1 r2` step under a table whose `Lab` rule is `≪ TRUE , BOT , e ≫`, where `e`
evaluates to `pcLab LPC`: write `Vlab K @ L` (K the label of `r1`) to `r2`, advance the PC. -/
def labStep (pcLab : Label → Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int)
    (LPC : Label) (r1 r2 : regId) : Option SState :=
  match registerContent r r1 with
  | some (Atm _ K) =>
    (registerUpdate r r2 (Atm (Vlab K) bot)).map fun r' => St im μ σ r' (PAtm (j + 1) (pcLab LPC))
  | none => none

/-- Unfold a `Lab` step to `labStep`, given the rule's value. -/
theorem fstep_lab {t : table} {pcLab : Label → Label} {im : imem} {μ : memory} {σ : Stack}
    {r : regSet} {j : Int} {LPC : Label} {r1 r2 : regId}
    (hrt : run_tmr t .OpLab #v[] LPC = some (some bot, pcLab LPC))
    (hi : nth_error_Z im j = some (Lab r1 r2)) :
    fstep t (St im μ σ r (PAtm j LPC)) = labStep pcLab im μ σ r j LPC r1 r2 := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, labStep]
  cases registerContent r r1 with
  | none => rfl
  | some a =>
    obtain ⟨v, K⟩ := a
    simp only [hrt]
    cases registerUpdate r r2 (Atm (Vlab K) bot) <;> rfl

theorem fstep_lab_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} (hi : nth_error_Z im j = some (Lab r1 r2)) :
    fstep IFC.Sb_OpLab_1.rules (St im μ σ r (PAtm j LPC)) =
      labStep bugPcLab im μ σ r j LPC r1 r2 :=
  fstep_lab rfl hi

theorem fstep_lab_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} (hi : nth_error_Z im j = some (Lab r1 r2)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = labStep id im μ σ r j LPC r1 r2 :=
  fstep_lab rfl hi

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_lab {st : SState}
    (h : ∀ r1 r2, SState_instr_lookup st ≠ some (Lab r1 r2)) :
    fstep IFC.Sb_OpLab_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case Lab r1 r2 => exact absurd hi (h r1 r2)
    all_goals
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

/-! ## Registers -/

/-- `regInRange` (the blind predicate's index check) is exactly "the register exists". -/
theorem regInRange_iff (rs : regSet) (r : regId) :
    regInRange rs r = true ↔ ∃ a, registerContent rs r = some a := by
  rw [registerContent, Lib.nth_error_Z_some_iff]
  simp [regInRange]

/-- `regInRange` with the `Nat` index the list operations use. (`omega` does not see through a
variable of type `regId`, so this goes through `Int.toNat_lt`.) -/
theorem regInRange_toNat (rs : regSet) (r : regId) :
    regInRange rs r = true ↔ 0 ≤ r ∧ r.toNat < rs.length := by
  simp only [regInRange, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h0, hl⟩; exact ⟨h0, (Int.toNat_lt h0).2 hl⟩
  · rintro ⟨h0, hl⟩; exact ⟨h0, (Int.toNat_lt h0).1 hl⟩

/-- Writing a register in range succeeds, with `List.set` at `r.toNat`. -/
theorem registerUpdate_of_inRange {rs : regSet} {r : regId} (a : Atom)
    (h : regInRange rs r = true) : registerUpdate rs r a = some (rs.set r.toNat a) := by
  simp only [registerUpdate, Lib.update_list_Z_eq, (regInRange_toNat rs r).1 h, and_self, ite_true]

/-- Writing a register out of range fails. -/
theorem registerUpdate_of_not_inRange {rs : regSet} {r : regId} (a : Atom)
    (h : regInRange rs r = false) : registerUpdate rs r a = none := by
  have hc : ¬ (0 ≤ r ∧ r.toNat < rs.length) := fun hc => by
    rw [← regInRange_toNat] at hc; rw [hc] at h; cases h
  simp only [registerUpdate, Lib.update_list_Z_eq, hc, ite_false]

end IFC.Claims.OpLab_1
