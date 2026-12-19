import EtnaLean.IFC.Claims.OpPSetOff_2.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpPSetOff_2: one step under the buggy and the base table

The two tables differ only in the result label of `OpPSetOff` (side condition `TRUE`, PC label
`LabPC`, in both):
- buggy (`IFC.Sb_OpPSetOff_2.rules`): the new pointer is labelled `Lab1` (`K1`, the pointer's
  label);
- base (`IFC.Sf.rules`): it is labelled `JOIN Lab1 Lab2` (`join K1 K2`, `K2` the offset's label).

So a `PSetOff` step is `pSetOffStep … resLab` under either table (`fstep_pSetOff_Sb`,
`fstep_pSetOff_Sf`), where `resLab K1 K2` is the result label.
-/

namespace IFC.Claims.OpPSetOff_2
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpPSetOff_2.rules st1, fstep IFC.Sb_OpPSetOff_2.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The buggy result label of a `PSetOff`: the pointer's label only. -/
def bugLab (K1 _ : Label) : Label := K1

/-- The registers after `PSetOff r1 r2 r3`, where `resLab K1 K2` labels the new pointer (`K1`
the pointer's label, `K2` the offset's), or `none` when the step is stuck. -/
def pSetOffRegs (resLab : Label → Label → Label) (r : regSet) (r1 r2 r3 : regId) :
    Option regSet :=
  match registerContent r r1, registerContent r r2 with
  | some (Atm (Vptr (Ptr fp _)) K1), some (Atm (Vint n) K2) =>
    registerUpdate r r3 (Atm (Vptr (Ptr fp n)) (resLab K1 K2))
  | _, _ => none

/-- A `PSetOff` step under a table whose `PSetOff` rule is `≪ TRUE , e , LabPC ≫`, where `e`
evaluates to `resLab K1 K2`. -/
def pSetOffStep (resLab : Label → Label → Label) (im : imem) (μ : memory) (σ : Stack)
    (r : regSet) (j : Int) (LPC : Label) (r1 r2 r3 : regId) : Option SState :=
  (pSetOffRegs resLab r r1 r2 r3).map fun r' => St im μ σ r' (PAtm (j + 1) LPC)

/-- Unfold a `PSetOff` step to `pSetOffStep`, given the rule's value on every pair of labels. -/
theorem fstep_pSetOff {t : table} {resLab : Label → Label → Label} {im : imem} {μ : memory}
    {σ : Stack} {r : regSet} {j : Int} {LPC : Label} {r1 r2 r3 : regId}
    (hrt : ∀ K1 K2, run_tmr t .OpPSetOff #v[K1, K2] LPC = some (some (resLab K1 K2), LPC))
    (hi : nth_error_Z im j = some (PSetOff r1 r2 r3)) :
    fstep t (St im μ σ r (PAtm j LPC)) = pSetOffStep resLab im μ σ r j LPC r1 r2 r3 := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, pSetOffStep, pSetOffRegs]
  cases registerContent r r1 with
  | none => rfl
  | some a1 =>
    obtain ⟨v1, K1⟩ := a1
    cases v1 with
    | Vptr p =>
      obtain ⟨fp, off⟩ := p
      cases registerContent r r2 with
      | none => rfl
      | some a2 =>
        obtain ⟨v2, K2⟩ := a2
        cases v2 with
        | Vint n =>
          simp only [hrt]
          cases registerUpdate r r3 (Atm (Vptr (Ptr fp n)) (resLab K1 K2)) <;> rfl
        | _ => rfl
    | _ => cases registerContent r r2 <;> rfl

theorem fstep_pSetOff_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 r3 : regId} (hi : nth_error_Z im j = some (PSetOff r1 r2 r3)) :
    fstep IFC.Sb_OpPSetOff_2.rules (St im μ σ r (PAtm j LPC)) =
      pSetOffStep bugLab im μ σ r j LPC r1 r2 r3 :=
  fstep_pSetOff (fun _ _ => rfl) hi

theorem fstep_pSetOff_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 r3 : regId} (hi : nth_error_Z im j = some (PSetOff r1 r2 r3)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      pSetOffStep join im μ σ r j LPC r1 r2 r3 :=
  fstep_pSetOff (fun _ _ => rfl) hi

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_pSetOff {st : SState}
    (h : ∀ r1 r2 r3, SState_instr_lookup st ≠ some (PSetOff r1 r2 r3)) :
    fstep IFC.Sb_OpPSetOff_2.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case PSetOff r1 r2 r3 => exact absurd hi (h r1 r2 r3)
    all_goals
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

end IFC.Claims.OpPSetOff_2
