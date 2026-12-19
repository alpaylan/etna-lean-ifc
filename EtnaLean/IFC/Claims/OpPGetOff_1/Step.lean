import EtnaLean.IFC.Claims.OpPGetOff_1.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpPGetOff_1: one step under the buggy and the base table

The two tables differ only in the result label of `OpPGetOff` (side condition `TRUE`, PC label
`LabPC`, in both):
- buggy (`IFC.Sb_OpPGetOff_1.rules`): the offset is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it is labelled `Lab1` (`K`, the pointer's label).

So a `PGetOff` step is `pGetOffStep … resLab` under either table (`fstep_pGetOff_Sb`,
`fstep_pGetOff_Sf`), where `resLab K` is the result label.
-/

namespace IFC.Claims.OpPGetOff_1
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpPGetOff_1.rules st1, fstep IFC.Sb_OpPGetOff_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The buggy result label of a `PGetOff`: `L`, whatever the pointer's label. -/
def bugLab (_ : Label) : Label := bot

/-- The registers after `PGetOff r1 r2`, where `resLab K` labels the offset (`K` the pointer's
label), or `none` when the step is stuck. -/
def pGetOffRegs (resLab : Label → Label) (r : regSet) (r1 r2 : regId) : Option regSet :=
  match registerContent r r1 with
  | some (Atm (Vptr (Ptr _ off)) K) => registerUpdate r r2 (Atm (Vint off) (resLab K))
  | _ => none

/-- A `PGetOff` step under a table whose `PGetOff` rule is `≪ TRUE , e , LabPC ≫`, where `e`
evaluates to `resLab K`. -/
def pGetOffStep (resLab : Label → Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet)
    (j : Int) (LPC : Label) (r1 r2 : regId) : Option SState :=
  (pGetOffRegs resLab r r1 r2).map fun r' => St im μ σ r' (PAtm (j + 1) LPC)

/-- Unfold a `PGetOff` step to `pGetOffStep`, given the rule's value on every label. -/
theorem fstep_pGetOff {t : table} {resLab : Label → Label} {im : imem} {μ : memory}
    {σ : Stack} {r : regSet} {j : Int} {LPC : Label} {r1 r2 : regId}
    (hrt : ∀ K, run_tmr t .OpPGetOff #v[K] LPC = some (some (resLab K), LPC))
    (hi : nth_error_Z im j = some (PGetOff r1 r2)) :
    fstep t (St im μ σ r (PAtm j LPC)) = pGetOffStep resLab im μ σ r j LPC r1 r2 := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, pGetOffStep, pGetOffRegs]
  cases registerContent r r1 with
  | none => rfl
  | some a =>
    obtain ⟨v, K⟩ := a
    cases v with
    | Vptr p =>
      obtain ⟨fp, off⟩ := p
      simp only [hrt]
      cases registerUpdate r r2 (Atm (Vint off) (resLab K)) <;> rfl
    | _ => rfl

theorem fstep_pGetOff_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} (hi : nth_error_Z im j = some (PGetOff r1 r2)) :
    fstep IFC.Sb_OpPGetOff_1.rules (St im μ σ r (PAtm j LPC)) =
      pGetOffStep bugLab im μ σ r j LPC r1 r2 :=
  fstep_pGetOff (fun _ => rfl) hi

theorem fstep_pGetOff_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} (hi : nth_error_Z im j = some (PGetOff r1 r2)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = pGetOffStep id im μ σ r j LPC r1 r2 :=
  fstep_pGetOff (fun _ => rfl) hi

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_pGetOff {st : SState}
    (h : ∀ r1 r2, SState_instr_lookup st ≠ some (PGetOff r1 r2)) :
    fstep IFC.Sb_OpPGetOff_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case PGetOff r1 r2 => exact absurd hi (h r1 r2)
    all_goals
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

end IFC.Claims.OpPGetOff_1
