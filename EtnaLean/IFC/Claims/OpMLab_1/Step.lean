import EtnaLean.IFC.Claims.OpMLab_1.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpMLab_1: one step under the buggy and the base table

The two tables differ only in the result label of `OpMLab` (side condition `TRUE`, PC label
`LabPC`, in both):
- buggy (`IFC.Sb_OpMLab_1.rules`): the result is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it is labelled `Lab1`, the label `K` of the pointer in `r1`.

So an `MLab` step is `mlabStep … resLab` under either table (`fstep_mlab_Sb`, `fstep_mlab_Sf`),
where `resLab K C` gives the result label from the pointer label `K` and the frame label `C`.
-/

namespace IFC.Claims.OpMLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpMLab_1.rules st1, fstep IFC.Sb_OpMLab_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The buggy result label of an `MLab`: `L`, whatever the labels. -/
def bugLab (_ _ : Label) : Label := bot

/-- The base result label of an `MLab`: the pointer's label `K`. -/
def baseLab (K _ : Label) : Label := K

/-- The registers after `MLab r1 r2`, where `resLab K C` is the result label, or `none` when the
step is stuck. -/
def mlabRegs (resLab : Label → Label → Label) (μ : memory) (r : regSet) (r1 r2 : regId) :
    Option regSet :=
  match registerContent r r1 with
  | some (Atm (Vptr p) K) =>
    match mlab μ p with
    | some C => registerUpdate r r2 (Atm (Vlab C) (resLab K C))
    | none => none
  | _ => none

/-- An `MLab` step under a table whose `MLab` rule is `≪ TRUE , e , LabPC ≫`, where `e`
evaluates to `resLab K C`. -/
def mlabStep (resLab : Label → Label → Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet)
    (j : Int) (LPC : Label) (r1 r2 : regId) : Option SState :=
  (mlabRegs resLab μ r r1 r2).map fun r' => St im μ σ r' (PAtm (j + 1) LPC)

/-- Unfold an `MLab` step to `mlabStep`, given the rule's value on every pair of labels. -/
theorem fstep_mlab {t : table} {resLab : Label → Label → Label} {im : imem} {μ : memory}
    {σ : Stack} {r : regSet} {j : Int} {LPC : Label} {r1 r2 : regId}
    (hrt : ∀ K C, run_tmr t .OpMLab #v[K, C] LPC = some (some (resLab K C), LPC))
    (hi : nth_error_Z im j = some (MLab r1 r2)) :
    fstep t (St im μ σ r (PAtm j LPC)) = mlabStep resLab im μ σ r j LPC r1 r2 := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, mlabStep, mlabRegs]
  cases registerContent r r1 with
  | none => rfl
  | some a1 =>
    obtain ⟨v, K⟩ := a1
    cases v with
    | Vint _ => rfl
    | Vlab _ => rfl
    | Vptr p =>
      simp only
      cases mlab μ p with
      | none => rfl
      | some C =>
        simp only [Option.bind_some, hrt]
        cases registerUpdate r r2 (Atm (Vlab C) (resLab K C)) <;> rfl

theorem fstep_mlab_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} (hi : nth_error_Z im j = some (MLab r1 r2)) :
    fstep IFC.Sb_OpMLab_1.rules (St im μ σ r (PAtm j LPC)) =
      mlabStep bugLab im μ σ r j LPC r1 r2 :=
  fstep_mlab (fun _ _ => rfl) hi

theorem fstep_mlab_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} (hi : nth_error_Z im j = some (MLab r1 r2)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = mlabStep baseLab im μ σ r j LPC r1 r2 :=
  fstep_mlab (fun _ _ => rfl) hi

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_mlab {st : SState}
    (h : ∀ r1 r2, SState_instr_lookup st ≠ some (MLab r1 r2)) :
    fstep IFC.Sb_OpMLab_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case MLab r1 r2 => exact absurd hi (h r1 r2)
    all_goals
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

end IFC.Claims.OpMLab_1
