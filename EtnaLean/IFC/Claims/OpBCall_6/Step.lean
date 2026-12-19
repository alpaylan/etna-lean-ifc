import EtnaLean.IFC.Claims.OpBCall_6.Pred
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpBCall_6: one step under the buggy and the base table

The two tables differ only in the PC label of `OpBCall` (side condition `TRUE`, result label
`Lab2 ⊔ LabPC`, the return label of the pushed frame, in both):
- buggy (`IFC.Sb_OpBCall_6.rules`): the new PC label is `LabPC` (the old PC label `LPC`);
- base (`IFC.Sf.rules`): it is `Lab1 ⊔ LabPC` (`Ll ⊔ LPC`, `Ll` the target's label).

So `fstep` agrees on every instruction but `BCall` (`fstep_eq_of_not_BCall`), and a `BCall`
whose operands have the right shapes steps under both tables (`fstep_Sb_BCall`,
`fstep_Sf_BCall`), to states that differ only in the PC label.
-/

namespace IFC.Claims.OpBCall_6
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBCall_6.rules st1, fstep IFC.Sb_OpBCall_6.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_Sb_BCall (Ll K LPC : Label) :
    run_tmr IFC.Sb_OpBCall_6.rules OpBCall #v[Ll, K] LPC = some (some (join K LPC), LPC) := rfl

theorem run_tmr_Sf_BCall (Ll K LPC : Label) :
    run_tmr IFC.Sf.rules OpBCall #v[Ll, K] LPC = some (some (join K LPC), join Ll LPC) := rfl

/-- The state after a `BCall` to `addr` with new PC label `rpcl`: the pushed frame returns to
`j + 1` at `K ⊔ LPC`, saves the registers, and the registers are unchanged. -/
def bcallState (im : imem) (μ : memory) (σ : Stack) (regs : regSet) (j : Int) (LPC : Label)
    (r3 : regId) (addr : Int) (B K rpcl : Label) : SState :=
  St im μ (.ST (SF (PAtm (j + 1) (join K LPC)) regs r3 B :: unStack σ)) regs (PAtm addr rpcl)

/-- `fstep` at a `BCall` whose target register holds an integer and whose label register holds
a label, under the buggy table: the new PC label is the old one, `LPC`. -/
theorem fstep_Sb_BCall {im : imem} {μ : memory} {σ : Stack} {regs : regSet} {j LPC r1 r2 r3}
    {addr Ll B K} (hi : nth_error_Z im j = some (BCall r1 r2 r3))
    (h1 : registerContent regs r1 = some (Atm (Vint addr) Ll))
    (h2 : registerContent regs r2 = some (Atm (Vlab B) K)) :
    fstep IFC.Sb_OpBCall_6.rules (St im μ σ regs (PAtm j LPC)) =
      some (bcallState im μ σ regs j LPC r3 addr B K LPC) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, h1, h2, run_tmr_Sb_BCall, bcallState]

/-- The same under the base table: the new PC label is `Ll ⊔ LPC`. -/
theorem fstep_Sf_BCall {im : imem} {μ : memory} {σ : Stack} {regs : regSet} {j LPC r1 r2 r3}
    {addr Ll B K} (hi : nth_error_Z im j = some (BCall r1 r2 r3))
    (h1 : registerContent regs r1 = some (Atm (Vint addr) Ll))
    (h2 : registerContent regs r2 = some (Atm (Vlab B) K)) :
    fstep IFC.Sf.rules (St im μ σ regs (PAtm j LPC)) =
      some (bcallState im μ σ regs j LPC r3 addr B K (join Ll LPC)) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, h1, h2, run_tmr_Sf_BCall, bcallState]

/-- The tables agree on every opcode but `OpBCall`, so on every other instruction the step is the
same. -/
theorem fstep_eq_of_not_BCall {st : SState}
    (h : ∀ r1 r2 r3, SState_instr_lookup st ≠ some (BCall r1 r2 r3)) :
    fstep IFC.Sb_OpBCall_6.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some instr =>
    rw [hi] at h
    cases instr
    all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_some]
    case BCall r1 r2 r3 => exact absurd rfl (h r1 r2 r3)
    all_goals rfl

/-- `Ll ⊔ LPC = LPC` exactly when `Ll ⊑ LPC`. -/
theorem join_eq_right_iff (Ll LPC : Label) : join Ll LPC = LPC ↔ flows Ll LPC = true := by
  cases Ll <;> cases LPC <;> decide

end IFC.Claims.OpBCall_6
