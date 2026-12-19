import EtnaLean.IFC.Claims.OpBCall_2.Pred
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpBCall_2: one step under the buggy and the base table

The two tables differ only in the result label of `OpBCall`, which is the return label of the
pushed stack frame (side condition `TRUE`, new PC label `Lab1 ⊔ LabPC`, in both):
- buggy (`IFC.Sb_OpBCall_2.rules`): the return label is `Lab2` (the label `K` of the label
  argument);
- base (`IFC.Sf.rules`): it is `Lab2 ⊔ LabPC` (`K ⊔ LPC`).

So `fstep` agrees on every instruction but `BCall` (`fstep_eq_of_not_BCall`), and a `BCall`
whose operands have the right shapes steps under both tables (`fstep_Sb_BCall`,
`fstep_Sf_BCall`), to states that differ only in the return label of the pushed frame.
-/

namespace IFC.Claims.OpBCall_2
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBCall_2.rules st1, fstep IFC.Sb_OpBCall_2.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_Sb_BCall (Ll K LPC : Label) :
    run_tmr IFC.Sb_OpBCall_2.rules OpBCall #v[Ll, K] LPC = some (some K, join Ll LPC) := rfl

theorem run_tmr_Sf_BCall (Ll K LPC : Label) :
    run_tmr IFC.Sf.rules OpBCall #v[Ll, K] LPC = some (some (join K LPC), join Ll LPC) := rfl

/-- The state after a `BCall` to `addr`: the pushed frame returns to `j + 1` at label `rl`,
saves the registers, and the PC label is `Ll ⊔ LPC`; the registers are unchanged. -/
def bcallState (im : imem) (μ : memory) (σ : Stack) (regs : regSet) (j : Int) (LPC : Label)
    (r3 : regId) (addr : Int) (B Ll rl : Label) : SState :=
  St im μ (.ST (SF (PAtm (j + 1) rl) regs r3 B :: unStack σ)) regs (PAtm addr (join Ll LPC))

/-- `fstep` at a `BCall` whose target register holds an integer and whose label register holds
a label, under the buggy table: the pushed frame's return label is `K` alone. -/
theorem fstep_Sb_BCall {im : imem} {μ : memory} {σ : Stack} {regs : regSet} {j LPC r1 r2 r3}
    {addr Ll B K} (hi : nth_error_Z im j = some (BCall r1 r2 r3))
    (h1 : registerContent regs r1 = some (Atm (Vint addr) Ll))
    (h2 : registerContent regs r2 = some (Atm (Vlab B) K)) :
    fstep IFC.Sb_OpBCall_2.rules (St im μ σ regs (PAtm j LPC)) =
      some (bcallState im μ σ regs j LPC r3 addr B Ll K) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, h1, h2, run_tmr_Sb_BCall, bcallState]

/-- The same under the base table: the return label is `K ⊔ LPC`. -/
theorem fstep_Sf_BCall {im : imem} {μ : memory} {σ : Stack} {regs : regSet} {j LPC r1 r2 r3}
    {addr Ll B K} (hi : nth_error_Z im j = some (BCall r1 r2 r3))
    (h1 : registerContent regs r1 = some (Atm (Vint addr) Ll))
    (h2 : registerContent regs r2 = some (Atm (Vlab B) K)) :
    fstep IFC.Sf.rules (St im μ σ regs (PAtm j LPC)) =
      some (bcallState im μ σ regs j LPC r3 addr B Ll (join K LPC)) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, h1, h2, run_tmr_Sf_BCall, bcallState]

/-- The tables agree on every opcode but `OpBCall`, so on every other instruction the step is the
same. -/
theorem fstep_eq_of_not_BCall {st : SState}
    (h : ∀ r1 r2 r3, SState_instr_lookup st ≠ some (BCall r1 r2 r3)) :
    fstep IFC.Sb_OpBCall_2.rules st = fstep IFC.Sf.rules st := by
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

/-- `K ⊔ LPC = K` exactly when `LPC ⊑ K`. -/
theorem join_eq_left_iff (K LPC : Label) : join K LPC = K ↔ flows LPC K = true := by
  cases K <;> cases LPC <;> decide

end IFC.Claims.OpBCall_2
