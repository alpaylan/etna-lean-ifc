import EtnaLean.IFC.Claims.OpJump_3.Pred
/-!
# IFC/OpJump_3: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpJump_3.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the PC
label of `Jump`: `Lab1` (buggy) against `JOIN LabPC Lab1` (base). So a `Jump r` through an
integer register `r` steps to the same state under both tables except for the new PC label
(`fstep_jump_Sb`, `fstep_jump_Sf`), and every other state steps the same
(`fstep_Sb_eq_Sf_of_jumpRegister_none`).
-/

namespace IFC.Claims.OpJump_3
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpJump_3.rules st1, fstep IFC.Sb_OpJump_3.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_jump_Sb (l pc : Label) :
    run_tmr IFC.Sb_OpJump_3.rules .OpJump #v[l] pc = some (none, l) := rfl

theorem run_tmr_jump_Sf (l pc : Label) :
    run_tmr IFC.Sf.rules .OpJump #v[l] pc = some (none, join pc l) := rfl

/-- `jumpRegister` names a `Jump` and the integer in its register. -/
theorem jumpRegister_eq_some {st : SState} {a : Int} {l : Label}
    (h : jumpRegister st = some (a, l)) :
    ∃ ra, SState_instr_lookup st = some (Jump ra) ∧
      registerContent (st_regs st) ra = some (Atm (Vint a) l) := by
  unfold jumpRegister at h
  split at h
  · rename_i ra hi
    split at h
    · rename_i a' l' hr
      cases h
      exact ⟨ra, hi, hr⟩
    · cases h
  · cases h

theorem fstep_jump_Sb {im μ σ r j LPC ra a l}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Jump ra))
    (hr : registerContent r ra = some (Atm (Vint a) l)) :
    fstep IFC.Sb_OpJump_3.rules (St im μ σ r (PAtm j LPC)) = some (St im μ σ r (PAtm a l)) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_jump_Sb]

theorem fstep_jump_Sf {im μ σ r j LPC ra a l}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Jump ra))
    (hr : registerContent r ra = some (Atm (Vint a) l)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r (PAtm a (join LPC l))) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_jump_Sf]

/-- Off the changed `Jump` branch, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_jumpRegister_none {st : SState} (h : jumpRegister st = none) :
    fstep IFC.Sb_OpJump_3.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp only [fstep, hi, Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case Jump ra =>
      simp only [jumpRegister, hi, st_regs] at h
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i a l hr
        rw [hr] at h
        cases h
      · rfl
    all_goals simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpJump_3
