import EtnaLean.IFC.Claims.OpJump_2.Pred
/-!
# IFC/OpJump_2: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpJump_2.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the PC
label of `Jump`: `LabPC` (buggy) against `JOIN LabPC Lab1` (base). So a `Jump r` through an
integer register `r` steps to the same state under both tables except for the new PC label
(`fstep_jump_Sb`, `fstep_jump_Sf`), and every other state steps the same
(`fstep_Sb_eq_Sf_of_jumpAtom_none`).
-/

namespace IFC.Claims.OpJump_2
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpJump_2.rules st1, fstep IFC.Sb_OpJump_2.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The integer jump target of the state and its register label: its current instruction is
`Jump r` and register `r` holds `Vint a @ l`; `none` otherwise. -/
def jumpAtom (st : SState) : Option (Int × Label) :=
  match jumpReg st with
  | some r => intReg st r
  | none => none

theorem run_tmr_jump_Sb (l pc : Label) :
    run_tmr IFC.Sb_OpJump_2.rules .OpJump #v[l] pc = some (none, pc) := rfl

theorem run_tmr_jump_Sf (l pc : Label) :
    run_tmr IFC.Sf.rules .OpJump #v[l] pc = some (none, join pc l) := rfl

/-- `jumpReg` names the `Jump` at the PC. -/
theorem jumpReg_eq_some {st : SState} {r : regId} (h : jumpReg st = some r) :
    SState_instr_lookup st = some (Jump r) := by
  unfold jumpReg at h
  split at h
  · cases h; assumption
  · cases h

/-- `intReg` names the integer atom in the register. -/
theorem intReg_eq_some {st : SState} {r : regId} {a : Int} {l : Label}
    (h : intReg st r = some (a, l)) :
    registerContent (st_regs st) r = some (Atm (Vint a) l) := by
  unfold intReg at h
  split at h
  · cases h; assumption
  · cases h

/-- `jumpAtom` names a `Jump` and the integer in its register. -/
theorem jumpAtom_eq_some {st : SState} {a : Int} {l : Label}
    (h : jumpAtom st = some (a, l)) :
    ∃ ra, SState_instr_lookup st = some (Jump ra) ∧
      registerContent (st_regs st) ra = some (Atm (Vint a) l) := by
  unfold jumpAtom at h
  split at h
  · rename_i ra hj
    exact ⟨ra, jumpReg_eq_some hj, intReg_eq_some h⟩
  · cases h

theorem fstep_jump_Sb {im μ σ r j LPC ra a l}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Jump ra))
    (hr : registerContent r ra = some (Atm (Vint a) l)) :
    fstep IFC.Sb_OpJump_2.rules (St im μ σ r (PAtm j LPC)) = some (St im μ σ r (PAtm a LPC)) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_jump_Sb]

theorem fstep_jump_Sf {im μ σ r j LPC ra a l}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Jump ra))
    (hr : registerContent r ra = some (Atm (Vint a) l)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r (PAtm a (join LPC l))) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_jump_Sf]

/-- Off the changed `Jump` branch, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_jumpAtom_none {st : SState} (h : jumpAtom st = none) :
    fstep IFC.Sb_OpJump_2.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp only [fstep, hi, Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case Jump ra =>
      simp only [jumpAtom, jumpReg, hi, intReg, st_regs] at h
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i a l hr
        rw [hr] at h
        cases h
      · rfl
    all_goals simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpJump_2
