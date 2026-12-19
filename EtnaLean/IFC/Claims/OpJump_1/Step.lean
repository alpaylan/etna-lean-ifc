import EtnaLean.IFC.Claims.OpJump_1.Pred
/-!
# IFC/OpJump_1: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpJump_1.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the PC
label of `Jump`: `BOT` (buggy) against `JOIN LabPC Lab1` (base). So a `Jump r` through an
integer register `r` steps to the same state under both tables except for the new PC label
(`fstep_jump_Sb`, `fstep_jump_Sf`), and every other state steps the same
(`fstep_Sb_eq_Sf_of_jumpAtom_none`).
-/

namespace IFC.Claims.OpJump_1
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpJump_1.rules st1, fstep IFC.Sb_OpJump_1.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The integer jump target of the state and its register label: its current instruction is
`Jump r` and register `r` holds `Vint a @ l`; `none` otherwise (`jumpTarget` with the label). -/
def jumpAtom (st : SState) : Option (Int × Label) :=
  match SState_instr_lookup st with
  | some (.Jump r) =>
    match registerContent (st_regs st) r with
    | some (.Atm (.Vint a) l) => some (a, l)
    | _ => none
  | _ => none

theorem run_tmr_jump_Sb (l pc : Label) :
    run_tmr IFC.Sb_OpJump_1.rules .OpJump #v[l] pc = some (none, bot) := rfl

theorem run_tmr_jump_Sf (l pc : Label) :
    run_tmr IFC.Sf.rules .OpJump #v[l] pc = some (none, join pc l) := rfl

/-- `jumpAtom` names a `Jump` and the integer in its register. -/
theorem jumpAtom_eq_some {st : SState} {a : Int} {l : Label}
    (h : jumpAtom st = some (a, l)) :
    ∃ ra, SState_instr_lookup st = some (Jump ra) ∧
      registerContent (st_regs st) ra = some (Atm (Vint a) l) := by
  unfold jumpAtom at h
  split at h
  · rename_i ra hi
    split at h
    · rename_i a' l' hr
      cases h
      exact ⟨ra, hi, hr⟩
    · cases h
  · cases h

/-- `jumpTarget` (the blind predicate's helper) is `jumpAtom` without the label. -/
theorem jumpTarget_eq_some {st : SState} {a : Int} (h : jumpTarget st = some a) :
    ∃ l, jumpAtom st = some (a, l) := by
  unfold jumpTarget at h
  unfold jumpAtom
  split at h
  · rename_i ra hi
    rw [hi]
    dsimp only
    split at h
    · rename_i a' l hr
      cases h
      rw [hr]
      exact ⟨l, rfl⟩
    · cases h
  · cases h

theorem fstep_jump_Sb {im μ σ r j LPC ra a l}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Jump ra))
    (hr : registerContent r ra = some (Atm (Vint a) l)) :
    fstep IFC.Sb_OpJump_1.rules (St im μ σ r (PAtm j LPC)) = some (St im μ σ r (PAtm a bot)) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_jump_Sb]

theorem fstep_jump_Sf {im μ σ r j LPC ra a l}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Jump ra))
    (hr : registerContent r ra = some (Atm (Vint a) l)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r (PAtm a (join LPC l))) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_jump_Sf]

/-- Off the changed `Jump` branch, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_jumpAtom_none {st : SState} (h : jumpAtom st = none) :
    fstep IFC.Sb_OpJump_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp only [fstep, hi, Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case Jump ra =>
      simp only [jumpAtom, hi, st_regs] at h
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i a l hr
        rw [hr] at h
        cases h
      · rfl
    all_goals simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpJump_1
