import EtnaLean.IFC.Claims.OpBNZ_1.Pred
/-!
# IFC/OpBNZ_1: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpBNZ_1.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the PC
label of `BNZ`: `BOT` (buggy) against `JOIN Lab1 LabPC` (base). So a `BNZ n r` on an integer
register `r` steps to the same state under both tables except for the new PC label
(`fstep_bnz_Sb`, `fstep_bnz_Sf`), and every other state steps the same
(`fstep_Sb_eq_Sf_of_bnzOnInt_none`).
-/

namespace IFC.Claims.OpBNZ_1
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBNZ_1.rules st1, fstep IFC.Sb_OpBNZ_1.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_bnz_Sb (k pc : Label) :
    run_tmr IFC.Sb_OpBNZ_1.rules .OpBNZ #v[k] pc = some (none, .L) := rfl

theorem run_tmr_bnz_Sf (k pc : Label) :
    run_tmr IFC.Sf.rules .OpBNZ #v[k] pc = some (none, join k pc) := rfl

/-- `bnzOnInt` names a `BNZ` and the integer in its register. -/
theorem bnzOnInt_eq_some {st : SState} {n m : Int} {k : Label}
    (h : bnzOnInt st = some (n, m, k)) :
    ∃ rc, SState_instr_lookup st = some (BNZ n rc) ∧
      registerContent (st_regs st) rc = some (Atm (Vint m) k) := by
  unfold bnzOnInt at h
  split at h
  · rename_i n' rc hi
    split at h
    · rename_i m' k' hr
      cases h
      exact ⟨rc, hi, hr⟩
    · cases h
  · cases h

/-- The branch target of `BNZ n` at index `j` on condition `m`. -/
def bnzTarget (j n m : Int) : Int := if m == 0 then j + 1 else j + n

theorem fstep_bnz_Sb {im μ σ r j LPC rc n m k}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (BNZ n rc))
    (hr : registerContent r rc = some (Atm (Vint m) k)) :
    fstep IFC.Sb_OpBNZ_1.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r (PAtm (bnzTarget j n m) .L)) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_bnz_Sb, bnzTarget]

theorem fstep_bnz_Sf {im μ σ r j LPC rc n m k}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (BNZ n rc))
    (hr : registerContent r rc = some (Atm (Vint m) k)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r (PAtm (bnzTarget j n m) (join k LPC))) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_bnz_Sf, bnzTarget]

/-- Off the changed `BNZ` branch, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_bnzOnInt_none {st : SState} (h : bnzOnInt st = none) :
    fstep IFC.Sb_OpBNZ_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp only [fstep, hi, Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case BNZ n rc =>
      simp only [bnzOnInt, hi, st_regs] at h
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i m k hr
        rw [hr] at h
        cases h
      · rfl
    all_goals simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpBNZ_1
