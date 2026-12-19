import EtnaLean.IFC.Claims.OpBNZ_3.Pred
/-!
# IFC/OpBNZ_3: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpBNZ_3.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the PC
label of `BNZ`: `LabPC` (buggy) against `JOIN Lab1 LabPC` (base). So a `BNZ n r` through an
integer register `r` steps to the same state under both tables except for the new PC label
(`fstep_bnz_Sb`, `fstep_bnz_Sf`), and every other state steps the same
(`fstep_Sb_eq_Sf_of_bnzRegister_none`).
-/

namespace IFC.Claims.OpBNZ_3
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBNZ_3.rules st1, fstep IFC.Sb_OpBNZ_3.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_bnz_Sb (k pc : Label) :
    run_tmr IFC.Sb_OpBNZ_3.rules .OpBNZ #v[k] pc = some (none, pc) := rfl

theorem run_tmr_bnz_Sf (k pc : Label) :
    run_tmr IFC.Sf.rules .OpBNZ #v[k] pc = some (none, join k pc) := rfl

/-- The `BNZ` branch target from PC index `j` on test value `m`. -/
def bnzTarget (j n m : Int) : Int := if m == 0 then j + 1 else j + n

/-- When the state's instruction is `BNZ n r` and register `r` holds an integer `m` at label `k`:
`(n, m, k)`. -/
def bnzRegister (st : SState) : Option (Int × Int × Label) :=
  match SState_instr_lookup st with
  | some (.BNZ n r) =>
    match registerContent (st_regs st) r with
    | some (.Atm (.Vint m) k) => some (n, m, k)
    | _ => none
  | _ => none

theorem bnzRegister_eq_some {st : SState} {n m : Int} {k : Label}
    (h : bnzRegister st = some (n, m, k)) :
    ∃ r, SState_instr_lookup st = some (BNZ n r) ∧
      registerContent (st_regs st) r = some (Atm (Vint m) k) := by
  unfold bnzRegister at h
  split at h
  · rename_i n' r hi
    split at h
    · rename_i m' k' hr
      cases h
      exact ⟨r, hi, hr⟩
    · cases h
  · cases h

theorem fstep_bnz_Sb {im μ σ r j LPC n ra m k}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (BNZ n ra))
    (hr : registerContent r ra = some (Atm (Vint m) k)) :
    fstep IFC.Sb_OpBNZ_3.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r (PAtm (bnzTarget j n m) LPC)) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_bnz_Sb, bnzTarget]

theorem fstep_bnz_Sf {im μ σ r j LPC n ra m k}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (BNZ n ra))
    (hr : registerContent r ra = some (Atm (Vint m) k)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r (PAtm (bnzTarget j n m) (join k LPC))) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, run_tmr_bnz_Sf, bnzTarget]

/-- Off the changed `BNZ` branch, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_bnzRegister_none {st : SState} (h : bnzRegister st = none) :
    fstep IFC.Sb_OpBNZ_3.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp only [fstep, hi, Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case BNZ n ra =>
      simp only [bnzRegister, hi, st_regs] at h
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i m k hr
        rw [hr] at h
        cases h
      · rfl
    all_goals simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpBNZ_3
