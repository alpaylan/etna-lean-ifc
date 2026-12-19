import EtnaLean.IFC.Claims.OpMLab_2.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpMLab_2: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpMLab_2.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the PC
label of `MLab`: `BOT` (buggy) against `LabPC` (base). So an `MLab r1 r2` whose operands are
present (`mlabOperandsPresent`) steps to the same state under both tables except for the new PC
label (`fstep_mlab_Sb`, `fstep_mlab_Sf`), and is stuck under both otherwise.
-/

namespace IFC.Claims.OpMLab_2
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpMLab_2.rules st1, fstep IFC.Sb_OpMLab_2.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_mlab_Sb (k c pc : Label) :
    run_tmr IFC.Sb_OpMLab_2.rules .OpMLab #v[k, c] pc = some (some k, .L) := rfl

theorem run_tmr_mlab_Sf (k c pc : Label) :
    run_tmr IFC.Sf.rules .OpMLab #v[k, c] pc = some (some k, pc) := rfl

/-- The register update of `MLab` succeeds exactly on an in-range destination. -/
theorem registerUpdate_isSome_iff (r : regSet) (i : Int) (a : Atom) :
    (registerUpdate r i a).isSome = (0 ≤ i && i < (r.length : Int)) := by
  simp only [registerUpdate, Lib.update_list_Z_eq]
  by_cases h0 : 0 ≤ i
  · by_cases hl : i.toNat < r.length
    · have : i < (r.length : Int) := by omega
      simp [h0, hl, this]
    · have : ¬ i < (r.length : Int) := by omega
      simp [h0, hl, this]
  · simp [h0]

theorem registerUpdate_some {r : regSet} {i : Int} (a : Atom)
    (h : (0 ≤ i && i < (r.length : Int)) = true) : ∃ r', registerUpdate r i a = some r' := by
  rw [← registerUpdate_isSome_iff (a := a), Option.isSome_iff_exists] at h
  exact h

theorem fstep_mlab_Sb {im μ σ r j LPC r1 r2 p K C r'}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (MLab r1 r2))
    (hr : registerContent r r1 = some (Atm (Vptr p) K)) (hc : mlab μ p = some C)
    (hu : registerUpdate r r2 (Atm (Vlab C) K) = some r') :
    fstep IFC.Sb_OpMLab_2.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r' (PAtm (j + 1) .L)) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, hc, run_tmr_mlab_Sb, hu]

theorem fstep_mlab_Sf {im μ σ r j LPC r1 r2 p K C r'}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (MLab r1 r2))
    (hr : registerContent r r1 = some (Atm (Vptr p) K)) (hc : mlab μ p = some C)
    (hu : registerUpdate r r2 (Atm (Vlab C) K) = some r') :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ r' (PAtm (j + 1) LPC)) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, hc, run_tmr_mlab_Sf, hu]

/-- The operands of a present `MLab`: the pointer, its frame label, and the updated registers
(the same under both tables, since the result label is `Lab1` in both). -/
theorem mlabOperandsPresent_some {st : SState} {r1 r2 : regId}
    (h : mlabOperandsPresent st r1 r2 = true) :
    ∃ p K C r', registerContent (st_regs st) r1 = some (Atm (Vptr p) K) ∧
      mlab (st_mem st) p = some C ∧ registerUpdate (st_regs st) r2 (Atm (Vlab C) K) = some r' := by
  unfold mlabOperandsPresent at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1
  · rename_i p K hr
    obtain ⟨C, hc⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨r', hu⟩ := registerUpdate_some (Atm (Vlab C) K) (by simpa using h2)
    exact ⟨p, K, C, r', hr, hc, hu⟩
  · cases h1

/-- A step of `MLab` (under any table) needs its operands present. -/
theorem mlabOperandsPresent_of_fstep {t : table} {st st' : SState} {ra rd : regId}
    (hi : SState_instr_lookup st = some (MLab ra rd)) (h : fstep t st = some st') :
    mlabOperandsPresent st ra rd = true := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · rename_i p K hr
    cases hc : mlab μ p with
    | none => simp [hc] at h
    | some C =>
      simp only [hc, Option.bind_some] at h
      split at h
      · rename_i rl _ _
        cases hu : registerUpdate r rd (Atm (Vlab C) rl) with
        | none => simp [hu] at h
        | some r' =>
          have hs := registerUpdate_isSome_iff r rd (Atm (Vlab C) rl)
          rw [hu, Option.isSome_some] at hs
          simp only [mlabOperandsPresent, st_regs, st_mem, hr, hc, Option.isSome_some,
            Bool.true_and]
          exact hs.symm
      · cases h
  · cases h

/-- Without its operands, `MLab` is stuck under any table. -/
theorem fstep_mlab_stuck {t : table} {st : SState} {ra rd : regId}
    (hi : SState_instr_lookup st = some (MLab ra rd)) (hp : mlabOperandsPresent st ra rd = false) :
    fstep t st = none := by
  cases h : fstep t st with
  | none => rfl
  | some st' => rw [mlabOperandsPresent_of_fstep hi h] at hp; cases hp

end IFC.Claims.OpMLab_2
