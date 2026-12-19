import EtnaLean.IFC.Claims.OpMSize_2.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpMSize_2: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpMSize_2.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the new
PC label of `MSize`: `BOT` (buggy) against `LPC ⊔ K` (base, `K` the pointer's label); the result
label (`Lab2`, the frame label `C`) is the same. So on a state where `msizeOperands` (from
`Pred.lean`) is `some (K, C, n, d)`, both tables write `Vint n @ C` into `d` and differ only in the
new PC label (`fstep_msize_of_msizeOperands`); on every other state they step the same
(`fstep_Sb_eq_Sf_of_msizeOperands_none`).
-/

namespace IFC.Claims.OpMSize_2
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpMSize_2.rules st1, fstep IFC.Sb_OpMSize_2.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_msize_Sb (K C LPC : Label) :
    run_tmr IFC.Sb_OpMSize_2.rules .OpMSize #v[K, C] LPC = some (some C, bot) := rfl

theorem run_tmr_msize_Sf (K C LPC : Label) :
    run_tmr IFC.Sf.rules .OpMSize #v[K, C] LPC = some (some C, join LPC K) := rfl

/-- An `MSize r1 r2` through a pointer register into an existing frame, under a table whose
`MSize` rule labels the result with the frame label `C` and gives the new PC label `pcl`. -/
theorem fstep_msize {t : table} {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K C pcl : Label} {r1 r2 : regId} {p : Pointer} {n : Nat}
    (hi : nth_error_Z im j = some (MSize r1 r2)) (hr : registerContent r r1 = some (Atm (Vptr p) K))
    (hc : mlab μ p = some C) (hn : msize μ p = some n)
    (ht : run_tmr t .OpMSize #v[K, C] LPC = some (some C, pcl)) :
    fstep t (St im μ σ r (PAtm j LPC)) =
      (registerUpdate r r2 (Atm (Vint n) C)).map fun r' => St im μ σ r' (PAtm (j + 1) pcl) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, hr, hc, hn, ht]
  cases registerUpdate r r2 (Atm (Vint n) C) <;> rfl

theorem registerUpdate_some {r : regSet} {d : regId} {b : Atom} (x : Atom)
    (h : registerContent r d = some b) : ∃ r', registerUpdate r d x = some r' := by
  obtain ⟨h0, hlt⟩ := IFC.Lib.nth_error_Z_some_iff.1 ⟨b, h⟩
  exact ⟨_, by unfold registerUpdate; rw [IFC.Lib.update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]⟩

theorem registerUpdate_none {r : regSet} {d : regId} (x : Atom)
    (h : registerContent r d = none) : registerUpdate r d x = none := by
  unfold registerUpdate
  rw [IFC.Lib.update_list_Z_eq, ite_eq_right]
  rintro ⟨h0, hlt⟩
  obtain ⟨b, hb⟩ := (IFC.Lib.nth_error_Z_some_iff (l := r) (n := d)).2 ⟨h0, by omega⟩
  unfold registerContent at h
  rw [h] at hb
  cases hb

/-- `msizeOperands` names an enabled `MSize`: its instruction, pointer register, frame label and
size, and an existing destination register. -/
theorem msizeOperands_some {im : imem} {μ : memory} {σ : Stack} {r : regSet} {pc : Ptr_atom}
    {K C : Label} {n : Nat} {d : regId}
    (h : msizeOperands (St im μ σ r pc) = some (K, C, n, d)) :
    ∃ r1 p b, instr_lookup im pc = some (MSize r1 d) ∧
      registerContent r r1 = some (Atm (Vptr p) K) ∧ mlab μ p = some C ∧ msize μ p = some n ∧
      registerContent r d = some b := by
  unfold msizeOperands at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p K' b hr1 hr2
      split at h
      · rename_i C' n' hc hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨r1, p, b, hi, hr1, hc, hn, hr2⟩
      · cases h
    · cases h
  · cases h

/-- On an enabled `MSize`, both tables write `Vint n @ C` into the destination; the buggy new PC
label is `L`, the base one `LPC ⊔ K`. -/
theorem fstep_msize_of_msizeOperands {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K C : Label} {n : Nat} {d : regId}
    (h : msizeOperands (St im μ σ r (PAtm j LPC)) = some (K, C, n, d)) :
    ∃ r', update_list_Z r d (Atm (Vint n) C) = some r' ∧
      fstep IFC.Sb_OpMSize_2.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) bot)) ∧
      fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) (join LPC K))) := by
  obtain ⟨r1, p, b, hi, hr, hc, hn, hd⟩ := msizeOperands_some h
  obtain ⟨r', hu⟩ := registerUpdate_some (Atm (Vint n) C) hd
  refine ⟨r', hu, ?_, ?_⟩
  · rw [fstep_msize hi hr hc hn (run_tmr_msize_Sb K C LPC), hu]; rfl
  · rw [fstep_msize hi hr hc hn (run_tmr_msize_Sf K C LPC), hu]; rfl

/-- Off the enabled `MSize`, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_msizeOperands_none {st : SState} (h : msizeOperands st = none) :
    fstep IFC.Sb_OpMSize_2.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case MSize r1 r2 =>
      cases hr : registerContent r r1 with
      | none =>
        simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
          Option.bind_eq_bind, Option.bind_some, hr]
      | some a1 =>
        obtain ⟨v1, K⟩ := a1
        cases v1
        case Vptr p =>
          cases hc : mlab μ p with
          | none =>
            simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
              Option.bind_eq_bind, Option.bind_some, hr, hc, Option.bind_none]
          | some C =>
            cases hn : msize μ p with
            | none =>
              simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
                Option.bind_eq_bind, Option.bind_some, hr, hc, hn, run_tmr_msize_Sb,
                run_tmr_msize_Sf, Option.bind_none]
            | some n =>
              cases hd : registerContent r r2 with
              | some b =>
                simp only [msizeOperands, SState_instr_lookup, instr_lookup, st_imem, st_pc,
                  st_regs, st_mem, hi, hr, hc, hn, hd, reduceCtorEq] at h
              | none =>
                rw [fstep_msize hi hr hc hn (run_tmr_msize_Sb K C LPC),
                  fstep_msize hi hr hc hn (run_tmr_msize_Sf K C LPC),
                  registerUpdate_none _ hd]
                rfl
        all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
          Option.bind_eq_bind, Option.bind_some, hr]
    all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpMSize_2
