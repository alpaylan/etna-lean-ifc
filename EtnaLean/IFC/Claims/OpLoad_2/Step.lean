import EtnaLean.IFC.Claims.OpLoad_2.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpLoad_2: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpLoad_2.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the new
PC label of `Load`: `bot` (buggy) against `LPC ⊔ (K ⊔ C)` (base); the result label (`Lab3`, the
loaded atom's label) is the same. So on a state where `loadOperands` (from `Pred.lean`) is
`some (K, C, a, d)`, both tables write the loaded atom `a` into `d` and differ only in the new PC
label (`fstep_load_of_loadOperands`); on every other state they step the same
(`fstep_Sb_eq_Sf_of_loadOperands_none`).
-/

namespace IFC.Claims.OpLoad_2
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpLoad_2.rules st1, fstep IFC.Sb_OpLoad_2.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_load_Sb (K C Ll LPC : Label) :
    run_tmr IFC.Sb_OpLoad_2.rules .OpLoad #v[K, C, Ll] LPC = some (some Ll, bot) := rfl

theorem run_tmr_load_Sf (K C Ll LPC : Label) :
    run_tmr IFC.Sf.rules .OpLoad #v[K, C, Ll] LPC = some (some Ll, join LPC (join K C)) := rfl

/-- A `Load r1 r2` through a pointer register into an existing cell of a frame, under a table
whose `Load` rule keeps the loaded label and gives the new PC label `pcl`. -/
theorem fstep_load {t : table} {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K C Ll pcl : Label} {r1 r2 : regId} {p : Pointer} {v : Value}
    (hi : nth_error_Z im j = some (Load r1 r2)) (hr : registerContent r r1 = some (Atm (Vptr p) K))
    (hl : load μ p = some (Atm v Ll)) (hc : mlab μ p = some C)
    (ht : run_tmr t .OpLoad #v[K, C, Ll] LPC = some (some Ll, pcl)) :
    fstep t (St im μ σ r (PAtm j LPC)) =
      (registerUpdate r r2 (Atm v Ll)).map fun r' => St im μ σ r' (PAtm (j + 1) pcl) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, hr, hl, hc, ht]
  cases registerUpdate r r2 (Atm v Ll) <;> rfl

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

/-- `loadOperands` names an enabled `Load`: its instruction, pointer register, loaded atom,
frame label, and an existing destination register. -/
theorem loadOperands_some {im : imem} {μ : memory} {σ : Stack} {r : regSet} {pc : Ptr_atom}
    {d : regId} {K C : Label} {a : Atom}
    (h : loadOperands (St im μ σ r pc) = some (K, C, a, d)) :
    ∃ r1 p b, instr_lookup im pc = some (Load r1 d) ∧
      registerContent r r1 = some (Atm (Vptr p) K) ∧ load μ p = some a ∧ mlab μ p = some C ∧
      registerContent r d = some b := by
  unfold loadOperands at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p K' hr1
      split at h
      · rename_i a' C' b hl hc hr2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨r1, p, b, hi, hr1, hl, hc, hr2⟩
      · cases h
    · cases h
  · cases h

/-- On an enabled `Load`, both tables write the loaded atom into the destination; the buggy new
PC label is `bot`, the base one `LPC ⊔ (K ⊔ C)`. -/
theorem fstep_load_of_loadOperands {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {d : regId} {K C : Label} {a : Atom}
    (h : loadOperands (St im μ σ r (PAtm j LPC)) = some (K, C, a, d)) :
    ∃ r1 r', nth_error_Z im j = some (Load r1 d) ∧ update_list_Z r d a = some r' ∧
      fstep IFC.Sb_OpLoad_2.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) bot)) ∧
      fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) (join LPC (join K C)))) := by
  obtain ⟨r1, p, b, hi, hr, hl, hc, hd⟩ := loadOperands_some h
  obtain ⟨v, Ll⟩ := a
  obtain ⟨r', hu⟩ := registerUpdate_some (Atm v Ll) hd
  refine ⟨r1, r', hi, hu, ?_, ?_⟩
  · rw [fstep_load hi hr hl hc (run_tmr_load_Sb K C Ll LPC), hu]; rfl
  · rw [fstep_load hi hr hl hc (run_tmr_load_Sf K C Ll LPC), hu]; rfl

/-- Off the enabled `Load`, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_loadOperands_none {st : SState} (h : loadOperands st = none) :
    fstep IFC.Sb_OpLoad_2.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case Load r1 r2 =>
      cases hr : registerContent r r1 with
      | none =>
        simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
          Option.bind_eq_bind, Option.bind_some, hr]
      | some a1 =>
        obtain ⟨v1, K⟩ := a1
        cases v1
        case Vptr p =>
          cases hl : load μ p with
          | none =>
            simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
              Option.bind_eq_bind, Option.bind_some, hr, hl, Option.bind_none]
          | some a =>
            obtain ⟨v, Ll⟩ := a
            cases hc : mlab μ p with
            | none =>
              simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
                Option.bind_eq_bind, Option.bind_some, hr, hl, hc, Option.bind_none]
            | some C =>
              cases hd : registerContent r r2 with
              | some b =>
                simp only [loadOperands, SState_instr_lookup, instr_lookup, st_imem, st_pc,
                  st_regs, st_mem, hi, hr, hl, hc, hd, reduceCtorEq] at h
              | none =>
                rw [fstep_load hi hr hl hc (run_tmr_load_Sb K C Ll LPC),
                  fstep_load hi hr hl hc (run_tmr_load_Sf K C Ll LPC),
                  registerUpdate_none _ hd]
                rfl
        all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
          Option.bind_eq_bind, Option.bind_some, hr]
    all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpLoad_2
