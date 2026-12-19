import EtnaLean.IFC.Claims.OpLoad_1.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpLoad_1: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpLoad_1.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the
result label of `Load`: `bot` (buggy) against `Lab3`, the loaded atom's label `Ll` (base); the new
PC label `LPC ⊔ (K ⊔ C)` is the same. So on an enabled `Load` (`loadedAtom st = some (Atm v Ll)`)
both tables write `v` into the destination, with label `bot` (buggy) or `Ll` (base)
(`fstep_load_of_loadedAtom`); on every other state they step the same
(`fstep_Sb_eq_Sf_of_loadedAtom_none`).
-/

namespace IFC.Claims.OpLoad_1
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpLoad_1.rules st1, fstep IFC.Sb_OpLoad_1.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_load_Sb (K C Ll LPC : Label) :
    run_tmr IFC.Sb_OpLoad_1.rules .OpLoad #v[K, C, Ll] LPC = some (some bot, join LPC (join K C)) :=
  rfl

theorem run_tmr_load_Sf (K C Ll LPC : Label) :
    run_tmr IFC.Sf.rules .OpLoad #v[K, C, Ll] LPC = some (some Ll, join LPC (join K C)) := rfl

/-- A `Load r1 r2` through a pointer register into an existing cell of a frame, under a table
whose `Load` rule gives the result label `rl` and the new PC label `pcl`. -/
theorem fstep_load {t : table} {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K C Ll rl pcl : Label} {r1 r2 : regId} {p : Pointer} {v : Value}
    (hi : nth_error_Z im j = some (Load r1 r2)) (hr : registerContent r r1 = some (Atm (Vptr p) K))
    (hl : load μ p = some (Atm v Ll)) (hc : mlab μ p = some C)
    (ht : run_tmr t .OpLoad #v[K, C, Ll] LPC = some (some rl, pcl)) :
    fstep t (St im μ σ r (PAtm j LPC)) =
      (registerUpdate r r2 (Atm v rl)).map fun r' => St im μ σ r' (PAtm (j + 1) pcl) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, hr, hl, hc, ht]
  cases registerUpdate r r2 (Atm v rl) <;> rfl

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

/-- The register contents after `registerUpdate r d x` read `x` at `d`. -/
theorem registerContent_update {r r' : regSet} {d : regId} {x : Atom}
    (h : registerUpdate r d x = some r') : registerContent r' d = some x := by
  unfold registerContent; rw [IFC.Lib.nth_error_Z_update h]; simp

/-- The state is at an enabled `Load r1 r2`: `r1` holds a pointer into an existing cell of an
existing frame and the destination `r2` exists. The loaded atom. -/
def loadedAtom (st : SState) : Option Atom :=
  match SState_instr_lookup st with
  | some (.Load r1 r2) =>
    match registerContent (st_regs st) r1 with
    | some (.Atm (.Vptr p) _) =>
      match load (st_mem st) p, mlab (st_mem st) p, registerContent (st_regs st) r2 with
      | some a, some _, some _ => some a
      | _, _, _ => none
    | _ => none
  | _ => none

/-- On an enabled `Load` whose loaded atom is `Atm v Ll`, both tables write `v` into the
destination and set the same PC; the buggy result label is `bot`, the base one `Ll`. -/
theorem fstep_load_of_loadedAtom {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {v : Value} {Ll : Label}
    (h : loadedAtom (St im μ σ r (PAtm j LPC)) = some (Atm v Ll)) :
    ∃ d pcl rb rf, registerUpdate r d (Atm v bot) = some rb ∧
      registerUpdate r d (Atm v Ll) = some rf ∧
      fstep IFC.Sb_OpLoad_1.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ rb (PAtm (j + 1) pcl)) ∧
      fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = some (St im μ σ rf (PAtm (j + 1) pcl)) := by
  unfold loadedAtom at h
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem] at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p K hr
      split at h
      · rename_i a C b hl hc hd
        cases h
        obtain ⟨rb, hb⟩ := registerUpdate_some (Atm v bot) hd
        obtain ⟨rf, hf⟩ := registerUpdate_some (Atm v Ll) hd
        refine ⟨r2, join LPC (join K C), rb, rf, hb, hf, ?_, ?_⟩
        · rw [fstep_load hi hr hl hc (run_tmr_load_Sb K C Ll LPC), hb]; rfl
        · rw [fstep_load hi hr hl hc (run_tmr_load_Sf K C Ll LPC), hf]; rfl
      · cases h
    · cases h
  · cases h

/-- Off the enabled `Load`, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_loadedAtom_none {st : SState} (h : loadedAtom st = none) :
    fstep IFC.Sb_OpLoad_1.rules st = fstep IFC.Sf.rules st := by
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
                simp only [loadedAtom, SState_instr_lookup, instr_lookup, st_imem, st_pc,
                  st_regs, st_mem, hi, hr, hl, hc, hd, reduceCtorEq] at h
              | none =>
                rw [fstep_load hi hr hl hc (run_tmr_load_Sb K C Ll LPC),
                  fstep_load hi hr hl hc (run_tmr_load_Sf K C Ll LPC),
                  registerUpdate_none _ hd, registerUpdate_none _ hd]
        all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
          Option.bind_eq_bind, Option.bind_some, hr]
    all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpLoad_1
