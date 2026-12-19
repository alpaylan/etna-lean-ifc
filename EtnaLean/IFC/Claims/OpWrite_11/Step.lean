import EtnaLean.IFC.Claims.OpWrite_11.Pred
import EtnaLean.IFC.Lib.Mem
/-!
# IFC/OpWrite_11: the step S, and the `Write` step under both tables

`Sb x` / `Sf x`: one machine step of both states of the input under the buggy / base table (the
outputs `propSSNI_smart` reads). The tables differ only in `Write`'s result PC label: the base
keeps the PC label (`LabPC`), the bug sets it to `BOT` (= `L`). Side condition and stored label
are the same (`run_tmr_write`).

So a `Write` step of the buggy table is the base step with its PC label lowered to `L`
(`fstep_write_lower`); every other instruction steps the same way (`fstep_nonwrite`). The base
`Write` step succeeds exactly when `writeEnabled` (Pred.lean) holds (`fstep_Sf_write_some`,
`fstep_Sf_write_inv`), and then keeps the instruction memory, stack and registers, with PC
`j + 1` at the old PC label.

Only basic library lemmas are used here (`Lib/Mem.lean`, `Lib/Lists.lean`).
-/

namespace IFC.Claims.OpWrite_11
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- S under the buggy table: one step of both states. -/
def Sb (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sb_OpWrite_11.rules st1, fstep IFC.Sb_OpWrite_11.rules st2)

/-- S under the base table: one step of both states. -/
def Sf (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The state with its PC label set to `L`. -/
def lowerPc : SState → SState
  | St im μ s r (PAtm j _) => St im μ s r (PAtm j .L)

/-! ## The `Write` rule of both tables -/

/-- The buggy `Write` rule is the base one with result PC label `L`. -/
theorem run_tmr_write (v : Vector Label 4) (pc : Label) :
    run_tmr IFC.Sb_OpWrite_11.rules .OpWrite v pc =
      (run_tmr IFC.Sf.rules .OpWrite v pc).map (fun res => (res.1, .L)) := by
  simp only [run_tmr, apply_rule, IFC.Sb_OpWrite_11.rules, IFC.Sf.rules]
  split <;> rename_i h <;> rw [h] <;> rfl

theorem run_tmr_Sf_write (lp lf lv lOld pc : Label) :
    run_tmr IFC.Sf.rules .OpWrite #v[lp, lf, lv, lOld] pc =
      if flows (join (join pc lp) lv) (join lf lOld) then some (some lOld, pc) else none := by
  show (match flows (join (join pc lp) lv) (join lf lOld) with
    | false => none | true => some (some lOld, pc)) = _
  cases flows (join (join pc lp) lv) (join lf lOld) <;> rfl

/-! ## One step, by instruction -/

theorem fstep_nonwrite (st : SState) (i : Instr) (hi : SState_instr_lookup st = some i)
    (hw : ∀ r1 r2, i ≠ Write r1 r2) :
    fstep IFC.Sb_OpWrite_11.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, ⟨s⟩, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  cases i
  all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
    Option.bind_eq_bind, Option.bind_some]
  case Write r1 r2 => exact absurd rfl (hw r1 r2)
  all_goals rfl

/-- A buggy `Write` step is the base one with the PC label lowered to `L`. -/
theorem fstep_write_lower {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} (hi : nth_error_Z im j = some (Write r1 r2)) :
    fstep IFC.Sb_OpWrite_11.rules (St im μ s r (PAtm j LPC)) =
      (fstep IFC.Sf.rules (St im μ s r (PAtm j LPC))).map lowerPc := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some]
  split
  · rename_i p lp v lv _ _
    cases load μ p with
    | none => rfl
    | some a =>
      obtain ⟨_, lOld⟩ := a
      simp only [Option.bind_some]
      cases mlab μ p with
      | none => rfl
      | some lf =>
        simp only [Option.bind_some, run_tmr_write]
        cases run_tmr IFC.Sf.rules .OpWrite #v[lp, lf, lv, lOld] LPC with
        | none => rfl
        | some res =>
          obtain ⟨rl, rpc⟩ := res
          cases rl with
          | none => rfl
          | some rl =>
            simp only [Option.map_some]
            cases store μ p (Atm v rl) <;> rfl
  · rfl

/-- A store into a slot that `load` finds succeeds. -/
theorem store_of_load {m : memory} {p : Pointer} {a : Atom} (hl : load m p = some a) (a' : Atom) :
    ∃ m', store m p a' = some m' := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨lf, d, hf, hn⟩ := load_some hl
  simp only at hf hn
  obtain ⟨h0, hlt⟩ := nth_error_Z_some_iff.1 ⟨_, hn⟩
  have hu : update_list_Z d addr a' = some (d.set addr.toNat a') := by
    rw [update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]
  obtain ⟨i, st⟩ := f
  have hf' := hf
  rw [get_memframe_eq] at hf'
  cases hfind : m.find st with
  | none => simp [hfind] at hf'
  | some l =>
    simp only [hfind] at hf'
    obtain ⟨hi0, hil⟩ := nth_error_Z_some_iff.1 ⟨_, hf'⟩
    let fr : frame := .Fr lf (d.set addr.toNat a')
    have hu' : update_list_Z l i fr = some (l.set i.toNat fr) := by
      rw [update_list_Z_eq, ite_eq_left ⟨hi0, by omega⟩]
    have hupd : Memory.upd_memframe m (i, st) fr = some (m.add st (l.set i.toNat fr)) := by
      simp only [Memory.upd_memframe, hfind, hu']
    exact ⟨m.add st (l.set i.toNat fr), by simp only [store, hf, hu, hupd, fr]⟩

/-- The base `Write` step succeeds when `writeEnabled` holds. -/
theorem fstep_Sf_write_some (st : SState) (h : writeEnabled st = true) :
    ∃ st', fstep IFC.Sf.rules st = some st' := by
  obtain ⟨im, μ, s, r, ⟨j, LPC⟩⟩ := st
  simp only [writeEnabled, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem,
    pc_lab] at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p lp v lv h1 h2
      split at h
      · rename_i vOld lOld lf hl hm
        obtain ⟨μ', hs⟩ := store_of_load hl (Atm v lOld)
        refine ⟨St im μ' s r (PAtm (j + 1) LPC), ?_⟩
        simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl, hm,
          Option.bind_eq_bind, Option.bind_some, run_tmr_Sf_write, h, ite_true, hs]
      · cases h
    · cases h
  · cases h

/-- A base `Write` step: `writeEnabled` held, and only memory and PC change, the PC keeping its
label. -/
theorem fstep_Sf_write_inv {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {st' : SState} (hi : nth_error_Z im j = some (Write r1 r2))
    (h : fstep IFC.Sf.rules (St im μ s r (PAtm j LPC)) = some st') :
    writeEnabled (St im μ s r (PAtm j LPC)) = true ∧
      ∃ μ', st' = St im μ' s r (PAtm (j + 1) LPC) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some] at h
  split at h
  · rename_i p lp v lv h1 h2
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨vOld, lOld⟩, hl, h⟩ := h
    simp only at h
    obtain ⟨lf, hm, h⟩ := h
    rw [run_tmr_Sf_write] at h
    by_cases hc : flows (join (join LPC lp) lv) (join lf lOld) = true
    · simp only [hc, ite_true, Option.bind_eq_some_iff] at h
      obtain ⟨μ', -, h⟩ := h
      cases h
      refine ⟨?_, μ', rfl⟩
      simp only [writeEnabled, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem,
        pc_lab, hi, h1, h2, hl, hm, hc]
    · simp only [hc] at h
      cases h
  · cases h

end IFC.Claims.OpWrite_11
