import EtnaLean.IFC.Claims.OpBRet_10.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpBRet_10: one step under the buggy and the base table

The two tables differ only in the result label of `OpBRet`:
- buggy (`IFC.Sb_OpBRet_10.rules`): `BOT` (`bot = L`);
- base (`IFC.Sf.rules`): `Lab2` (the frame's result label `B`).
Both have the side condition `Lab1 ⊔ LabPC ⊑ Lab2 ⊔ Lab3` (`R ⊔ LPC ⊑ B ⊔ LPC'`) and the PC label
`Lab3` (`LPC'`).

So `fstep` agrees on every instruction but `BRet` (`fstep_eq_of_not_BRet`), and on a `BRet` it
is `fstep_BRet` with `run_tmr_Sb_BRet` / `run_tmr_Sf_BRet`.
-/

namespace IFC.Claims.OpBRet_10
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

theorem run_tmr_Sb_BRet (R B LPC' LPC : Label) :
    run_tmr IFC.Sb_OpBRet_10.rules OpBRet #v[R, B, LPC'] LPC =
      if flows (join R LPC) (join B LPC') = true then some (some bot, LPC') else none := by
  show (match flows (join R LPC) (join B LPC') with
    | false => none | true => some (some bot, LPC')) = _
  cases flows (join R LPC) (join B LPC') <;> rfl

theorem run_tmr_Sf_BRet (R B LPC' LPC : Label) :
    run_tmr IFC.Sf.rules OpBRet #v[R, B, LPC'] LPC =
      if flows (join R LPC) (join B LPC') = true then some (some B, LPC') else none := by
  show (match flows (join R LPC) (join B LPC') with
    | false => none | true => some (some B, LPC')) = _
  cases flows (join R LPC) (join B LPC') <;> rfl

/-- `fstep` at a `BRet` with a top stack frame, under any table. -/
theorem fstep_BRet (t : table) {im : imem} {μ : memory} {σ' : List StackFrame} {regs : regSet}
    {j LPC jp LPC' saved rr B} (hi : nth_error_Z im j = some BRet) :
    fstep t (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: σ')) regs (PAtm j LPC)) =
      match registerContent regs rr with
      | some (Atm a R) =>
        match run_tmr t OpBRet #v[R, B, LPC'] LPC with
        | some (some rl, rpcl) =>
          (registerUpdate saved rr (Atm a rl)).map fun r' => St im μ (.ST σ') r' (PAtm jp rpcl)
        | _ => none
      | none => none := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some]
  cases registerContent regs rr with
  | none => rfl
  | some a =>
    obtain ⟨a, R⟩ := a
    simp only [Option.bind_some]
    generalize run_tmr t OpBRet #v[R, B, LPC'] LPC = o
    rcases o with _ | ⟨_ | rl, rpcl⟩ <;> try rfl
    simp only
    cases registerUpdate saved rr (Atm a rl) <;> rfl

/-- The tables agree on every opcode but `OpBRet`, so on every other instruction the step is the
same. -/
theorem fstep_eq_of_not_BRet {st : SState} (h : SState_instr_lookup st ≠ some BRet) :
    fstep IFC.Sb_OpBRet_10.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some instr =>
    rw [hi] at h
    cases instr
    all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_some]
    case BRet => exact absurd rfl h
    all_goals rfl

/-- `registerUpdate` succeeds exactly where `registerContent` does. -/
theorem registerUpdate_isSome (rs : regSet) (r : regId) (a : Atom) :
    (registerUpdate rs r a).isSome = (registerContent rs r).isSome := by
  simp only [registerUpdate, registerContent, update_list_Z_eq, nth_error_Z_eq]
  by_cases h0 : 0 ≤ r
  · by_cases hl : r.toNat < rs.length <;> simp [h0, hl]
  · simp [h0]

theorem exists_registerUpdate {rs : regSet} {r : regId} (a : Atom)
    (h : (registerContent rs r).isSome = true) : ∃ rs', registerUpdate rs r a = some rs' := by
  rw [← registerUpdate_isSome rs r a] at h
  exact Option.isSome_iff_exists.1 h

/-- After `registerUpdate rs r a`, register `r` holds `a`. -/
theorem registerContent_update {rs rs' : regSet} {r : regId} {a : Atom}
    (h : registerUpdate rs r a = some rs') : registerContent rs' r = some a := by
  have := nth_error_Z_update h r
  simpa [registerContent] using this

end IFC.Claims.OpBRet_10
