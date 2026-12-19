import EtnaLean.IFC.Claims.OpBRet_11.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpBRet_11: one step under the buggy and the base table

The two tables differ only in the PC label of `OpBRet`:
- buggy (`IFC.Sb_OpBRet_11.rules`): `≪ LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3) , Lab2 , BOT ≫`;
- base (`IFC.Sf.rules`): `≪ LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3) , Lab2 , Lab3 ≫`.
Same side condition `R ⊔ LPC ⊑ B ⊔ LPC'` and result label `B`; the new PC label is `bot` (`L`)
instead of the return address's label `LPC'`.

So `fstep` agrees on every instruction but `BRet` (`fstep_eq_of_not_BRet`). On a `BRet` with a top
frame and an existing result register it is `fstep_Sb_BRet` / `fstep_Sf_BRet`: the two tables step
on the same inputs, to the same state up to the PC label.
-/

namespace IFC.Claims.OpBRet_11
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBRet_11.rules st1, fstep IFC.Sb_OpBRet_11.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_Sb_BRet (R B LPC' LPC : Label) :
    run_tmr IFC.Sb_OpBRet_11.rules OpBRet #v[R, B, LPC'] LPC =
      if flows (join R LPC) (join B LPC') = true then some (some B, bot) else none := by
  show (match flows (join R LPC) (join B LPC') with
    | false => none | true => some (some B, bot)) = _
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

/-- The buggy `BRet`: the side condition, then the return with PC label `bot`. -/
theorem fstep_Sb_BRet {im : imem} {μ : memory} {σ' : List StackFrame} {regs : regSet}
    {j LPC jp LPC' saved rr B a R} (hi : nth_error_Z im j = some BRet)
    (hc : registerContent regs rr = some (Atm a R)) :
    fstep IFC.Sb_OpBRet_11.rules
        (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: σ')) regs (PAtm j LPC)) =
      if flows (join R LPC) (join B LPC') = true then
        (registerUpdate saved rr (Atm a B)).map fun r' => St im μ (.ST σ') r' (PAtm jp bot)
      else none := by
  rw [fstep_BRet _ hi, hc]
  simp only [run_tmr_Sb_BRet]
  cases flows (join R LPC) (join B LPC') <;> rfl

/-- The base `BRet`: the same, with PC label `LPC'`. -/
theorem fstep_Sf_BRet {im : imem} {μ : memory} {σ' : List StackFrame} {regs : regSet}
    {j LPC jp LPC' saved rr B a R} (hi : nth_error_Z im j = some BRet)
    (hc : registerContent regs rr = some (Atm a R)) :
    fstep IFC.Sf.rules
        (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: σ')) regs (PAtm j LPC)) =
      if flows (join R LPC) (join B LPC') = true then
        (registerUpdate saved rr (Atm a B)).map fun r' => St im μ (.ST σ') r' (PAtm jp LPC')
      else none := by
  rw [fstep_BRet _ hi, hc]
  simp only [run_tmr_Sf_BRet]
  cases flows (join R LPC) (join B LPC') <;> rfl

/-- The tables agree on every opcode but `OpBRet`, so on every other instruction the step is the
same. -/
theorem fstep_eq_of_not_BRet {st : SState} (h : SState_instr_lookup st ≠ some BRet) :
    fstep IFC.Sb_OpBRet_11.rules st = fstep IFC.Sf.rules st := by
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

end IFC.Claims.OpBRet_11
