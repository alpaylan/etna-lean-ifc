import EtnaLean.IFC.Lib.Reach
import EtnaLean.IFC.Impl
/-!
# IFC correctness: the step relation of the correct table

`Step i st st'`: a step of `st` running the instruction `i`, one rule per instruction, the
`default_table` rule evaluated (its side condition as a hypothesis, the result and PC labels as
label expressions). `step_of_fstep`: every step of `fstep default_table` is a `Step` of the
instruction at the PC. Inverting a `Step` replaces unfolding `fstep`; the instruction index lets
`cases` match the steps of two states at the same PC.
-/

namespace IFC.Lib
open IFC Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

inductive Step : Instr → SState → SState → Prop where
  | lab {im μ s r j LPC r1 r2 v K r'} :
      registerContent r r1 = some (Atm v K) →
      registerUpdate r r2 (Atm (Vlab K) bot) = some r' →
      Step (Lab r1 r2) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | pcLab {im μ s r j LPC r1 r'} :
      registerUpdate r r1 (Atm (Vlab LPC) bot) = some r' →
      Step (PcLab r1) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | mLab {im μ s r j LPC r1 r2 fp addr K C r'} :
      registerContent r r1 = some (Atm (Vptr (Ptr fp addr)) K) →
      mlab μ (Ptr fp addr) = some C →
      registerUpdate r r2 (Atm (Vlab C) K) = some r' →
      Step (MLab r1 r2) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | putLab {im μ s r j LPC l r1 r'} :
      registerUpdate r r1 (Atm (Vlab l) bot) = some r' →
      Step (PutLab l r1) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | bCall {im μ s r j LPC r1 r2 r3 addr Ll B K} :
      registerContent r r1 = some (Atm (Vint addr) Ll) →
      registerContent r r2 = some (Atm (Vlab B) K) →
      Step (BCall r1 r2 r3) (St im μ (.ST s) r (PAtm j LPC))
        (St im μ (.ST (SF (PAtm (j + 1) (join K LPC)) r r3 B :: s)) r (PAtm addr (join Ll LPC)))
  | bRet {im μ s r j LPC jp LPC' saved r1 B a R r'} :
      registerContent r r1 = some (Atm a R) →
      flows (join R LPC) (join B LPC') = true →
      registerUpdate saved r1 (Atm a B) = some r' →
      Step BRet (St im μ (.ST (SF (PAtm jp LPC') saved r1 B :: s)) r (PAtm j LPC))
        (St im μ (.ST s) r' (PAtm jp LPC'))
  | alloc {im μ s r j LPC r1 r2 r3 i K Ll K' dfp μ' r'} :
      registerContent r r1 = some (Atm (Vint i) K) →
      registerContent r r2 = some (Atm (Vlab Ll) K') →
      IFC.alloc i Ll (join K (join K' LPC)) (Atm (Vint 0) bot) μ = some (dfp, μ') →
      registerUpdate r r3 (Atm (Vptr (Ptr dfp 0)) (join K K')) = some r' →
      Step (Alloc r1 r2 r3) (St im μ (.ST s) r (PAtm j LPC)) (St im μ' (.ST s) r' (PAtm (j + 1) LPC))
  | load {im μ s r j LPC r1 r2 fp addr K v Ll C r'} :
      registerContent r r1 = some (Atm (Vptr (Ptr fp addr)) K) →
      IFC.load μ (Ptr fp addr) = some (Atm v Ll) →
      mlab μ (Ptr fp addr) = some C →
      registerUpdate r r2 (Atm v Ll) = some r' →
      Step (Load r1 r2) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) (join LPC (join K C))))
  | store {im μ s r j LPC r1 r2 fp addr lp v lv lf μ'} :
      registerContent r r1 = some (Atm (Vptr (Ptr fp addr)) lp) →
      registerContent r r2 = some (Atm v lv) →
      mlab μ (Ptr fp addr) = some lf →
      flows (join lp LPC) lf = true →
      IFC.store μ (Ptr fp addr) (Atm v lv) = some μ' →
      Step (Store r1 r2) (St im μ (.ST s) r (PAtm j LPC)) (St im μ' (.ST s) r (PAtm (j + 1) LPC))
  | write {im μ s r j LPC r1 r2 fp addr lp v lv v0 lv' lf μ'} :
      registerContent r r1 = some (Atm (Vptr (Ptr fp addr)) lp) →
      registerContent r r2 = some (Atm v lv) →
      IFC.load μ (Ptr fp addr) = some (Atm v0 lv') →
      mlab μ (Ptr fp addr) = some lf →
      flows (join (join LPC lp) lv) (join lf lv') = true →
      IFC.store μ (Ptr fp addr) (Atm v lv') = some μ' →
      Step (Write r1 r2) (St im μ (.ST s) r (PAtm j LPC)) (St im μ' (.ST s) r (PAtm (j + 1) LPC))
  | jump {im μ s r j LPC r1 addr Ll} :
      registerContent r r1 = some (Atm (Vint addr) Ll) →
      Step (Jump r1) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r (PAtm addr (join LPC Ll)))
  | bnz {im μ s r j LPC n r1 m K} :
      registerContent r r1 = some (Atm (Vint m) K) →
      Step (BNZ n r1) (St im μ (.ST s) r (PAtm j LPC))
        (St im μ (.ST s) r (PAtm (if (m == 0) = true then j + 1 else j + n) (join K LPC)))
  | pSetOff {im μ s r j LPC r1 r2 r3 fp o K1 n K2 r'} :
      registerContent r r1 = some (Atm (Vptr (Ptr fp o)) K1) →
      registerContent r r2 = some (Atm (Vint n) K2) →
      registerUpdate r r3 (Atm (Vptr (Ptr fp n)) (join K1 K2)) = some r' →
      Step (PSetOff r1 r2 r3) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | put {im μ s r j LPC x r1 r'} :
      registerUpdate r r1 (Atm (Vint x) bot) = some r' →
      Step (Put x r1) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | binOp {im μ s r j LPC o r1 r2 r3 v1 L1 v2 L2 v r'} :
      registerContent r r1 = some (Atm v1 L1) →
      registerContent r r2 = some (Atm v2 L2) →
      eval_binop o v1 v2 = some v →
      registerUpdate r r3 (Atm v (join L1 L2)) = some r' →
      Step (BinOp o r1 r2 r3) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | nop {im μ s r j LPC} :
      Step Nop (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r (PAtm (j + 1) LPC))
  | mSize {im μ s r j LPC r1 r2 fp addr K C n r'} :
      registerContent r r1 = some (Atm (Vptr (Ptr fp addr)) K) →
      mlab μ (Ptr fp addr) = some C →
      msize μ (Ptr fp addr) = some n →
      registerUpdate r r2 (Atm (Vint n) C) = some r' →
      Step (MSize r1 r2) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) (join LPC K)))
  | pGetOff {im μ s r j LPC r1 r2 fp j' K r'} :
      registerContent r r1 = some (Atm (Vptr (Ptr fp j')) K) →
      registerUpdate r r2 (Atm (Vint j') K) = some r' →
      Step (PGetOff r1 r2) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | mov {im μ s r j LPC r1 r2 v K r'} :
      registerContent r r1 = some (Atm v K) →
      registerUpdate r r2 (Atm v K) = some r' →
      Step (Mov r1 r2) (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))

set_option hygiene false in
/-- Unfold `fstep default_table` at `h`, the instruction found by `hi`. -/
local macro "unfold_fstep" : tactic =>
  `(tactic| simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
    Option.bind_eq_bind, Option.bind_some, run_tmr, default_table, apply_rule, mk_eval_var,
    eval_cond, eval_expr] at h)

theorem step_of_fstep {st st' : SState} (h : fstep default_table st = some st') :
    ∃ i, SState_instr_lookup st = some i ∧ Step i st st' := by
  obtain ⟨im, μ, ⟨s⟩, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi] at h
  | some instr =>
  cases instr with
  | Put x r1 =>
    unfold_fstep
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r', h1, rfl⟩ := h
    exact ⟨_, hi, Step.put h1⟩
  | Mov r1 r2 =>
    unfold_fstep
    split at h
    · rename_i v K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨r', h2, rfl⟩ := h
      exact ⟨_, hi, Step.mov h1 h2⟩
    · cases h
  | Load r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p K h1
      obtain ⟨fp, addr⟩ := p
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨v, Ll⟩, h2, C, h3, r', h4, rfl⟩ := h
      exact ⟨_, hi, Step.load h1 h2 h3 h4⟩
    · cases h
  | Store r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p lp v lv h1 h2
      obtain ⟨fp, addr⟩ := p
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨lf, h3, h⟩ := h
      split at h
      · rename_i rl rpcl hr
        split at hr
        · cases hr
        · rename_i hf
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨⟨rfl⟩, rfl⟩ := hr
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨μ', h4, rfl⟩ := h
          exact ⟨_, hi, Step.store h1 h2 h3 hf h4⟩
      · cases h
    · cases h
  | Write r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p lp v lv h1 h2
      obtain ⟨fp, addr⟩ := p
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨v0, lv'⟩, h3, lf, h4, h⟩ := h
      split at h
      · rename_i rl rpcl hr
        split at hr
        · cases hr
        · rename_i hf
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨⟨rfl⟩, rfl⟩ := hr
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨μ', h5, rfl⟩ := h
          exact ⟨_, hi, Step.write h1 h2 h3 h4 hf h5⟩
      · cases h
    · cases h
  | BinOp o r1 r2 r3 =>
    unfold_fstep
    split at h
    · rename_i v1 L1 v2 L2 h1 h2
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨v, h3, r', h4, rfl⟩ := h
      exact ⟨_, hi, Step.binOp h1 h2 h3 h4⟩
    · cases h
  | Nop =>
    unfold_fstep
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, hi, Step.nop⟩
  | Halt => unfold_fstep; cases h
  | Jump r1 =>
    unfold_fstep
    split at h
    · rename_i addr Ll h1
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, hi, Step.jump h1⟩
    · cases h
  | BNZ n r1 =>
    unfold_fstep
    split at h
    · rename_i m K h1
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, hi, Step.bnz h1⟩
    · cases h
  | BCall r1 r2 r3 =>
    unfold_fstep
    split at h
    · rename_i addr Ll B K h1 h2
      simp only [Option.some.injEq, unStack] at h
      subst h
      exact ⟨_, hi, Step.bCall h1 h2⟩
    · cases h
  | BRet =>
    unfold_fstep
    cases s with
    | nil => cases h
    | cons sf s =>
      obtain ⟨⟨jp, LPC'⟩, saved, r1, B⟩ := sf
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, R⟩, h1, h⟩ := h
      split at h
      · rename_i rl rpcl hr
        split at hr
        · cases hr
        · rename_i hf
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨⟨rfl⟩, rfl⟩ := hr
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨r', h2, rfl⟩ := h
          exact ⟨_, hi, Step.bRet h1 hf h2⟩
      · cases h
  | Lab r1 r2 =>
    unfold_fstep
    split at h
    · rename_i v K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨r', h2, rfl⟩ := h
      exact ⟨_, hi, Step.lab h1 h2⟩
    · cases h
  | PcLab r1 =>
    unfold_fstep
    simp only [Option.bind_eq_some_iff, Option.some.injEq, pc_lab] at h
    obtain ⟨r', h1, rfl⟩ := h
    exact ⟨_, hi, Step.pcLab h1⟩
  | PutLab l r1 =>
    unfold_fstep
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r', h1, rfl⟩ := h
    exact ⟨_, hi, Step.putLab h1⟩
  | Alloc r1 r2 r3 =>
    unfold_fstep
    split at h
    · rename_i i K Ll K' h1 h2
      split at h
      · rename_i dfp μ' h3
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨r', h4, rfl⟩ := h
        exact ⟨_, hi, Step.alloc h1 h2 h3 h4⟩
      · cases h
    · cases h
  | PGetOff r1 r2 =>
    unfold_fstep
    split at h
    · rename_i fp j' K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨r', h2, rfl⟩ := h
      exact ⟨_, hi, Step.pGetOff h1 h2⟩
    · cases h
  | PSetOff r1 r2 r3 =>
    unfold_fstep
    split at h
    · rename_i fp o K1 n K2 h1 h2
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨r', h3, rfl⟩ := h
      exact ⟨_, hi, Step.pSetOff h1 h2 h3⟩
    · cases h
  | MSize r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p K h1
      obtain ⟨fp, addr⟩ := p
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨C, h2, n, h3, r', h4, rfl⟩ := h
      exact ⟨_, hi, Step.mSize h1 h2 h3 h4⟩
    · cases h
  | MLab r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p K h1
      obtain ⟨fp, addr⟩ := p
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨C, h2, r', h3, rfl⟩ := h
      exact ⟨_, hi, Step.mLab h1 h2 h3⟩
    · cases h

end IFC.Lib
