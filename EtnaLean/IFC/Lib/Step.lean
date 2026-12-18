import EtnaLean.IFC.Lib.Reach
import EtnaLean.IFC.Impl
/-!
# IFC correctness: the step relation of the correct table

`Step st st'`: one rule per instruction, the `default_table` rule evaluated (its side condition
as a hypothesis, the result and PC labels as label expressions). `step_of_fstep`: every step of
`fstep default_table` is a `Step`. Inverting a `Step` replaces unfolding `fstep`.
-/

namespace IFC.Lib
open IFC Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

inductive Step : SState → SState → Prop where
  | lab {im μ s r j LPC r1 r2 v K r'} :
      nth_error_Z im j = some (Lab r1 r2) →
      registerContent r r1 = some (Atm v K) →
      registerUpdate r r2 (Atm (Vlab K) bot) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | pcLab {im μ s r j LPC r1 r'} :
      nth_error_Z im j = some (PcLab r1) →
      registerUpdate r r1 (Atm (Vlab LPC) bot) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | mLab {im μ s r j LPC r1 r2 p K C r'} :
      nth_error_Z im j = some (MLab r1 r2) →
      registerContent r r1 = some (Atm (Vptr p) K) →
      mlab μ p = some C →
      registerUpdate r r2 (Atm (Vlab C) K) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | putLab {im μ s r j LPC l r1 r'} :
      nth_error_Z im j = some (PutLab l r1) →
      registerUpdate r r1 (Atm (Vlab l) bot) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | bCall {im μ s r j LPC r1 r2 r3 addr Ll B K} :
      nth_error_Z im j = some (BCall r1 r2 r3) →
      registerContent r r1 = some (Atm (Vint addr) Ll) →
      registerContent r r2 = some (Atm (Vlab B) K) →
      Step (St im μ (.ST s) r (PAtm j LPC))
        (St im μ (.ST (SF (PAtm (j + 1) (join K LPC)) r r3 B :: s)) r (PAtm addr (join Ll LPC)))
  | bRet {im μ s r j LPC jp LPC' saved r1 B a R r'} :
      nth_error_Z im j = some BRet →
      registerContent r r1 = some (Atm a R) →
      flows (join R LPC) (join B LPC') = true →
      registerUpdate saved r1 (Atm a B) = some r' →
      Step (St im μ (.ST (SF (PAtm jp LPC') saved r1 B :: s)) r (PAtm j LPC))
        (St im μ (.ST s) r' (PAtm jp LPC'))
  | alloc {im μ s r j LPC r1 r2 r3 i K Ll K' dfp μ' r'} :
      nth_error_Z im j = some (Alloc r1 r2 r3) →
      registerContent r r1 = some (Atm (Vint i) K) →
      registerContent r r2 = some (Atm (Vlab Ll) K') →
      IFC.alloc i Ll (join K (join K' LPC)) (Atm (Vint 0) bot) μ = some (dfp, μ') →
      registerUpdate r r3 (Atm (Vptr (Ptr dfp 0)) (join K K')) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ' (.ST s) r' (PAtm (j + 1) LPC))
  | load {im μ s r j LPC r1 r2 p K v Ll C r'} :
      nth_error_Z im j = some (Load r1 r2) →
      registerContent r r1 = some (Atm (Vptr p) K) →
      IFC.load μ p = some (Atm v Ll) →
      mlab μ p = some C →
      registerUpdate r r2 (Atm v Ll) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) (join LPC (join K C))))
  | store {im μ s r j LPC r1 r2 p lp v lv lf μ'} :
      nth_error_Z im j = some (Store r1 r2) →
      registerContent r r1 = some (Atm (Vptr p) lp) →
      registerContent r r2 = some (Atm v lv) →
      mlab μ p = some lf →
      flows (join lp LPC) lf = true →
      IFC.store μ p (Atm v lv) = some μ' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ' (.ST s) r (PAtm (j + 1) LPC))
  | write {im μ s r j LPC r1 r2 p lp v lv v0 lv' lf μ'} :
      nth_error_Z im j = some (Write r1 r2) →
      registerContent r r1 = some (Atm (Vptr p) lp) →
      registerContent r r2 = some (Atm v lv) →
      IFC.load μ p = some (Atm v0 lv') →
      mlab μ p = some lf →
      flows (join (join LPC lp) lv) (join lf lv') = true →
      IFC.store μ p (Atm v lv') = some μ' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ' (.ST s) r (PAtm (j + 1) LPC))
  | jump {im μ s r j LPC r1 addr Ll} :
      nth_error_Z im j = some (Jump r1) →
      registerContent r r1 = some (Atm (Vint addr) Ll) →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r (PAtm addr (join LPC Ll)))
  | bnz {im μ s r j LPC n r1 m K} :
      nth_error_Z im j = some (BNZ n r1) →
      registerContent r r1 = some (Atm (Vint m) K) →
      Step (St im μ (.ST s) r (PAtm j LPC))
        (St im μ (.ST s) r (PAtm (if (m == 0) = true then j + 1 else j + n) (join K LPC)))
  | pSetOff {im μ s r j LPC r1 r2 r3 fp o K1 n K2 r'} :
      nth_error_Z im j = some (PSetOff r1 r2 r3) →
      registerContent r r1 = some (Atm (Vptr (Ptr fp o)) K1) →
      registerContent r r2 = some (Atm (Vint n) K2) →
      registerUpdate r r3 (Atm (Vptr (Ptr fp n)) (join K1 K2)) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | put {im μ s r j LPC x r1 r'} :
      nth_error_Z im j = some (Put x r1) →
      registerUpdate r r1 (Atm (Vint x) bot) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | binOp {im μ s r j LPC o r1 r2 r3 v1 L1 v2 L2 v r'} :
      nth_error_Z im j = some (BinOp o r1 r2 r3) →
      registerContent r r1 = some (Atm v1 L1) →
      registerContent r r2 = some (Atm v2 L2) →
      eval_binop o v1 v2 = some v →
      registerUpdate r r3 (Atm v (join L1 L2)) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | nop {im μ s r j LPC} :
      nth_error_Z im j = some Nop →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r (PAtm (j + 1) LPC))
  | mSize {im μ s r j LPC r1 r2 p K C n r'} :
      nth_error_Z im j = some (MSize r1 r2) →
      registerContent r r1 = some (Atm (Vptr p) K) →
      mlab μ p = some C →
      msize μ p = some n →
      registerUpdate r r2 (Atm (Vint n) C) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) (join LPC K)))
  | pGetOff {im μ s r j LPC r1 r2 fp j' K r'} :
      nth_error_Z im j = some (PGetOff r1 r2) →
      registerContent r r1 = some (Atm (Vptr (Ptr fp j')) K) →
      registerUpdate r r2 (Atm (Vint j') K) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))
  | mov {im μ s r j LPC r1 r2 v K r'} :
      nth_error_Z im j = some (Mov r1 r2) →
      registerContent r r1 = some (Atm v K) →
      registerUpdate r r2 (Atm v K) = some r' →
      Step (St im μ (.ST s) r (PAtm j LPC)) (St im μ (.ST s) r' (PAtm (j + 1) LPC))

set_option hygiene false in
/-- Unfold `fstep default_table` at `h`, the instruction found by `hi`. -/
local macro "unfold_fstep" : tactic =>
  `(tactic| simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
    Option.bind_eq_bind, Option.bind_some, run_tmr, default_table, apply_rule, mk_eval_var,
    eval_cond, eval_expr] at h)

theorem step_of_fstep {st st' : SState} (h : fstep default_table st = some st') : Step st st' := by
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
    exact Step.put hi h1
  | Mov r1 r2 =>
    unfold_fstep
    split at h
    · rename_i v K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨r', h2, rfl⟩ := h
      exact Step.mov hi h1 h2
    · cases h
  | Load r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨v, Ll⟩, h2, C, h3, r', h4, rfl⟩ := h
      exact Step.load hi h1 h2 h3 h4
    · cases h
  | Store r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p lp v lv h1 h2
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
          exact Step.store hi h1 h2 h3 hf h4
      · cases h
    · cases h
  | Write r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p lp v lv h1 h2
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
          exact Step.write hi h1 h2 h3 h4 hf h5
      · cases h
    · cases h
  | BinOp o r1 r2 r3 =>
    unfold_fstep
    split at h
    · rename_i v1 L1 v2 L2 h1 h2
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨v, h3, r', h4, rfl⟩ := h
      exact Step.binOp hi h1 h2 h3 h4
    · cases h
  | Nop =>
    unfold_fstep
    simp only [Option.some.injEq] at h
    subst h
    exact Step.nop hi
  | Halt => unfold_fstep; cases h
  | Jump r1 =>
    unfold_fstep
    split at h
    · rename_i addr Ll h1
      simp only [Option.some.injEq] at h
      subst h
      exact Step.jump hi h1
    · cases h
  | BNZ n r1 =>
    unfold_fstep
    split at h
    · rename_i m K h1
      simp only [Option.some.injEq] at h
      subst h
      exact Step.bnz hi h1
    · cases h
  | BCall r1 r2 r3 =>
    unfold_fstep
    split at h
    · rename_i addr Ll B K h1 h2
      simp only [Option.some.injEq, unStack] at h
      subst h
      exact Step.bCall hi h1 h2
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
          exact Step.bRet hi h1 hf h2
      · cases h
  | Lab r1 r2 =>
    unfold_fstep
    split at h
    · rename_i v K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨r', h2, rfl⟩ := h
      exact Step.lab hi h1 h2
    · cases h
  | PcLab r1 =>
    unfold_fstep
    simp only [Option.bind_eq_some_iff, Option.some.injEq, pc_lab] at h
    obtain ⟨r', h1, rfl⟩ := h
    exact Step.pcLab hi h1
  | PutLab l r1 =>
    unfold_fstep
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r', h1, rfl⟩ := h
    exact Step.putLab hi h1
  | Alloc r1 r2 r3 =>
    unfold_fstep
    split at h
    · rename_i i K Ll K' h1 h2
      split at h
      · rename_i dfp μ' h3
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨r', h4, rfl⟩ := h
        exact Step.alloc hi h1 h2 h3 h4
      · cases h
    · cases h
  | PGetOff r1 r2 =>
    unfold_fstep
    split at h
    · rename_i fp j' K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨r', h2, rfl⟩ := h
      exact Step.pGetOff hi h1 h2
    · cases h
  | PSetOff r1 r2 r3 =>
    unfold_fstep
    split at h
    · rename_i fp o K1 n K2 h1 h2
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨r', h3, rfl⟩ := h
      exact Step.pSetOff hi h1 h2 h3
    · cases h
  | MSize r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨C, h2, n, h3, r', h4, rfl⟩ := h
      exact Step.mSize hi h1 h2 h3 h4
    · cases h
  | MLab r1 r2 =>
    unfold_fstep
    split at h
    · rename_i p K h1
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨C, h2, r', h3, rfl⟩ := h
      exact Step.mLab hi h1 h2 h3
    · cases h

end IFC.Lib
