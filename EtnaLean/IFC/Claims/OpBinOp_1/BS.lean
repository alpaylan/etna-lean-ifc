import EtnaLean.IFC.Claims.OpBinOp_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBinOp_1: bug soundness

On a member, both states are at the same `BinOp o r1 r2 r3` from the same observable PC
(`indist`). The operands that `member` reads separate: the two results differ
(`operandsSeparate_results`). The buggy table labels both results `L`, so register `r3`
of the two results is distinguishable (`regs_not_indist`), and `propSSNI_smart` answers
`some false`.
-/

namespace IFC.Claims.OpBinOp_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-! ## The operations separate -/

/-- `val_eq` is equality on values. -/
theorem val_eq_iff (v w : Value) : val_eq v w = true ↔ v = w := by
  cases v with
  | Vint a => cases w <;> simp [val_eq]
  | Vlab l => cases w <;> simp [val_eq]
  | Vptr p =>
    cases w with
    | Vptr q => cases p; cases q; simp [val_eq]
    | _ => simp [val_eq]

theorem mul_self_ne {a a' : Int} (h : a.natAbs ≠ a'.natAbs) : a * a ≠ a' * a' := by
  intro he
  apply h
  have : (a * a).natAbs = (a' * a').natAbs := by rw [he]
  rw [Int.natAbs_mul, Int.natAbs_mul] at this
  exact Nat.mul_self_inj.1 this

/-- The operand values that `operandsSeparate` accepts (`same`: one register used twice) make
`eval_binop` succeed in both states, with different results. -/
theorem operandsSeparate_results {o : BinOpT} {same : Bool} {ov ov' ow ow' : Option Value}
    (h : operandsSeparate o same ov ov' ow ow' = true) (hs : same = true → ov = ow ∧ ov' = ow') :
    ∃ v v' w w' res res', ov = some v ∧ ov' = some v' ∧ ow = some w ∧ ow' = some w' ∧
      eval_binop o v w = some res ∧ eval_binop o v' w' = some res' ∧ res ≠ res' := by
  unfold operandsSeparate at h
  split at h
  · -- BAdd
    rename_i a a' b b'
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [ne_eq, Value.Vint.injEq]
    unfold addSeparates at h
    cases same
    · simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
        ne_eq, beq_iff_eq] at h
      omega
    · obtain ⟨h1, h2⟩ := hs rfl
      simp only [Option.some.injEq, Value.Vint.injEq] at h1 h2
      subst h1 h2
      simp only [ite_true, bne_iff_ne, ne_eq] at h
      omega
  · -- BMult
    rename_i a a' b b'
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [ne_eq, Value.Vint.injEq]
    unfold multSeparates at h
    cases same
    · simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
        ne_eq, beq_iff_eq] at h
      rcases h with ⟨⟨ha, rfl⟩, hb⟩ | ⟨⟨rfl, hb⟩, ha⟩
      · exact fun he => ha (Int.eq_of_mul_eq_mul_right hb he)
      · exact fun he => hb (Int.eq_of_mul_eq_mul_left ha he)
    · obtain ⟨h1, h2⟩ := hs rfl
      simp only [Option.some.injEq, Value.Vint.injEq] at h1 h2
      subst h1 h2
      simp only [ite_true, bne_iff_ne, ne_eq] at h
      exact mul_self_ne h
  · -- BJoin
    rename_i l l' m m'
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [ne_eq, Value.Vlab.injEq]
    unfold joinSeparates at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      ne_eq] at h
    rcases h.2 with ⟨⟨⟨rfl, rfl⟩, hl⟩⟩ | ⟨⟨⟨rfl, rfl⟩, hm⟩⟩
    · rw [show Label.L = bot from rfl, Lib.join_bot_right, Lib.join_bot_right]; exact hl
    · rw [show Label.L = bot from rfl, Lib.join_bot_left, Lib.join_bot_left]; exact hm
  · -- BEq
    rename_i v v' w w'
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    unfold eqSeparates at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      ne_eq] at h
    simp only [val_eq_val, ne_eq, Value.Vint.injEq]
    have hv : ∀ x y, (if val_eq x y = true then (1 : Int) else 0) = if x = y then 1 else 0 := by
      intro x y; simp only [val_eq_iff]
    rw [hv, hv]
    intro heq
    rcases h.2 with ⟨⟨rfl, hne⟩, hor⟩ | ⟨⟨rfl, hne⟩, hor⟩ <;> rcases hor with rfl | rfl <;>
      (repeat' split at heq) <;> simp_all [Ne.symm hne]
  · cases h

/-! ## Registers -/

theorem registerContent_of_regValue {st : SState} {r : regId} {v : Value}
    (h : regValue st r = some v) : ∃ l, registerContent (st_regs st) r = some (Atm v l) := by
  unfold regValue at h
  split at h
  · rename_i l _
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, by assumption⟩
  · cases h

/-- Writing an existing register succeeds. -/
theorem registerUpdate_some {r : regSet} {i : regId} (a : Atom)
    (h : (registerContent r i).isSome = true) : ∃ r', registerUpdate r i a = some r' := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h0, hlt⟩ := Lib.nth_error_Z_some_iff.1 ⟨b, hb⟩
  simp only [registerUpdate, Lib.update_list_Z_eq]
  have hc : 0 ≤ i ∧ i.toNat < r.length := ⟨h0, by omega⟩
  simp only [hc, and_self, ite_true, Option.some.injEq, exists_eq']

/-- Writing two different values, both labelled `L`, into the same register makes the register
lists distinguishable. -/
theorem regs_not_indist {lab : Label} {rs1 rs2 rs1' rs2' : regSet} {i : regId} {v v' : Value}
    (hne : v ≠ v') (h1 : registerUpdate rs1 i (Atm v bot) = some rs1')
    (h2 : registerUpdate rs2 i (Atm v' bot) = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  have e1 := Lib.nth_error_Z_update h1 i
  have e2 := Lib.nth_error_Z_update h2 i
  simp only [ite_true] at e1 e2
  have := Lib.indist_list_nth_error_Z_some hi e1 e2
  simp [indist_atom, indist_value, bot, Lib.flows_L, hne] at this

/-! ## The blind predicate, unpacked -/

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ o r1 r2 r3, SState_instr_lookup st1 = some (.BinOp o r1 r2 r3) ∧
      is_low_SState st1 lab = true ∧ regExists st1 r3 = true ∧
      (regHidden lab st1 r1 || regHidden lab st1 r2) = true ∧
      operandsSeparate o (r1 == r2) (regValue st1 r1) (regValue st2 r1) (regValue st1 r2)
        (regValue st2 r2) = true := by
  simp only [member] at h
  cases hi : SState_instr_lookup st1 with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases i
    case BinOp o r1 r2 r3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hl, he⟩, hh⟩, hs⟩ := h
      exact ⟨o, r1, r2, r3, rfl, hl, he, hh, hs⟩
    all_goals cases h

/-! ## BS -/

/-- On a member, both buggy steps run, to states at the same PC whose register `r3` holds two
different values labelled `L`. -/
theorem member_steps {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory} {s1 s2 : List StackFrame}
    {rs1 rs2 : regSet} {pc1 pc2 : Ptr_atom}
    (hm : member (.Var lab (St im1 μ1 (.ST s1) rs1 pc1) (St im2 μ2 (.ST s2) rs2 pc2)) = true)
    (hind : indist lab (St im1 μ1 (.ST s1) rs1 pc1) (St im2 μ2 (.ST s2) rs2 pc2) = true) :
    ∃ st1' st2', fstep IFC.Sb_OpBinOp_1.rules (St im1 μ1 (.ST s1) rs1 pc1) = some st1' ∧
      fstep IFC.Sb_OpBinOp_1.rules (St im2 μ2 (.ST s2) rs2 pc2) = some st2' ∧
      is_low_SState st1' lab = true ∧
      indist_list indist_atom lab (st_regs st1') (st_regs st2') = false := by
  obtain ⟨o, r1, r2, r3, hi, hlow, hex, _, hsep⟩ := member_spec hm
  obtain ⟨j, LPC⟩ := pc1
  obtain ⟨rfl, _, rfl, _, hregs⟩ := Lib.indist_St_low hind hlow
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  have hs : (r1 == r2) = true → regValue (St im1 μ1 (.ST s1) rs1 (PAtm j LPC)) r1 =
      regValue (St im1 μ1 (.ST s1) rs1 (PAtm j LPC)) r2 ∧
      regValue (St im1 μ2 (.ST s2) rs2 (PAtm j LPC)) r1 =
      regValue (St im1 μ2 (.ST s2) rs2 (PAtm j LPC)) r2 := by
    intro h; rw [beq_iff_eq.1 h]; exact ⟨rfl, rfl⟩
  obtain ⟨v, v', w, w', res, res', hv, hv', hw, hw', he, he', hne⟩ :=
    operandsSeparate_results hsep hs
  obtain ⟨L1, c1⟩ := registerContent_of_regValue hv
  obtain ⟨L1', c1'⟩ := registerContent_of_regValue hv'
  obtain ⟨L2, c2⟩ := registerContent_of_regValue hw
  obtain ⟨L2', c2'⟩ := registerContent_of_regValue hw'
  simp only [st_regs] at c1 c1' c2 c2'
  have hex2 : (registerContent rs2 r3).isSome = true := by
    simp only [regExists, st_regs, Option.isSome_iff_exists, registerContent,
      Lib.nth_error_Z_some_iff] at hex ⊢
    rw [← Lib.indist_list_length hregs]; exact hex
  simp only [regExists, st_regs] at hex
  obtain ⟨rs1', u1⟩ := registerUpdate_some (Atm res bot) hex
  obtain ⟨rs2', u2⟩ := registerUpdate_some (Atm res' bot) hex2
  refine ⟨St im1 μ1 (.ST s1) rs1' (PAtm (j + 1) LPC), St im1 μ2 (.ST s2) rs2' (PAtm (j + 1) LPC),
    ?_, ?_, hlow, regs_not_indist hne u1 u2⟩
  · simp only [fstep_binOp_Sb hi, binOpStep, binOpRegs, c1, c2, he, bugLab, u1, Option.map_some]
  · simp only [fstep_binOp_Sb hi, binOpStep, binOpRegs, c1', c2', he', bugLab, u2, Option.map_some]

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, pc1⟩, ⟨im2, μ2, ⟨s2⟩, rs2, pc2⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨_, _, _, _, _, hlow, _⟩ := member_spec hm
  obtain ⟨⟨im1', μ1', ⟨s1'⟩, rs1', pc1'⟩, ⟨im2', μ2', ⟨s2'⟩, rs2', pc2'⟩, hs1, hs2, hlow', hregs⟩ :=
    member_steps hm hind
  have hind' : indist lab (St im1' μ1' (.ST s1') rs1' pc1') (St im2' μ2' (.ST s2') rs2' pc2') =
      false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨_, _, _, _, hr⟩ := Lib.indist_St_low h hlow'
    simp only [st_regs] at hregs
    rw [hregs] at hr; cases hr
  apply hP
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, hlow, hind', Bool.and_self, ite_true,
    Bool.false_and]

end IFC.Claims.OpBinOp_1
