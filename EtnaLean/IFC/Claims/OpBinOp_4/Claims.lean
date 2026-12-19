import EtnaLean.IFC.Claims.OpBinOp_4.Pred
import EtnaLean.IFC.Lib.SSNI
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpBinOp_4: the claims

The mutant's `BinOp` rule is `≪ TRUE , JOIN Lab1 Lab2 , BOT ≫` (the base: `LabPC`): a `BinOp`
step sets the new PC label to `L`, and changes nothing else.

- **BS** (`bug_soundness`): PROVED. On a member, both steps run and lower the PC to `L`, so
  `propSSNI_smart` takes the "high → low" branch and compares the results with `indist`, which
  fails on the difference outside the destination register that `member` asks for.
- **FC** (`fix_correctness`): PROVED, from `IFC.Lib.ssni_smart_correct` (no hypothesis).
- **FS** (`fix_soundness_refuted`): REFUTED. A `BinOp` at a PC label other than `L` that `lab`
  cannot observe, with two equal states, is not a member, and the two tables give different PC
  labels.
- **FS quantified**: the exact footprint `stepChanged` (some state is at an enabled `BinOp`
  whose PC label is not `L`), a pure input condition: `footprint_eq`, `footprint_ne`;
  `member ⊆ stepChanged` (`member_stepChanged`); `stepChanged ∖ member` has both collateral
  changes (`collateral_witness`, P holds) and predicate misses (`miss_witness`, P fails).
-/

namespace IFC.Claims.OpBinOp_4
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBinOp_4.rules st1, fstep IFC.Sb_OpBinOp_4.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## One `BinOp` step, under either table -/

/-- The registers after `BinOp o r1 r2 r3` (the result label is `join` of the operand labels in
both tables), or `none` when the step is stuck. -/
def binOpRegs (r : regSet) (o : BinOpT) (r1 r2 r3 : regId) : Option regSet :=
  match registerContent r r1, registerContent r r2 with
  | some (Atm v1 L1), some (Atm v2 L2) =>
    match eval_binop o v1 v2 with
    | some v => registerUpdate r r3 (Atm v (join L1 L2))
    | none => none
  | _, _ => none

/-- A `BinOp` step under a table whose `BinOp` rule is `≪ TRUE , JOIN Lab1 Lab2 , e ≫`, where
`e` evaluates to `pcl`. -/
def binOpStep (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int) (o : BinOpT)
    (r1 r2 r3 : regId) (pcl : Label) : Option SState :=
  (binOpRegs r o r1 r2 r3).map fun r' => St im μ σ r' (PAtm (j + 1) pcl)

theorem fstep_binOp_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {o : BinOpT} {r1 r2 r3 : regId} (hi : nth_error_Z im j = some (BinOp o r1 r2 r3)) :
    fstep IFC.Sb_OpBinOp_4.rules (St im μ σ r (PAtm j LPC)) = binOpStep im μ σ r j o r1 r2 r3 bot := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, binOpStep, binOpRegs]
  have hrt : ∀ L1 L2, run_tmr IFC.Sb_OpBinOp_4.rules .OpBinOp #v[L1, L2] LPC = some (some (join L1 L2), bot) :=
    fun _ _ => rfl
  cases registerContent r r1 with
  | none => rfl
  | some a1 =>
    cases registerContent r r2 with
    | none => cases a1; rfl
    | some a2 =>
      obtain ⟨v1, L1⟩ := a1
      obtain ⟨v2, L2⟩ := a2
      simp only [hrt]
      cases eval_binop o v1 v2 with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases registerUpdate r r3 (Atm v (join L1 L2)) <;> rfl

theorem fstep_binOp_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {o : BinOpT} {r1 r2 r3 : regId} (hi : nth_error_Z im j = some (BinOp o r1 r2 r3)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = binOpStep im μ σ r j o r1 r2 r3 LPC := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, binOpStep, binOpRegs]
  have hrt : ∀ L1 L2, run_tmr IFC.Sf.rules .OpBinOp #v[L1, L2] LPC = some (some (join L1 L2), LPC) :=
    fun _ _ => rfl
  cases registerContent r r1 with
  | none => rfl
  | some a1 =>
    cases registerContent r r2 with
    | none => cases a1; rfl
    | some a2 =>
      obtain ⟨v1, L1⟩ := a1
      obtain ⟨v2, L2⟩ := a2
      simp only [hrt]
      cases eval_binop o v1 v2 with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases registerUpdate r r3 (Atm v (join L1 L2)) <;> rfl

/-- `operandsFit` is exactly "`eval_binop` is defined". -/
theorem eval_binop_isSome (o : BinOpT) (v1 v2 : Value) :
    (eval_binop o v1 v2).isSome = operandsFit o v1 v2 := by
  cases o <;> cases v1 <;> cases v2 <;> rfl

theorem update_list_Z_isSome {A : Type} (l : List A) (i : Int) (y : A) :
    (update_list_Z l i y).isSome = (decide (0 ≤ i) && decide (i < (l.length : Int))) := by
  rw [IFC.Lib.update_list_Z_eq]
  by_cases h0 : 0 ≤ i <;> by_cases h1 : i < (l.length : Int) <;> simp [h0, h1] <;> omega

/-- The step runs exactly when `binOpEnabled` holds. -/
theorem binOpRegs_isSome (r : regSet) (o : BinOpT) (r1 r2 r3 : regId) :
    (binOpRegs r o r1 r2 r3).isSome = binOpEnabled o r1 r2 r3 r := by
  unfold binOpRegs binOpEnabled
  cases registerContent r r1 with
  | none => rfl
  | some a1 =>
    cases registerContent r r2 with
    | none => cases a1; rfl
    | some a2 =>
      obtain ⟨v1, L1⟩ := a1
      obtain ⟨v2, L2⟩ := a2
      simp only
      rw [← eval_binop_isSome]
      cases eval_binop o v1 v2 <;> simp [registerUpdate, update_list_Z_isSome]

theorem binOpRegs_update {r r' : regSet} {o : BinOpT} {r1 r2 r3 : regId}
    (h : binOpRegs r o r1 r2 r3 = some r') : ∃ a, update_list_Z r r3 a = some r' := by
  unfold binOpRegs at h
  split at h
  · split at h
    · exact ⟨_, h⟩
    · cases h
  · cases h

/-! ## Registers: a difference outside the destination survives the update -/

/-- When every index from `n` on differs from `skip`, `regsDifferOutside` says the lists are
not `indist_list`. -/
theorem regsDifferOutside_above {lab : Label} {skip : Int} :
    ∀ (n : Nat) (rs1 rs2 : regSet), skip < n → regsDifferOutside lab skip n rs1 rs2 = true →
      indist_list indist_atom lab rs1 rs2 = false
  | _, [], [], _, h => by simp [regsDifferOutside] at h
  | n, a1 :: rs1, a2 :: rs2, hlt, h => by
    simp only [regsDifferOutside, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [Lib.indist_list_cons, Bool.and_eq_false_iff]
    rcases h with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (regsDifferOutside_above (n + 1) rs1 rs2 (by omega) h)
  | _, [], _ :: _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl

/-- `regsDifferOutside` at the update index `n + m` (lists indexed from `n`): after updating both
lists at `m`, they are not `indist_list`. -/
theorem regsDifferOutside_update {lab : Label} {a1 a2 : Atom} :
    ∀ (n m : Nat) (rs1 rs2 rs1' rs2' : regSet),
      regsDifferOutside lab ((n : Int) + (m : Int)) n rs1 rs2 = true →
      update_list rs1 m a1 = some rs1' → update_list rs2 m a2 = some rs2' →
      indist_list indist_atom lab rs1' rs2' = false
  | n, 0, b1 :: rs1, b2 :: rs2, rs1', rs2', h, h1, h2 => by
    simp only [update_list, Option.some.injEq] at h1 h2
    subst h1 h2
    simp only [regsDifferOutside, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    rw [Lib.indist_list_cons, Bool.and_eq_false_iff]
    rcases h with ⟨hne, _⟩ | h
    · exact absurd (by omega) hne
    · exact Or.inr (regsDifferOutside_above (n + 1) rs1 rs2 (by omega) h)
  | n, m + 1, b1 :: rs1, b2 :: rs2, rs1', rs2', h, h1, h2 => by
    cases e1 : update_list rs1 m a1 <;> cases e2 : update_list rs2 m a2 <;>
      simp only [update_list, e1, e2, reduceCtorEq, Option.some.injEq] at h1 h2
    subst h1 h2
    have hidx : ((n : Int) + ((m + 1 : Nat) : Int)) = ((n + 1 : Nat) : Int) + (m : Int) := by omega
    simp only [regsDifferOutside, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [Lib.indist_list_cons, Bool.and_eq_false_iff]
    rcases h with ⟨_, h⟩ | h
    · exact Or.inl h
    · rw [hidx] at h
      exact Or.inr (regsDifferOutside_update (n + 1) m rs1 rs2 _ _ h e1 e2)
  | _, _, [], _, _, _, _, h1, _ => by simp [update_list] at h1
  | _, _, _ :: _, [], _, _, _, _, h2 => by simp [update_list] at h2

/-- If the register sets differ observably outside `r3`, they still do after writing `r3`. -/
theorem regs_not_indist {lab : Label} {r3 : regId} {rs1 rs2 rs1' rs2' : regSet} {a1 a2 : Atom}
    (h : regsDifferOutside lab r3 0 rs1 rs2 = true) (h1 : update_list_Z rs1 r3 a1 = some rs1')
    (h2 : update_list_Z rs2 r3 a2 = some rs2') : indist_list indist_atom lab rs1' rs2' = false := by
  unfold update_list_Z at h1 h2
  split at h1
  · cases h1
  · rename_i hr
    rw [ite_eq_right hr] at h2
    have hidx : (((0 : Nat) : Int) + (r3.toNat : Int)) = r3 := by omega
    exact regsDifferOutside_update 0 r3.toNat rs1 rs2 _ _ (by rw [hidx]; exact h) h1 h2

/-! ## The blind predicate, unpacked -/

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ o r1 r2 r3, SState_instr_lookup st1 = some (.BinOp o r1 r2 r3) ∧
      SState_instr_lookup st2 = some (.BinOp o r1 r2 r3) ∧ is_low_SState st1 lab = false ∧
      binOpEnabled o r1 r2 r3 (st_regs st1) = true ∧ binOpEnabled o r1 r2 r3 (st_regs st2) = true ∧
      differOutsideDest lab r3 st1 st2 = true := by
  simp only [member] at h
  cases hi : SState_instr_lookup st1 with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases i
    case BinOp o r1 r2 r3 =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h2, hl⟩, he1⟩, he2⟩, hd⟩ := h
      exact ⟨o, r1, r2, r3, rfl, h2, hl, he1, he2, hd⟩
    all_goals cases h

/-! ## BS: bug soundness -/

/-- On an enabled `BinOp`, the buggy step lowers the PC to `L` and writes the destination. -/
theorem fstep_Sb_enabled {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {o : BinOpT} {r1 r2 r3 : regId}
    (hi : nth_error_Z im j = some (BinOp o r1 r2 r3)) (he : binOpEnabled o r1 r2 r3 r = true) :
    ∃ r' a, update_list_Z r r3 a = some r' ∧
      fstep IFC.Sb_OpBinOp_4.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) bot)) := by
  rw [fstep_binOp_Sb hi, binOpStep]
  rw [← binOpRegs_isSome] at he
  cases hr : binOpRegs r o r1 r2 r3 with
  | none => rw [hr] at he; cases he
  | some r' =>
    obtain ⟨a, ha⟩ := binOpRegs_update hr
    exact ⟨r', a, ha, rfl⟩

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ := x
  obtain ⟨o, r1, r2, r3, hi1, hi2, hhigh, he1, he2, hd⟩ := member_spec hm
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi1 hi2 he1 he2
  obtain ⟨rs1', a1, hu1, hs1⟩ := fstep_Sb_enabled (μ := μ1) (σ := .ST s1) (LPC := LPC1) hi1 he1
  obtain ⟨rs2', a2, hu2, hs2⟩ := fstep_Sb_enabled (μ := μ2) (σ := .ST s2) (LPC := LPC2) hi2 he2
  -- the two results are distinguishable: their PCs are observable, and they differ in the PC
  -- index, the stack, or a register other than `r3`
  have hind : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot))
      (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨_, _, hc⟩ := Lib.indist_St.1 h
    have hl : flows (pc_lab (PAtm (j1 + 1) bot)) lab = true := Lib.flows_L lab
    rw [ite_eq_left (Or.inl hl)] at hc
    obtain ⟨hpc, hst, hrg⟩ := hc
    simp only [differOutsideDest, pcIndex, st_pc, st_stack, st_regs, Bool.or_eq_true,
      bne_iff_ne, ne_eq, Bool.not_eq_true'] at hd
    rcases hd with (hj | hs) | hr
    · injection hpc with hj'; omega
    · rw [Lib.indist_stack_iff, hst] at hs; cases hs
    · rw [regs_not_indist hr hu1 hu2] at hrg; cases hrg
  intro hP
  apply hP
  simp only [Valid, validB] at hv
  have hl1 : is_low_SState (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot)) lab = true :=
    Lib.flows_L lab
  have hl2 : is_low_SState (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) lab = true :=
    Lib.flows_L lab
  simp only [propSSNI_smart, hv, hs1, hs2, hhigh, hl1, hl2, hind, ite_true, Bool.false_and,
    Bool.false_eq_true, ite_false]

/-! ## FC: fix correctness -/

/-- `Pf` holds everywhere: it is `Spec.prop_SSNI_smart` (`IFC.Sf.rules` is `default_table`). -/
theorem pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

/-! ## FS: the footprint of the fix -/

/-- The state is at a `BinOp` that runs (operands fit, destination in range) from a PC whose
label is not `L`: exactly where the two tables' steps differ. -/
def binOpChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BinOp o r1 r2 r3) => binOpEnabled o r1 r2 r3 (st_regs st) && pc_lab (st_pc st) != bot
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `BinOp` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => binOpChanges st1 || binOpChanges st2

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpBinOp_4.rules st = fstep IFC.Sf.rules st ↔ binOpChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp [fstep, binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case BinOp o r1 r2 r3 =>
      rw [fstep_binOp_Sb hi, fstep_binOp_Sf hi]
      simp only [binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, pc_lab,
        hi, ← binOpRegs_isSome, binOpStep]
      cases binOpRegs r o r1 r2 r3 with
      | none => simp
      | some r' =>
        simp only [Option.map_some, Option.some.injEq, St.injEq, PAtm.injEq, true_and,
          Option.isSome_some, Bool.true_and, bne_eq_false_iff_eq]
        exact eq_comm
    all_goals
      simp only [binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, iff_true]
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

theorem footprint_eq (x : Input) (h : stepChanged x = false) : Sb x = Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_false_iff] at h
  simp only [Sb, Sf, (fstep_eq_iff st1).2 h.1, (fstep_eq_iff st2).2 h.2]

theorem footprint_ne (x : Input) (h : stepChanged x = true) : Sb x ≠ Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_true] at h
  intro he
  simp only [Sb, Sf, Prod.mk.injEq] at he
  rcases h with h | h
  · rw [(fstep_eq_iff st1).1 he.1] at h; cases h
  · rw [(fstep_eq_iff st2).1 he.2] at h; cases h

/-- FS under the footprint hypothesis. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → member x = false → stepChanged x = false → Sb x = Sf x :=
  fun x _ _ h => footprint_eq x h

/-- b ⊆ ¬r: every member is at a changed step. -/
theorem member_stepChanged (x : Input) (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨o, r1, r2, r3, hi1, _, hhigh, he1, _, _⟩ := member_spec h
  have hpc : (pc_lab (st_pc st1) != bot) = true := by
    obtain ⟨_, _, _, _, ⟨j, LPC⟩⟩ := st1
    cases LPC <;> cases lab <;> simp_all [is_low_SState, st_pc, pc_lab, bot, flows] <;> rfl
  simp [stepChanged, binOpChanges, hi1, he1, hpc]

/-! ## Witnesses -/

/-- One register holding `Vint v` at `L`, `BinOp BAdd 0 0 0` at PC `0` with label `pcl`. -/
def wState (pcl : Label) (v : Int) : SState :=
  St [BinOp .BAdd 0 0 0] (Memory.empty Atom) (.ST []) [Atm (Vint v) .L] (PAtm 0 pcl)

/-- FS refuted: two equal states at a `BinOp` with PC label `H`, observer `L`. -/
def fsWitness : Input := .Var .L (wState .H 0) (wState .H 0)

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- A predicate miss (in ¬r ∖ b): the operand differs, so only the destination register differs
after the step (OUTCOME.md, gap 1); not a member, and P fails. -/
def missWitness : Input := .Var .L (wState .H 0) (wState .H 1)

theorem miss_witness :
    Valid missWitness ∧ member missWitness = false ∧ stepChanged missWitness = true ∧
      ¬ P missWitness := by
  unfold Valid P Holds; decide

end IFC.Claims.OpBinOp_4
