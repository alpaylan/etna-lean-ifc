import EtnaLean.IFC.Claims.OpPSetOff_1.BS
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpPSetOff_1: the footprint of the fix

The two tables' steps differ exactly on a `PSetOff r1 r2 r3` that runs (`r1` holds a pointer,
`r2` an integer, `r3` exists) and whose operand labels `K1`, `K2` do not join to `L`: the buggy
pointer is labelled `L`, the base pointer `join K1 K2` (`fstep_eq_iff`). `pSetOffChanges` is that
condition, a pure input condition on the instruction at the PC and the registers it reads.
-/

namespace IFC.Claims.OpPSetOff_1
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-- The state is at a `PSetOff r1 r2 r3` that runs (`r1` holds a pointer, `r2` an integer, `r3`
exists) and whose operand labels do not join to `L`. -/
def pSetOffChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.PSetOff r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vptr _) K1), some (Atm (Vint _) K2) =>
      (registerContent (st_regs st) r3).isSome && join K1 K2 != bot
    | _, _ => false
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `PSetOff` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => pSetOffChanges st1 || pSetOffChanges st2

/-- Writing `a` or `b` to register `i` gives the same result iff `i` is absent or `a = b`. -/
theorem registerUpdate_eq_iff (r : regSet) (i : regId) (a b : Atom) :
    registerUpdate r i a = registerUpdate r i b ↔
      ((registerContent r i).isSome && a != b) = false := by
  simp only [registerUpdate, registerContent, Lib.update_list_Z_eq, Lib.nth_error_Z_eq]
  by_cases hc : 0 ≤ i ∧ i.toNat < r.length
  · have hlt := hc.2
    simp only [hc, and_self, ite_true, Option.some.injEq, List.getElem?_eq_getElem hlt,
      Option.isSome_some, Bool.true_and, bne_eq_false_iff_eq]
    constructor
    · intro h
      have := congrArg (fun l => l[i.toNat]?) h
      simpa [List.getElem?_set, hlt] using this
    · intro h; rw [h]
  · simp only [hc, ite_false, true_iff]
    by_cases h0 : 0 ≤ i
    · have : ¬ i.toNat < r.length := fun h => hc ⟨h0, h⟩
      simp [h0, List.getElem?_eq_none (Nat.le_of_not_lt this)]
    · simp [h0]

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpPSetOff_1.rules st = fstep IFC.Sf.rules st ↔ pSetOffChanges st = false := by
  by_cases hb : ∃ r1 r2 r3, SState_instr_lookup st = some (PSetOff r1 r2 r3)
  · obtain ⟨r1, r2, r3, hi⟩ := hb
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    rw [fstep_pSetOff_Sb hi, fstep_pSetOff_Sf hi]
    simp only [pSetOffChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi,
      pSetOffStep, pSetOffRegs]
    have hf : ∀ a b : Option regSet, (a.map fun r' => St im μ σ r' (PAtm (j + 1) LPC)) =
        (b.map fun r' => St im μ σ r' (PAtm (j + 1) LPC)) ↔ a = b := by
      intro a b; cases a <;> cases b <;> simp
    cases registerContent r r1 with
    | none => simp
    | some a =>
      obtain ⟨v, K1⟩ := a
      cases v with
      | Vptr p =>
        obtain ⟨fp, off⟩ := p
        cases registerContent r r2 with
        | none => simp
        | some a2 =>
          obtain ⟨v2, K2⟩ := a2
          cases v2 with
          | Vint n =>
            have hl : (Atm (Vptr (Ptr fp n)) (bugLab K1 K2) != Atm (Vptr (Ptr fp n)) (join K1 K2))
                = (join K1 K2 != bot) := by
              rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, Atom.Atm.injEq, bugLab]
              exact ⟨fun h e => h ⟨rfl, e.symm⟩, fun h e => h e.2.symm⟩
            simp only
            rw [hf, registerUpdate_eq_iff, hl]
          | _ => simp
      | _ => cases registerContent r r2 <;> simp
  · have hb' : ∀ r1 r2 r3, SState_instr_lookup st ≠ some (PSetOff r1 r2 r3) :=
      fun r1 r2 r3 h => hb ⟨r1, r2, r3, h⟩
    rw [fstep_eq_of_not_pSetOff hb', iff_true_left rfl]
    unfold pSetOffChanges
    split
    · rename_i r1 r2 r3 h; exact absurd h (hb' r1 r2 r3)
    · rfl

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

/-! ## b ⊆ ¬r on valid inputs -/

theorem join_eq_bot {K1 K2 : Label} (h : join K1 K2 = bot) : K1 = bot ∧ K2 = bot := by
  cases K1 <;> cases K2 <;> simp_all [join, bot]

/-- On a state with `PSetOff` operands, `pSetOffChanges` is `join K1 K2 ≠ L`. -/
theorem pSetOffChanges_of_operands {st : SState} {r1 r2 r3 : regId} {fp : mframe} {off n : Int}
    {K1 K2 : Label} {a3 : Atom} (hi : SState_instr_lookup st = some (PSetOff r1 r2 r3))
    (c1 : registerContent (st_regs st) r1 = some (Atm (Vptr (Ptr fp off)) K1))
    (c2 : registerContent (st_regs st) r2 = some (Atm (Vint n) K2))
    (c3 : registerContent (st_regs st) r3 = some a3) :
    pSetOffChanges st = (join K1 K2 != bot) := by
  simp [pSetOffChanges, hi, c1, c2, c3]

/-- In a well-formed state, a pointer whose frame reaches a frame stamped too high is not
labelled `L`, so the step changes. -/
theorem pSetOffChanges_of_reachesHigh {st : SState} {fp : mframe} {n : Int}
    (hwf : well_formed st = true) (ho : psetoffOperands st = some (fp, n))
    (hh : frameReachesHighStamp st fp = true) : pSetOffChanges st = true := by
  obtain ⟨r1, r2, r3, off, K1, K2, a3, hi, c1, c2, c3⟩ := psetoffOperands_spec ho
  rw [pSetOffChanges_of_operands hi c1 c2 c3, bne_iff_ne]
  intro hj
  obtain ⟨rfl, -⟩ := join_eq_bot hj
  obtain ⟨l, mf, hl, hmf, hs⟩ := frameReachesHighStamp_spec hh
  have hfp : Lib.Reach l st fp :=
    Lib.Reach.root (Or.inl ⟨hl, Lib.mem_of_nth_error_Z c1⟩) ⟨off, bot, rfl, Lib.flows_bot l⟩
  have := Lib.well_formed_iff.1 hwf l mf (reach_of_mem_reachableFromFrame rfl hfp hmf)
  rw [hs] at this; cases this

/-- b ⊆ ¬r on valid inputs. A frame reaching a too-high stamp needs a hidden pointer label
(`pSetOffChanges_of_reachesHigh`); at an observable PC, differing frames or offsets need a
hidden pointer or integer label (`indist` of the registers). -/
theorem member_stepChanged (x : Input) (hv : Valid x) (h : member x = true) :
    stepChanged x = true := by
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, pc2⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨fp1, n1, ho1, hlowCase, hhighCase⟩ := member_spec h
  simp only [stepChanged, Bool.or_eq_true]
  simp only [st_pc, pc_lab] at hlowCase hhighCase
  cases hl : flows LPC1 lab
  · exact Or.inl (pSetOffChanges_of_reachesHigh hwf1 ho1 (hhighCase hl))
  · obtain ⟨fp2, n2, ho2, hcase⟩ := hlowCase hl
    rcases hcase with hne | hh1 | hh2
    · left
      obtain ⟨rfl, -, rfl, -, hregs⟩ := Lib.indist_St_low hind hl
      obtain ⟨r1, r2, r3, off1, K1, K2, a3, hi1, c1, c2, c3⟩ := psetoffOperands_spec ho1
      obtain ⟨r1', r2', r3', off2, K1', K2', a3', hi2, c1', c2', -⟩ := psetoffOperands_spec ho2
      have hsame : SState_instr_lookup (St im1 μ2 (.ST s2) rs2 (PAtm j1 LPC1)) =
          SState_instr_lookup (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) := rfl
      rw [hsame, hi1] at hi2
      cases hi2
      simp only [st_regs] at c1 c2 c1' c2'
      rw [pSetOffChanges_of_operands hi1 c1 c2 c3, bne_iff_ne]
      intro hj
      obtain ⟨rfl, rfl⟩ := join_eq_bot hj
      have ha1 := Lib.indist_list_nth_error_Z_some hregs c1 c1'
      have ha2 := Lib.indist_list_nth_error_Z_some hregs c2 c2'
      simp only [indist_atom, indist_value, bot, Lib.flows_L, isHigh, isLow, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq, Value.Vptr.injEq, Pointer.Ptr.injEq,
        Value.Vint.injEq] at ha1 ha2
      rcases hne with hne | hne
      · exact hne ha1.2.1
      · exact hne ha2.2
    · exact Or.inl (pSetOffChanges_of_reachesHigh hwf1 ho1 hh1)
    · exact Or.inr (pSetOffChanges_of_reachesHigh hwf2 ho2 hh2)

end IFC.Claims.OpPSetOff_1
