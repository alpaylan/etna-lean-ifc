import EtnaLean.IFC.Claims.OpPSetOff_2.BS
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpPSetOff_2: the footprint of the fix

The two tables' steps differ exactly on a `PSetOff r1 r2 r3` that runs (`r1` holds a pointer
labelled `K1`, `r2` an integer labelled `K2`, `r3` exists) with `K1 ≠ join K1 K2`: the buggy
pointer is labelled `K1`, the base pointer `join K1 K2` (`fstep_eq_iff`). `pSetOffChanges` is
that condition, a pure input condition on the instruction at the PC and the registers it reads.
-/

namespace IFC.Claims.OpPSetOff_2
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-- The state is at a `PSetOff r1 r2 r3` that runs (`r1` holds a pointer, `r2` an integer and
`r3` exists) and whose pointer label `K1` is not `join K1 K2` (`K2` the integer's label). -/
def pSetOffChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.PSetOff r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vptr _) K1), some (Atm (Vint _) K2) =>
      (registerContent (st_regs st) r3).isSome && K1 != join K1 K2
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
    fstep IFC.Sb_OpPSetOff_2.rules st = fstep IFC.Sf.rules st ↔ pSetOffChanges st = false := by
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
    rw [hf]
    cases registerContent r r1 with
    | none => simp
    | some a1 =>
      obtain ⟨v1, K1⟩ := a1
      cases v1 with
      | Vptr p =>
        obtain ⟨fp, off⟩ := p
        cases registerContent r r2 with
        | none => simp
        | some a2 =>
          obtain ⟨v2, K2⟩ := a2
          cases v2 with
          | Vint n =>
            have hl : (Atm (Vptr (Ptr fp n)) (bugLab K1 K2) != Atm (Vptr (Ptr fp n)) (join K1 K2))
                = (K1 != join K1 K2) := by
              rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, Atom.Atm.injEq, bugLab]
              exact ⟨fun h e => h ⟨rfl, e⟩, fun h e => h e.2⟩
            simp only
            rw [registerUpdate_eq_iff, hl]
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

/-- b ⊆ ¬r on valid inputs: on a member, `indist` at the observable PC makes the labels `K2` of
`r2` equal, and the differing integers make `K2` hidden. `K1` is observable, so `K2` does not
flow to `K1`, and `join K1 K2 ≠ K1`. -/
theorem member_stepChanged (x : Input) (hv : Valid x) (h : member x = true) :
    stepChanged x = true := by
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, pc1⟩, ⟨im2, μ2, ⟨s2⟩, rs2, pc2⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨r1, r2, r3, n1, n2, hi, -, hl, -, hp1, -, he1, -, hn1, hn2, hne⟩ := member_spec h
  obtain ⟨_, _, _, _, hregs⟩ := Lib.indist_St_low hv.1.1 hl
  simp only [st_regs] at hp1 he1 hn1 hn2
  obtain ⟨fp, o, K1, c1, hK1⟩ := registerContent_of_lowPointerReg hp1
  obtain ⟨K2, c2⟩ := registerContent_of_intReg hn1
  obtain ⟨K2', c2'⟩ := registerContent_of_intReg hn2
  have ha := Lib.indist_list_nth_error_Z_some hregs c2 c2'
  simp only [indist_atom, indist_value, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', Value.Vint.injEq] at ha
  have hK2 : flows K2 lab = false := by
    rcases ha with ⟨_, hh | heq⟩
    · exact hh
    · exact absurd heq hne
  have hK : (K1 != join K1 K2) = true := by
    rw [bne_iff_ne]
    intro e
    have h21 : flows K2 K1 = true := by
      have := Lib.flows_join_right K1 K2; rw [← e] at this; exact this
    rw [Lib.flows_trans h21 hK1] at hK2
    cases hK2
  have hr3 : (registerContent rs1 r3).isSome = true := he1
  simp [stepChanged, pSetOffChanges, hi, st_regs, c1, c2, hr3, hK]

end IFC.Claims.OpPSetOff_2
