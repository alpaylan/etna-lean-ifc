import EtnaLean.IFC.Claims.OpPGetOff_1.BS
/-!
# IFC/OpPGetOff_1: the footprint of the fix

The two tables' steps differ exactly on a `PGetOff r1 r2` that runs (`r1` holds a pointer, `r2`
exists) and whose pointer label `K` is not `L`: the buggy offset is labelled `L`, the base offset
`K` (`fstep_eq_iff`). `pGetOffChanges` is that condition, a pure input condition on the
instruction at the PC and the registers it reads.
-/

namespace IFC.Claims.OpPGetOff_1
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-- The state is at a `PGetOff r1 r2` that runs (`r1` holds a pointer and `r2` exists) and whose
pointer label is not `L`. -/
def pGetOffChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.PGetOff r1 r2) =>
    match registerContent (st_regs st) r1 with
    | some (Atm (Vptr _) K) => (registerContent (st_regs st) r2).isSome && K != bot
    | _ => false
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `PGetOff` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => pGetOffChanges st1 || pGetOffChanges st2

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
    fstep IFC.Sb_OpPGetOff_1.rules st = fstep IFC.Sf.rules st ↔ pGetOffChanges st = false := by
  by_cases hb : ∃ r1 r2, SState_instr_lookup st = some (PGetOff r1 r2)
  · obtain ⟨r1, r2, hi⟩ := hb
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    rw [fstep_pGetOff_Sb hi, fstep_pGetOff_Sf hi]
    simp only [pGetOffChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi,
      pGetOffStep, pGetOffRegs]
    cases registerContent r r1 with
    | none => simp
    | some a =>
      obtain ⟨v, K⟩ := a
      cases v with
      | Vptr p =>
        obtain ⟨fp, off⟩ := p
        have hf : ∀ a b : Option regSet, (a.map fun r' => St im μ σ r' (PAtm (j + 1) LPC)) =
            (b.map fun r' => St im μ σ r' (PAtm (j + 1) LPC)) ↔ a = b := by
          intro a b; cases a <;> cases b <;> simp
        have hl : (Atm (Vint off) (bugLab K) != Atm (Vint off) (id K)) = (K != bot) := by
          rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, Atom.Atm.injEq, bugLab, id]
          exact ⟨fun h e => h ⟨rfl, e.symm⟩, fun h e => h e.2.symm⟩
        simp only
        rw [hf, registerUpdate_eq_iff, hl]
      | _ => simp
  · have hb' : ∀ r1 r2, SState_instr_lookup st ≠ some (PGetOff r1 r2) :=
      fun r1 r2 h => hb ⟨r1, r2, h⟩
    rw [fstep_eq_of_not_pGetOff hb', iff_true_left rfl]
    unfold pGetOffChanges
    split
    · rename_i r1 r2 h; exact absurd h (hb' r1 r2)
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

/-- b ⊆ ¬r on valid inputs: on a member, `indist` at the observable PC makes the pointer labels
of `r1` equal, and the differing offsets make that label hidden, so not `L`. -/
theorem member_stepChanged (x : Input) (hv : Valid x) (h : member x = true) :
    stepChanged x = true := by
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, pc1⟩, ⟨im2, μ2, ⟨s2⟩, rs2, pc2⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨r1, r2, o1, o2, hi, hlow, h0, hlt, ho1, ho2, hne⟩ := member_spec h
  obtain ⟨_, _, _, _, hregs⟩ := Lib.indist_St_low hv.1.1 hlow
  obtain ⟨fp1, K1, c1⟩ := registerContent_of_ptrOffsetAt ho1
  obtain ⟨fp2, K2, c2⟩ := registerContent_of_ptrOffsetAt ho2
  simp only [st_regs] at c1 c2 hlt
  have ha := Lib.indist_list_nth_error_Z_some hregs c1 c2
  simp only [indist_atom, indist_value, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', Value.Vptr.injEq, Pointer.Ptr.injEq] at ha
  have hK : (K1 != bot) = true := by
    rcases ha with ⟨_, hh | heq⟩
    · rw [bne_iff_ne]; rintro rfl; simp [bot, Lib.flows_L] at hh
    · exact absurd (heq.2) hne
  have hr2 : (registerContent rs1 r2).isSome = true := by
    obtain ⟨a, ha⟩ := Lib.nth_error_Z_some_iff.2 ⟨h0, hlt⟩
    simp [registerContent, ha]
  simp [stepChanged, pGetOffChanges, hi, st_regs, c1, hr2, hK]

end IFC.Claims.OpPGetOff_1
