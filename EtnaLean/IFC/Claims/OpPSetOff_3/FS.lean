import EtnaLean.IFC.Claims.OpPSetOff_3.BS
/-!
# IFC/OpPSetOff_3: the footprint of the fix

The two tables' steps differ exactly on a `PSetOff r1 r2 r3` that runs (`r1` holds a pointer
labelled `K1`, `r2` an integer labelled `K2`, `r3` exists) with `K1 ⋢ K2`: the buggy pointer is
labelled `K2`, the base pointer `join K1 K2`, and these are equal iff `K1 ⊑ K2`
(`fstep_eq_iff`). `pSetOffChanges` is that condition, a pure input condition on the instruction
at the PC and the registers it reads.
-/

namespace IFC.Claims.OpPSetOff_3
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-- The state is at a `PSetOff r1 r2 r3` that runs (a pointer labelled `K1` in `r1`, an integer
labelled `K2` in `r2`, an existing `r3`) and whose pointer label does not flow to the offset's. -/
def pSetOffChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.PSetOff r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vptr _) K1), some (Atm (Vint _) K2) =>
      (registerContent (st_regs st) r3).isSome && !flows K1 K2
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

/-- The buggy and the base pointer differ iff `K1 ⋢ K2`. -/
theorem resLab_bne (v : Value) (K1 K2 : Label) :
    (Atm v (bugLab K1 K2) != Atm v (baseLab K1 K2)) = !flows K1 K2 := by
  cases K1 <;> cases K2 <;> simp [bugLab, baseLab, join, flows]

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpPSetOff_3.rules st = fstep IFC.Sf.rules st ↔ pSetOffChanges st = false := by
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
    | some a =>
      obtain ⟨v, K1⟩ := a
      cases v with
      | Vptr p =>
        obtain ⟨fp, off⟩ := p
        cases registerContent r r2 with
        | none => simp
        | some b =>
          obtain ⟨w, K2⟩ := b
          cases w with
          | Vint n =>
            simp only
            rw [registerUpdate_eq_iff, resLab_bne]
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

theorem changes_of_operands {st : SState} {fp : mframe} {k1 k2 : Label}
    (h : psetoffOperands st = some (fp, k1, k2)) (hk : flows k1 k2 = false) :
    pSetOffChanges st = true := by
  obtain ⟨r1, r2, r3, off, n, a, hi, h1, h2, h3⟩ := psetoffOperands_some h
  simp [pSetOffChanges, hi, h1, h2, h3, hk]

/-- Case (b) of b on a well-formed state: if `K1 ⊑ K2`, the pointer in `r1` would already be an
`l`-root of the state, whose stamp `l` does not see. -/
theorem not_flows_of_hidden {st : SState} {fp : mframe} {k1 k2 : Label}
    (hwf : well_formed st = true) (h : psetoffOperands st = some (fp, k1, k2))
    (hh : stampHiddenFromOffsetLevel (pc_lab (st_pc st)) fp k2 = true) : flows k1 k2 = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  obtain ⟨r1, _, _, off, _, _, _, h1, _, _⟩ := psetoffOperands_some h
  obtain ⟨l, hpl, hkl, hsl⟩ := stampHidden_spec hh
  cases hk : flows k1 k2
  · rfl
  · have := not_wf_of_reg (im := im) (μ := μ) (σ := σ) (j := j) h1 hpl
      (Lib.flows_trans hk hkl) hsl
    simp only [st_regs, st_pc, pc_lab] at this
    rw [hwf] at this; cases this

/-- b ⊆ ¬r on valid inputs. -/
theorem member_stepChanged (x : Input) (hv : Valid x) (hm : member x = true) :
    stepChanged x = true := by
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  simp only [stepChanged, Bool.or_eq_true]
  cases ho1 : psetoffOperands (St im1 μ1 (.ST s1) rs1 (PAtm j1 pc1)) with
  | none => simp [member, ho1] at hm
  | some o1 =>
  obtain ⟨fp1, k1, k2⟩ := o1
  cases hlow : flows pc1 lab
  · have hh : stampHiddenFromOffsetLevel pc1 fp1 k2 = true := by
      cases ho2 : psetoffOperands (St im2 μ2 (.ST s2) rs2 (PAtm j2 pc2)) <;>
        simpa [member, ho1, ho2, hlow, st_pc, pc_lab] using hm
    exact Or.inl (changes_of_operands ho1 (not_flows_of_hidden hwf1 ho1 hh))
  · obtain ⟨rfl, _, hpc, _, hregs⟩ := Lib.indist_St_low hind hlow
    cases hpc
    cases ho2 : psetoffOperands (St im1 μ2 (.ST s2) rs2 (PAtm j1 pc1)) with
    | none => simp [member, ho1, ho2, hlow, st_pc, pc_lab] at hm
    | some o2 =>
    obtain ⟨fp2, k1', k2'⟩ := o2
    have hm' : (secretFrameLowOffset lab fp1 fp2 k2 || stampHiddenFromOffsetLevel pc1 fp1 k2 ||
        stampHiddenFromOffsetLevel pc1 fp2 k2') = true := by
      simpa [member, ho1, ho2, hlow, st_pc, pc_lab] using hm
    rcases Bool.or_eq_true _ _ ▸ hm' with hm' | hh2
    · rcases Bool.or_eq_true _ _ ▸ hm' with hsec | hh1
      · -- (a): the frames differ, so `K1 ⋢ lab` by `indist`, while `K2 ⊑ lab`.
        simp only [secretFrameLowOffset, Bool.and_eq_true, bne_iff_ne, ne_eq] at hsec
        obtain ⟨hne, hk2⟩ := hsec
        obtain ⟨r1, _, _, _, _, _, hi1, c1, _, _⟩ := psetoffOperands_some ho1
        obtain ⟨r1', _, _, _, _, _, hi2, c2, _, _⟩ := psetoffOperands_some ho2
        simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi1 hi2 c1 c2
        rw [hi1, Option.some.injEq, PSetOff.injEq] at hi2
        obtain ⟨rfl, -, -⟩ := hi2
        obtain ⟨rfl, hv⟩ := Lib.indist_atom_iff.1 (Lib.indist_list_nth_error_Z_some hregs c1 c2)
        have hk1 : flows k1 lab = false := by
          cases h : flows k1 lab
          · rfl
          · have := hv h
            simp only [Value.Vptr.injEq, Pointer.Ptr.injEq] at this
            exact absurd this.1 hne
        have hk : flows k1 k2 = false := by
          cases h : flows k1 k2
          · rfl
          · rw [Lib.flows_trans h hk2] at hk1; cases hk1
        exact Or.inl (changes_of_operands ho1 hk)
      · exact Or.inl (changes_of_operands ho1 (not_flows_of_hidden hwf1 ho1 hh1))
    · exact Or.inr (changes_of_operands ho2 (not_flows_of_hidden hwf2 ho2 hh2))

end IFC.Claims.OpPSetOff_3
