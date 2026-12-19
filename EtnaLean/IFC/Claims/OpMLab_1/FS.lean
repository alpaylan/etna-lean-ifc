import EtnaLean.IFC.Claims.OpMLab_1.BS
/-!
# IFC/OpMLab_1: the footprint of the fix

The two tables' steps differ exactly on an `MLab r1 r2` that runs (`r1` holds a pointer to an
existing frame, `r2` is present) and whose pointer label is not `L`: the buggy result is labelled
`L`, the base result `K` (`fstep_eq_iff`). `mlabChanges` is that condition, a pure input
condition on the instruction at the PC, the register it reads and the frame the pointer names.
-/

namespace IFC.Claims.OpMLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- The state is at an `MLab r1 r2` that runs (`r1` holds a pointer whose frame exists, and `r2`
exists) and whose pointer label is not `L`. -/
def mlabChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.MLab r1 r2) =>
    match registerContent (st_regs st) r1 with
    | some (Atm (Vptr p) K) =>
      (mlab (st_mem st) p).isSome && (registerContent (st_regs st) r2).isSome && K != bot
    | _ => false
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `MLab` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => mlabChanges st1 || mlabChanges st2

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
    fstep IFC.Sb_OpMLab_1.rules st = fstep IFC.Sf.rules st ↔ mlabChanges st = false := by
  by_cases hb : ∃ r1 r2, SState_instr_lookup st = some (MLab r1 r2)
  · obtain ⟨r1, r2, hi⟩ := hb
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    rw [fstep_mlab_Sb hi, fstep_mlab_Sf hi]
    simp only [mlabChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem, hi,
      mlabStep, mlabRegs]
    cases registerContent r r1 with
    | none => simp
    | some a1 =>
      obtain ⟨v, K⟩ := a1
      cases v with
      | Vint _ => simp
      | Vlab _ => simp
      | Vptr p =>
        cases hm : mlab μ p with
        | none => simp [hm]
        | some C =>
          have hf : ∀ a b : Option regSet, (a.map fun r' => St im μ σ r' (PAtm (j + 1) LPC)) =
              (b.map fun r' => St im μ σ r' (PAtm (j + 1) LPC)) ↔ a = b := by
            intro a b; cases a <;> cases b <;> simp
          have hl : (Atm (Vlab C) (bugLab K C) != Atm (Vlab C) (baseLab K C)) = (K != bot) := by
            rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, Atom.Atm.injEq, bugLab,
              baseLab]
            exact ⟨fun h e => h ⟨rfl, e.symm⟩, fun h e => h e.2.symm⟩
          simp only [hm, Option.isSome_some, Bool.true_and]
          rw [hf, registerUpdate_eq_iff, hl]
  · have hb' : ∀ r1 r2, SState_instr_lookup st ≠ some (MLab r1 r2) :=
      fun r1 r2 h => hb ⟨r1, r2, h⟩
    rw [fstep_eq_of_not_mlab hb', iff_true_left rfl]
    unfold mlabChanges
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

/-- A label the observer cannot see is not `L`. -/
theorem ne_bot_of_high {K lab : Label} (h : isHigh K lab = true) : (K != bot) = true := by
  revert h; cases K <;> cases lab <;> decide

/-- b ⊆ ¬r: every member is at a changed step (in both of its states). -/
theorem member_stepChanged (x : Input) (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨_, r1, r2, hi1, _, he1, _, p1, _, K1, _, c1, k1, _, _, hd⟩ := member_spec h
  obtain ⟨C1, _, m1, _, _⟩ := frameLabelsDiffer_spec hd
  simp only [regExists] at he1
  simp [stepChanged, mlabChanges, hi1, c1, m1, he1, ne_bot_of_high k1]

end IFC.Claims.OpMLab_1
