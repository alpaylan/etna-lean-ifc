import EtnaLean.IFC.Claims.OpPSetOff_4.BS
/-!
# IFC/OpPSetOff_4: the footprint of the fix

The two tables' steps differ exactly on a `PSetOff r1 r2 r3` that runs (r1 holds a pointer, r2
an integer, r3 exists) from a PC whose label is not `L`: the buggy new PC is labelled `L`, the
base one keeps the PC label (`fstep_eq_iff`). Everything else in the result (memory, stack, the
write `Vptr (Ptr fp n) @ K1 ⊔ K2` to r3, the PC index) is the same. `pSetOffChanges` is that
condition, a pure input condition on the instruction at the PC, the shapes of its operand
registers (b's own `psetoffOperandsOk`) and the PC label.
-/

namespace IFC.Claims.OpPSetOff_4
open IFC Etna Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- The state is at a `PSetOff r1 r2 r3` with well-shaped operands, and its PC label is not `L`. -/
def pSetOffChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.PSetOff r1 r2 r3) => psetoffOperandsOk (st_regs st) r1 r2 r3 && pc_lab (st_pc st) != bot
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `PSetOff` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => pSetOffChanges st1 || pSetOffChanges st2

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpPSetOff_4.rules st = fstep IFC.Sf.rules st ↔ pSetOffChanges st = false := by
  by_cases hb : ∃ r1 r2 r3, SState_instr_lookup st = some (PSetOff r1 r2 r3) ∧
      psetoffOperandsOk (st_regs st) r1 r2 r3 = true
  · obtain ⟨r1, r2, r3, hi, hok⟩ := hb
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi hok
    obtain ⟨⟨⟨fp, o⟩, K1, h1⟩, ⟨n, K2, h2⟩, h3⟩ := psetoffOperandsOk_iff.1 hok
    obtain ⟨r', u⟩ := registerUpdate_some (Atm (Vptr (Ptr fp n)) (join K1 K2)) h3
    rw [fstep_pSetOff_Sb hi h1 h2, fstep_pSetOff_Sf hi h1 h2]
    simp only [pSetOffChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi,
      hok, pc_lab, pSetOffStep, u, Option.map_some, Option.some.injEq, SState.St.injEq,
      PAtm.injEq, true_and, Bool.true_and, bne_eq_false_iff_eq]
    exact eq_comm
  · have hb' : ∀ r1 r2 r3, SState_instr_lookup st = some (PSetOff r1 r2 r3) →
        psetoffOperandsOk (st_regs st) r1 r2 r3 = false := by
      intro r1 r2 r3 hi
      cases h : psetoffOperandsOk (st_regs st) r1 r2 r3
      · rfl
      · exact absurd ⟨r1, r2, r3, hi, h⟩ hb
    rw [fstep_eq_of_not_pSetOff hb', iff_true_left rfl]
    unfold pSetOffChanges
    split
    · rename_i r1 r2 r3 h; rw [hb' r1 r2 r3 h, Bool.false_and]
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

/-- b ⊆ ¬r: every member is at a changed step (already in its first state: a PC label that does
not flow to `lab` is not `L`). -/
theorem member_stepChanged (x : Input) (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨r1, r2, r3, hi, _, hhigh, ok1, _, _⟩ := member_spec h
  have hne : (pc_lab (st_pc st1) != bot) = true := by
    rw [bne_iff_ne]; intro he; rw [he, Lib.flows_bot] at hhigh; cases hhigh
  simp [stepChanged, pSetOffChanges, hi, ok1, hne]

end IFC.Claims.OpPSetOff_4
