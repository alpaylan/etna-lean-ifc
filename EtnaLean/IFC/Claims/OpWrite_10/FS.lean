import EtnaLean.IFC.Claims.OpWrite_10.Common
/-!
# IFC/OpWrite_10: fix soundness and its quantification

FS as stated (`member x = false → Sb x = Sf x`) is false: the tables label the stored atom
differently (bug `L`, base `lOld`) on every enabled `Write` whose overwritten atom is not labelled
`L`, whatever b says. That is the exact footprint, a pure input condition on each state
(`writeRelabels`): the instruction at the PC is `Write r1 r2`, `r1` holds a pointer `p` to an
existing slot (`writeOperands`, from `Pred.lean`), the side condition holds (`writeEnabled`), and
the old atom's label `lOld ≠ L`. There both steps succeed and store `v @ L` against `v @ lOld` at
`p`; everywhere else the steps are equal (`fstep_eq_iff`). So `Sb x = Sf x ↔ inFootprint x = false`
(`Sb_eq_Sf_iff`), with no validity hypothesis.

Factoring: `propSSNI_smart t x` reads the table only through `Sb x` / `Sf x`
(`propSSNI_smart_eq_of_Sb_eq_Sf`), so every input with `¬ P` is in the footprint
(`inFootprint_of_not_P`, given FC).

Only basic library lemmas are used (the memory lemmas of `Common.lean`); `inFootprint_of_not_P`
takes FC (`IFC.Lib.ssni_smart_correct`, in `Claims.lean`) as a hypothesis.
-/

namespace IFC.Claims.OpWrite_10
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- The footprint of the change at one state: an enabled `Write` that overwrites an atom whose
label is not `L` (the bug stores the value at `L`, the base at the old label). -/
def writeRelabels (st : SState) : Bool :=
  match writeOperands st with
  | some w => writeEnabled st w && w.oldLab != .L
  | none => false

/-- The footprint of the change at an input: either state is in it. -/
def inFootprint (x : Input) : Bool :=
  match x with
  | .Var _ st1 st2 => writeRelabels st1 || writeRelabels st2

/-! ## One state -/

theorem fstep_nonwrite (st : SState) (i : Instr) (hi : SState_instr_lookup st = some i)
    (hw : ∀ r1 r2, i ≠ Write r1 r2) :
    fstep IFC.Sb_OpWrite_10.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, ⟨s⟩, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  cases i
  all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
    Option.bind_eq_bind, Option.bind_some]
  case Write r1 r2 => exact absurd rfl (hw r1 r2)
  all_goals rfl

/-- A `Write` whose operands are missing is stuck under any table. -/
theorem fstep_write_no_operands {t : table} {im : imem} {μ : memory} {s : Stack} {r : regSet}
    {j : Int} {LPC : Label} {r1 r2 : regId} (hi : nth_error_Z im j = some (Write r1 r2))
    (hw : writeOperands (St im μ s r (PAtm j LPC)) = none) :
    fstep t (St im μ s r (PAtm j LPC)) = none := by
  cases h : fstep t (St im μ s r (PAtm j LPC)) with
  | none => rfl
  | some st' =>
    obtain ⟨p, lp, v, lv, vOld, lOld, lf, -, -, -, h1, h2, hl, hm, -⟩ := fstep_write_inv hi h
    rw [writeOperands_eq (st := St im μ s r (PAtm j LPC))
      (by simp [SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]) h1 h2 hl hm] at hw
    cases hw

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpWrite_10.rules st = fstep IFC.Sf.rules st ↔ writeRelabels st = false := by
  obtain ⟨im, μ, s, r, ⟨j, LPC⟩⟩ := st
  cases hw : writeOperands (St im μ s r (PAtm j LPC)) with
  | some w =>
    simp only [writeRelabels, hw]
    cases hen : writeEnabled (St im μ s r (PAtm j LPC)) w
    · -- the side condition fails: both steps are stuck
      obtain ⟨r1, r2, vOld, hi, h1, h2, hl, hm⟩ := writeOperands_some hw
      simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
      simp only [st_regs, st_mem] at h1 h2 hl hm
      have hc : writeCond LPC w.ptrLab w.frameLab w.valLab w.oldLab = false := hen
      rw [fstep_write_none hi h1 h2 hl hm (by rw [run_tmr_Sb_write, hc]; rfl),
        fstep_write_none hi h1 h2 hl hm (by rw [run_tmr_Sf_write, hc]; rfl)]
      simp
    · -- both steps store `w.val` at `w.ptr`, labelled `L` and `w.oldLab`
      obtain ⟨μb, hsb, hb⟩ := step_Sb hw hen
      obtain ⟨μf, hsf, hf⟩ := step_Sf hw hen
      rw [hb, hf, Bool.true_and, bne_eq_false_iff_eq]
      constructor
      · intro he
        simp only [Option.some.injEq, St.injEq, true_and, and_true] at he
        subst he
        have h := (load_store_same hsb).symm.trans (load_store_same hsf)
        simp only [Option.some.injEq, Atm.injEq, true_and] at h
        exact h.symm
      · intro he
        rw [he, hsb] at hsf
        cases hsf
        rfl
  | none =>
    simp only [writeRelabels, hw, iff_true]
    cases hi : nth_error_Z im j with
    | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
    | some i =>
      by_cases hwr : ∃ r1 r2, i = Write r1 r2
      · obtain ⟨r1, r2, rfl⟩ := hwr
        rw [fstep_write_no_operands hi hw, fstep_write_no_operands hi hw]
      · exact fstep_nonwrite _ i (by simpa [SState_instr_lookup, instr_lookup, st_imem, st_pc] using hi)
          (fun r1 r2 he => hwr ⟨r1, r2, he⟩)

/-! ## The input -/

/-- Exact footprint: S under both tables agrees exactly outside `inFootprint` (no validity
needed). -/
theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ inFootprint x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, inFootprint, Prod.mk.injEq, fstep_eq_iff, Bool.or_eq_false_iff]

/-- Factoring lemma: SSNI_smart reads the table only through S's outputs. -/
theorem propSSNI_smart_eq_of_Sb_eq_Sf {x : Input} (h : Sb x = Sf x) :
    propSSNI_smart IFC.Sb_OpWrite_10.rules x = propSSNI_smart IFC.Sf.rules x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [propSSNI_smart, h.1, h.2]

/-- Every input on which the bug violates SSNI_smart is in the footprint (given that the base
table satisfies it everywhere, FC). -/
theorem inFootprint_of_not_P (hPf : ∀ x, Pf x) {x : Input} (h : ¬ P x) : inFootprint x = true := by
  cases hg : inFootprint x
  · have he := propSSNI_smart_eq_of_Sb_eq_Sf ((Sb_eq_Sf_iff x).2 hg)
    exact absurd (show P x by unfold P; rw [he]; exact hPf x) h
  · rfl

end IFC.Claims.OpWrite_10
