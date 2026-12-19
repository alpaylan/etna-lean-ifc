import EtnaLean.IFC.Claims.OpWrite_11.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpWrite_11: fix soundness and its quantification

FS as stated (`member x = false → Sb x = Sf x`) is false: the tables differ on every enabled
`Write` at a PC label other than `L`, whatever b says. That is the exact footprint, a pure input
condition on each state (`lowersPc`): `writeEnabled` (the instruction at the PC is `Write`, its
operands and slot exist, and the shared side condition holds) and the PC label is not `L`. There
the buggy step lowers the PC label and the base one keeps it; everywhere else the steps are equal
(`fstep_eq_iff`). So `Sb x = Sf x ↔ inFootprint x = false` (`Sb_eq_Sf_iff`), with no validity
hypothesis.

b is inside the footprint directly (`member_inFootprint`): st1's PC is hidden, so not `L`.
Factoring: `propSSNI_smart t x` reads the table only through `Sb x` / `Sf x`
(`propSSNI_smart_eq_of_Sb_eq_Sf`), so every input with `¬ P` is in the footprint
(`inFootprint_of_not_P`, which takes FC as a hypothesis).

Only `Step.lean` and the lattice are used.
-/

namespace IFC.Claims.OpWrite_11
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- The footprint of the change at one state: an enabled `Write` at a PC label other than `L`. -/
def lowersPc (st : SState) : Bool :=
  writeEnabled st && pc_lab (st_pc st) != .L

/-- The footprint of the change at an input: either state is in it. -/
def inFootprint (x : Input) : Bool :=
  match x with
  | .Var _ st1 st2 => lowersPc st1 || lowersPc st2

/-! ## One state -/

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpWrite_11.rules st = fstep IFC.Sf.rules st ↔ lowersPc st = false := by
  obtain ⟨im, μ, s, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp [fstep, lowersPc, writeEnabled, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
  by_cases hw : ∃ r1 r2, i = Write r1 r2
  · obtain ⟨r1, r2, rfl⟩ := hw
    rw [fstep_write_lower hi]
    cases hsf : fstep IFC.Sf.rules (St im μ s r (PAtm j LPC)) with
    | none =>
      cases hen : writeEnabled (St im μ s r (PAtm j LPC))
      · simp [lowersPc, hen]
      · obtain ⟨st', h⟩ := fstep_Sf_write_some _ hen
        rw [hsf] at h; cases h
    | some st' =>
      obtain ⟨hen, μ', rfl⟩ := fstep_Sf_write_inv hi hsf
      simp only [Option.map_some, lowerPc, lowersPc, hen, st_pc, pc_lab, Option.some.injEq,
        SState.St.injEq, Ptr_atom.PAtm.injEq, true_and, Bool.true_and]
      cases LPC <;> decide
  · rw [fstep_nonwrite _ i (by simpa [SState_instr_lookup, instr_lookup, st_imem, st_pc] using hi)
      (fun r1 r2 he => hw ⟨r1, r2, he⟩)]
    simp only [lowersPc, writeEnabled, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      true_iff]
    cases i <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hw

/-! ## The input -/

/-- Exact footprint: S under both tables agrees exactly outside `inFootprint` (no validity
needed). -/
theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ inFootprint x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, inFootprint, Prod.mk.injEq, fstep_eq_iff, Bool.or_eq_false_iff]

/-- b is inside the footprint: st1 is at an enabled `Write` with a hidden, hence non-`L`, PC. -/
theorem member_inFootprint_thm (x : Input) (hb : member x = true) : inFootprint x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, pcHidden, Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨hhid, hen1⟩, -⟩, -⟩ := hb
  have hne : pc_lab (st_pc st1) ≠ .L := fun h => by simp [h, flows_L] at hhid
  simp [inFootprint, lowersPc, hen1, hne]

/-- Factoring lemma: SSNI_smart reads the table only through S's outputs. -/
theorem propSSNI_smart_eq_of_Sb_eq_Sf {x : Input} (h : Sb x = Sf x) :
    propSSNI_smart IFC.Sb_OpWrite_11.rules x = propSSNI_smart IFC.Sf.rules x := by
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

end IFC.Claims.OpWrite_11
