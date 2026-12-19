import EtnaLean.IFC.Claims.OpWrite_11.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpWrite_11: bug soundness

`Valid x → member x = true → ¬ P x`. b says: st1's PC is hidden at `lab`, both states are at an
enabled `Write`, and they differ in their instruction address, registers or stack at `lab`.
Both buggy steps succeed and lower the PC label to `L`, keeping registers and stack
(`fstep_Sb_write_enabled`). So `propSSNI_smart` takes its "high to low" branch and compares the two
results with the low case of `indist` (equal PCs, indistinguishable stacks and registers), which
`hiddenPartsDiffer` makes false (`indist_lowered_false`): the answer is `some false`.

No memory reasoning is needed. Uses only `Step.lean` and the lattice (`flows_L`); no correctness
theorem of `IFC.Lib` is used.
-/

namespace IFC.Claims.OpWrite_11
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- An enabled `Write` steps under the buggy table, to PC `j + 1` at label `L`, keeping the
instruction memory, stack and registers. -/
theorem fstep_Sb_write_enabled {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} (h : writeEnabled (St im μ s r (PAtm j LPC)) = true) :
    ∃ μ', fstep IFC.Sb_OpWrite_11.rules (St im μ s r (PAtm j LPC)) =
      some (St im μ' s r (PAtm (j + 1) .L)) := by
  have hi : ∃ r1 r2, nth_error_Z im j = some (Write r1 r2) := by
    simp only [writeEnabled, SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
    split at h
    · exact ⟨_, _, ‹_›⟩
    · cases h
  obtain ⟨r1, r2, hi⟩ := hi
  obtain ⟨st', hst⟩ := fstep_Sf_write_some _ h
  obtain ⟨-, μ', rfl⟩ := fstep_Sf_write_inv hi hst
  exact ⟨μ', by rw [fstep_write_lower hi, hst]; rfl⟩

/-- Two states at observable PC label `L` whose addresses, registers or stacks differ are
distinguishable. -/
theorem indist_lowered_false {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory} {s1 s2 : Stack}
    {rs1 rs2 : regSet} {j1 j2 : Int} {pc1 pc2 : Label}
    (hd : hiddenPartsDiffer lab (St im1 μ1 s1 rs1 (PAtm j1 pc1))
      (St im2 μ2 s2 rs2 (PAtm j2 pc2)) = true) (μ1' μ2' : memory) :
    indist lab (St im1 μ1' s1 rs1 (PAtm (j1 + 1) .L)) (St im2 μ2' s2 rs2 (PAtm (j2 + 1) .L)) =
      false := by
  simp only [hiddenPartsDiffer, st_pc, st_regs, st_stack, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hd
  simp only [indist, st_pc, st_regs, st_stack, pc_lab, flows_L, Bool.true_or, ite_true,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Ptr_atom.PAtm.injEq, and_true]
  rcases hd with (hj | hr) | hs
  · exact Or.inr (Or.inl (Or.inl (fun h => hj (by omega))))
  · exact Or.inr (Or.inr hr)
  · exact Or.inr (Or.inl (Or.inr hs))

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_11.rules x = some false := by
  obtain ⟨lab, ⟨im1, m1, s1, rs1, ⟨j1, pc1⟩⟩, ⟨im2, m2, s2, rs2, ⟨j2, pc2⟩⟩⟩ := x
  have hpre := hv
  simp only [Valid, validB] at hpre
  simp only [member, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨hhid, hen1⟩, hen2⟩, hdiff⟩ := hb
  simp only [pcHidden, st_pc, pc_lab, Bool.not_eq_true'] at hhid
  obtain ⟨μ1, hs1⟩ := fstep_Sb_write_enabled hen1
  obtain ⟨μ2, hs2⟩ := fstep_Sb_write_enabled hen2
  simp only [propSSNI_smart, hpre, ite_true, hs1, hs2, is_low_SState, st_pc, pc_lab, hhid, flows_L,
    indist_lowered_false hdiff μ1 μ2, Bool.false_and]
  rfl

theorem bug_soundness_thm (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun h => h (bug_soundness_core x hv hb)

end IFC.Claims.OpWrite_11
