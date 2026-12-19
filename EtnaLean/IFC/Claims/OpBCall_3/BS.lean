import EtnaLean.IFC.Claims.OpBCall_3.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBCall_3: bug soundness

`Valid x → member x = true → ¬ P x`. A member's first state has an observable PC `j @ LPC`, so by
`indist` the second state has the same instruction memory and PC, and is at the same
`BCall r1 r2 r3`. b's register shapes make both calls step. Under the buggy table each pushes
`SF (PAtm (j + 1) LPC) regs r3 B`, `B` the label value of `r2`. That frame's return address is
observable (`LPC ⊑ lab`), so `indist` of the results compares the two pushed frames, on either
branch of `indist` (if a new PC is observable the stacks are compared directly; if neither is,
`cropTop` keeps the observable top frame), and the result labels `B1 ≠ B2` make it false.
-/

namespace IFC.Claims.OpBCall_3
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

theorem regIsInt_some {st : SState} {r : regId} (h : regIsInt st r = true) :
    ∃ addr Ll, registerContent (st_regs st) r = some (Atm (Vint addr) Ll) := by
  unfold regIsInt at h
  split at h
  · exact ⟨_, _, ‹_›⟩
  · cases h

theorem labValuesDiffer_some {st1 st2 : SState} {r : regId} (h : labValuesDiffer st1 st2 r = true) :
    ∃ B1 K1 B2 K2, registerContent (st_regs st1) r = some (Atm (Vlab B1) K1) ∧
      registerContent (st_regs st2) r = some (Atm (Vlab B2) K2) ∧ B1 ≠ B2 := by
  unfold labValuesDiffer regLabValue at h
  rcases h1 : registerContent (st_regs st1) r with _ | ⟨_ | _ | B1, K1⟩ <;>
    rcases h2 : registerContent (st_regs st2) r with _ | ⟨_ | _ | B2, K2⟩ <;>
    simp only [h1, h2, bne_iff_ne, ne_eq, reduceCtorEq] at h
  exact ⟨B1, K1, B2, K2, rfl, rfl, h⟩

/-- Two states whose top stack frames return to the same observable address and differ in their
result labels are distinguishable, whatever their PCs. -/
theorem indist_pushed_false {lab LPC B1 B2 : Label} {k : Int} {im1 im2 : imem} {μ1 μ2 : memory}
    {s1 s2 : List StackFrame} {rs1 rs2 regs1 regs2 : regSet} {x1 x2 : regId} {pc1 pc2 : Ptr_atom}
    (hl : flows LPC lab = true) (hB : B1 ≠ B2) :
    indist lab (St im1 μ1 (.ST (SF (PAtm k LPC) rs1 x1 B1 :: s1)) regs1 pc1)
      (St im2 μ2 (.ST (SF (PAtm k LPC) rs2 x2 B2 :: s2)) regs2 pc2) = false := by
  have hf : indist_stackFrame lab (SF (PAtm k LPC) rs1 x1 B1) (SF (PAtm k LPC) rs2 x2 B2) = false := by
    cases h : indist_stackFrame lab (SF (PAtm k LPC) rs1 x1 B1) (SF (PAtm k LPC) rs2 x2 B2)
    · rfl
    · exact absurd (indist_stackFrame_iff.1 h (Or.inl hl)).2.2.2 hB
  cases h : indist lab (St im1 μ1 (.ST (SF (PAtm k LPC) rs1 x1 B1 :: s1)) regs1 pc1)
      (St im2 μ2 (.ST (SF (PAtm k LPC) rs2 x2 B2 :: s2)) regs2 pc2)
  · rfl
  · obtain ⟨-, -, h⟩ := indist_St.1 h
    split at h
    · simp [hf] at h
    · rw [cropTop_cons, cropTop_cons] at h
      simp [sfLow, hl, hf] at h

/-- **BS, PROVED.** -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, regs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, regs2, ⟨j2, LPC2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨hlow, hm⟩ := hm
  have hl : flows LPC1 lab = true := by simpa [is_low_SState, st_pc, pc_lab] using hlow
  obtain ⟨rfl, -, hpc, -, -⟩ := indist_St_low hind hl
  cases hpc
  split at hm
  · rename_i r1 r2 r3 hi
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨hint1, hint2⟩, hdiff⟩ := hm
    obtain ⟨a1, Ll1, hr1⟩ := regIsInt_some hint1
    obtain ⟨a2, Ll2, hq1⟩ := regIsInt_some hint2
    obtain ⟨B1, K1, B2, K2, hr2, hq2, hB⟩ := labValuesDiffer_some hdiff
    simp only [st_regs] at hr1 hq1 hr2 hq2
    simp only [P, Etna.Holds, propSSNI_smart, hind, hwf1, hwf2, Bool.and_self, ite_true,
      fstep_Sb_BCall hi hr1 hr2, fstep_Sb_BCall hi hq1 hq2, hlow, bcallState, unStack,
      indist_pushed_false hl hB, Bool.false_and]
    simp
  · cases hm

end IFC.Claims.OpBCall_3
