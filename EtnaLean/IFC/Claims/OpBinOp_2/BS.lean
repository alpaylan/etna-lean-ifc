import EtnaLean.IFC.Claims.OpBinOp_2.Member
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBinOp_2: bug soundness

On a member, st1's PC is observable, so `indist` makes st2 run the same `BinOp` with the same
first operand (observable, hence equal) and a second operand of the same label. Both buggy
steps run and write `o v1 a` and `o v1 b` into `r3` with r1's observable label `l1`; the results
are distinguishable at `r3`, so `propSSNI_smart` returns `some false`.
-/

namespace IFC.Claims.OpBinOp_2
open IFC Instr Value Atom Ptr_atom SState Stack

section Registers
variable {lab : Label} {rs1 rs2 : regSet}

/-- An observable register holds the same atom in indistinguishable register sets. -/
theorem registerContent_low (h : indist_list indist_atom lab rs1 rs2 = true) {r : regId}
    {v : Value} {l : Label} (h1 : registerContent rs1 r = some (Atm v l))
    (hl : flows l lab = true) : registerContent rs2 r = some (Atm v l) := by
  have hi := IFC.Lib.indist_list_nth_error_Z h r
  unfold registerContent at h1 ⊢
  rw [h1] at hi
  cases e : nth_error_Z rs2 r with
  | none => rw [e] at hi; cases hi
  | some a2 =>
    obtain ⟨v2, l2⟩ := a2
    rw [e, Lib.indist_option_some_some, Lib.indist_atom_iff] at hi
    obtain ⟨rfl, hv⟩ := hi
    rw [hv hl]

/-- A register that exists in one of two indistinguishable register sets exists in the other. -/
theorem registerContent_exists (h : indist_list indist_atom lab rs1 rs2 = true) {r : regId}
    {a : Atom} (h1 : registerContent rs1 r = some a) : ∃ b, registerContent rs2 r = some b := by
  obtain ⟨h0, hlt⟩ := IFC.Lib.nth_error_Z_some_iff.1 ⟨a, h1⟩
  exact IFC.Lib.nth_error_Z_some_iff.2 ⟨h0, by rw [← IFC.Lib.indist_list_length h]; exact hlt⟩

end Registers

/-- A `BinOp` whose operator is defined on its operands and whose destination exists runs under
the buggy table and writes the result with the first operand's label `L1`. -/
theorem fstep_Sb_binOp {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {o : BinOpT} {r1 r2 r3 : regId} {v1 v2 c : Value} {L1 L2 : Label} {b : Atom}
    (hi : nth_error_Z im j = some (BinOp o r1 r2 r3))
    (h1 : registerContent r r1 = some (Atm v1 L1)) (h2 : registerContent r r2 = some (Atm v2 L2))
    (hc : eval_binop o v1 v2 = some c) (h3 : registerContent r r3 = some b) :
    ∃ r', registerUpdate r r3 (Atm c L1) = some r' ∧
      fstep IFC.Sb_OpBinOp_2.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) LPC)) := by
  obtain ⟨r', hu⟩ := registerUpdate_some (Atm c L1) h3
  refine ⟨r', hu, ?_⟩
  rw [fstep_binOp (run_tmr_binOp_Sb · · LPC) hi]
  simp only [binOpRegs, h1, h2, hc, buggyLabel, hu, Option.map_some]

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ := x
  obtain ⟨hpc, o, r1, r2, r3, v1, l1, a, l2, b, l2', hi, h3, hr1, hr2, hr2', hl1, _, hod⟩ :=
    member_spec hm
  simp only [pc_lab, instr_lookup] at hpc hi
  have hv' := hv
  simp only [Valid, validB, Bool.and_eq_true] at hv'
  obtain ⟨⟨hind, _⟩, _⟩ := hv'
  obtain ⟨rfl, _, hpceq, _, hregs⟩ := Lib.indist_St_low hind hpc
  cases hpceq
  -- st2 runs the same `BinOp` on the same first operand
  have hr1' := registerContent_low hregs hr1 hl1
  obtain ⟨b3, h3⟩ := Option.isSome_iff_exists.1 h3
  obtain ⟨b3', h3'⟩ := registerContent_exists hregs h3
  obtain ⟨c, d, hc, hd, hne⟩ := eval_binop_differ hod
  obtain ⟨rs1', hu1, hs1⟩ := fstep_Sb_binOp (μ := μ1) (σ := .ST s1) (LPC := LPC1) hi hr1 hr2 hc h3
  obtain ⟨rs2', hu2, hs2⟩ := fstep_Sb_binOp (μ := μ2) (σ := .ST s2) (LPC := LPC1) hi hr1' hr2' hd h3'
  -- the results are distinguishable at `r3`: `c @ l1` against `d @ l1`, with `l1` observable
  have hind' : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1))
      (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) LPC1)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨_, _, _, _, hr⟩ := Lib.indist_St_low h hpc
    have ha := Lib.indist_list_nth_error_Z_some hr (registerContent_update hu1)
      (registerContent_update hu2)
    exact absurd ((Lib.indist_atom_iff.1 ha).2 hl1) hne
  have hlow : is_low_SState (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) lab = true := hpc
  intro hP
  apply hP
  simp only [Valid, validB] at hv
  simp only [propSSNI_smart, hv, hs1, hs2, hlow, hind', ite_true, Bool.false_and]

end IFC.Claims.OpBinOp_2
