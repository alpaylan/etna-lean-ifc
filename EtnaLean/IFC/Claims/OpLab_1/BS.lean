import EtnaLean.IFC.Claims.OpLab_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpLab_1: bug soundness

On a member, st1's PC is not observable and both states are at an enabled `Lab r1 r2`. The buggy
table lowers both new PCs to `L`, which every observer sees (`propSSNI_smart`'s "returns to an
observable PC" branch), so `indist` of the two results needs equal PCs, related stacks and related
registers (`Lib.indist_St_low`). Each disjunct of `hiddenDifference` breaks one of these: the PC
addresses (advanced by one), the stacks (unchanged), the registers away from `r2` (unchanged,
`regsDifferAwayFrom_set`), or the label of `r1`, which lands in `r2` as an observable value.
-/

namespace IFC.Claims.OpLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- Register lists that differ away from index `n` stay distinguishable after writing index `n`,
whatever is written. -/
theorem regsDifferAwayFrom_set {lab : Label} :
    ∀ (n : Nat) (l1 l2 : regSet) (a b : Atom), regsDifferAwayFrom lab n l1 l2 = true →
      indist_list indist_atom lab (l1.set n a) (l2.set n b) = false
  | _, [], [], _, _, h => by simp [regsDifferAwayFrom] at h
  | _, [], _ :: _, _, _, _ => by cases ‹Nat› <;> simp
  | _, _ :: _, [], _, _, _ => by cases ‹Nat› <;> simp
  | 0, _ :: t1, _ :: t2, _, _, h => by
    simp only [regsDifferAwayFrom, Bool.not_eq_true'] at h
    simp [h]
  | s + 1, _ :: t1, _ :: t2, a, b, h => by
    simp only [regsDifferAwayFrom, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · simp [h]
    · simp [regsDifferAwayFrom_set s t1 t2 a b h]

/-! ## The blind predicate, unpacked -/

theorem labEnabled_spec {st : SState} {r1 r2 : regId} (h : labEnabled st r1 r2 = true) :
    SState_instr_lookup st = some (Lab r1 r2) ∧ regInRange (st_regs st) r1 = true ∧
      regInRange (st_regs st) r2 = true := by
  simp only [labEnabled, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ r1 r2, flows (pc_lab (st_pc st1)) lab = false ∧ labEnabled st1 r1 r2 = true ∧
      labEnabled st2 r1 r2 = true ∧ hiddenDifference lab st1 st2 r1 r2 = true := by
  simp only [member] at h
  cases hi : SState_instr_lookup st1 with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases i
    case Lab r1 r2 =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hh, e1⟩, e2⟩, hd⟩ := h
      exact ⟨r1, r2, hh, e1, e2, hd⟩
    all_goals cases h

/-! ## BS -/

/-- An enabled `Lab r1 r2` under the buggy table: `r1` holds some `Atm v K`, and the step writes
`Vlab K @ L` to `r2` (a `List.set` at `r2.toNat`) and moves to `PAtm (j + 1) L`. -/
theorem fstep_Sb_of_labEnabled {im : imem} {μ : memory} {σ : Stack} {rs : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} (h : labEnabled (St im μ σ rs (PAtm j LPC)) r1 r2 = true) :
    ∃ v K, registerContent rs r1 = some (Atm v K) ∧
      fstep IFC.Sb_OpLab_1.rules (St im μ σ rs (PAtm j LPC)) =
        some (St im μ σ (rs.set r2.toNat (Atm (Vlab K) bot)) (PAtm (j + 1) bot)) := by
  obtain ⟨hi, h1, h2⟩ := labEnabled_spec h
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi h1 h2
  obtain ⟨⟨v, K⟩, hc⟩ := (regInRange_iff rs r1).1 h1
  refine ⟨v, K, hc, ?_⟩
  rw [fstep_lab_Sb hi]
  simp only [labStep, hc, registerUpdate_of_inRange _ h2, Option.map_some, bugPcLab]

/-- Two buggy `Lab r1 r2` results (both PCs `L`) are distinguishable when the inputs have a
`hiddenDifference`. -/
theorem results_not_indist {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory}
    {s1 s2 : List StackFrame} {rs1 rs2 : regSet} {j1 j2 : Int} {L1 L2 K1 K2 : Label}
    {v1 v2 : Value} {r1 r2 : regId} (hr2 : regInRange rs1 r2 = true)
    (c1 : registerContent rs1 r1 = some (Atm v1 K1)) (c2 : registerContent rs2 r1 = some (Atm v2 K2))
    (hd : hiddenDifference lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 L1))
      (St im2 μ2 (.ST s2) rs2 (PAtm j2 L2)) r1 r2 = true) :
    indist lab (St im1 μ1 (.ST s1) (rs1.set r2.toNat (Atm (Vlab K1) bot)) (PAtm (j1 + 1) bot))
      (St im2 μ2 (.ST s2) (rs2.set r2.toNat (Atm (Vlab K2) bot)) (PAtm (j2 + 1) bot)) = false := by
  cases hind : indist lab _ _
  · rfl
  obtain ⟨_, _, hpc, hstk, hregs⟩ := Lib.indist_St_low hind (Lib.flows_bot lab)
  simp only [hiddenDifference, st_pc, st_stack, st_regs, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hd
  rcases hd with ((hj | hs) | hrd) | hl
  · simp only [Ptr_atom.PAtm.injEq] at hpc; omega
  · rw [Lib.indist_stack_iff] at hs; rw [hs] at hstk; cases hstk
  · rw [regsDifferAwayFrom_set _ _ _ _ _ hrd] at hregs; cases hregs
  · simp only [regLabelsDiffer, c1, c2, Option.map_some, atom_lab, bne_iff_ne, ne_eq,
      Option.some.injEq] at hl
    obtain ⟨h0, hlt1⟩ := (regInRange_toNat rs1 r2).1 hr2
    have hlen := Lib.indist_list_length hregs
    simp only [List.length_set] at hlen
    have e1 : nth_error_Z (rs1.set r2.toNat (Atm (Vlab K1) bot)) r2 = some (Atm (Vlab K1) bot) := by
      simp only [Lib.nth_error_Z_eq, h0, ite_true, List.getElem?_set_self hlt1]
    have e2 : nth_error_Z (rs2.set r2.toNat (Atm (Vlab K2) bot)) r2 = some (Atm (Vlab K2) bot) := by
      simp only [Lib.nth_error_Z_eq, h0, ite_true, List.getElem?_set_self (hlen ▸ hlt1)]
    have := Lib.indist_list_nth_error_Z_some hregs e1 e2
    simp [indist_atom, indist_value, bot, Lib.flows_L, hl] at this

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, L1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, L2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨r1, r2, hhigh, e1, e2, hd⟩ := member_spec hm
  obtain ⟨v1, K1, c1, hs1⟩ := fstep_Sb_of_labEnabled e1
  obtain ⟨v2, K2, c2, hs2⟩ := fstep_Sb_of_labEnabled e2
  have hr2 := (labEnabled_spec e1).2.2
  simp only [st_regs] at hr2
  have hind' := results_not_indist hr2 c1 c2 hd
  apply hP
  simp only [st_pc, pc_lab] at hhigh
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, is_low_SState, st_pc, pc_lab, hhigh,
    Lib.flows_bot, hind', Bool.and_self, ite_true, Bool.false_and, Bool.false_eq_true, ite_false]

end IFC.Claims.OpLab_1
