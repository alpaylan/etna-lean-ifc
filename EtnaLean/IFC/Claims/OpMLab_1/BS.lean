import EtnaLean.IFC.Claims.OpMLab_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpMLab_1: bug soundness

On a member, both states are at an `MLab r1 r2` (with `r2` present), and `r1` holds in each a
pointer to an existing frame, the two frames having different labels `C1 ≠ C2`. The buggy table
labels both results `L`, so register `r2` of the two results holds `Vlab C1 @ L` and
`Vlab C2 @ L`, which are distinguishable (`regs_not_indist`). The first state's PC is
observable and unchanged in label, so `propSSNI_smart` answers `some false`. Neither `indist`
of the inputs nor well-formedness is used beyond selecting the branch.
-/

namespace IFC.Claims.OpMLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-! ## Registers -/

/-- Writing an existing register succeeds. -/
theorem registerUpdate_some {r : regSet} {i : regId} (a : Atom)
    (h : (registerContent r i).isSome = true) : ∃ r', registerUpdate r i a = some r' := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h0, hlt⟩ := Lib.nth_error_Z_some_iff.1 ⟨b, hb⟩
  simp only [registerUpdate, Lib.update_list_Z_eq]
  have hc : 0 ≤ i ∧ i.toNat < r.length := ⟨h0, by omega⟩
  simp only [hc, and_self, ite_true, Option.some.injEq, exists_eq']

/-- Writing two different values, both labelled `L`, into the same register makes the register
lists distinguishable. -/
theorem regs_not_indist {lab : Label} {rs1 rs2 rs1' rs2' : regSet} {i : regId} {v v' : Value}
    (hne : v ≠ v') (h1 : registerUpdate rs1 i (Atm v bot) = some rs1')
    (h2 : registerUpdate rs2 i (Atm v' bot) = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  have e1 := Lib.nth_error_Z_update h1 i
  have e2 := Lib.nth_error_Z_update h2 i
  simp only [ite_true] at e1 e2
  have := Lib.indist_list_nth_error_Z_some hi e1 e2
  simp [indist_atom, indist_value, bot, Lib.flows_L, hne] at this

/-! ## The blind predicate, unpacked -/

theorem highPointerIn_spec {obs : Label} {st : SState} {r : regId} {p : Pointer}
    (h : highPointerIn obs st r = some p) :
    ∃ K, registerContent (st_regs st) r = some (Atm (Vptr p) K) ∧ isHigh K obs = true := by
  unfold highPointerIn at h
  split at h
  · rename_i p' K hc
    split at h
    · rename_i hK
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨K, hc, hK⟩
    · cases h
  · cases h

theorem frameLabelsDiffer_spec {st1 st2 : SState} {p1 p2 : Pointer}
    (h : frameLabelsDiffer st1 st2 p1 p2 = true) :
    ∃ C1 C2, mlab (st_mem st1) p1 = some C1 ∧ mlab (st_mem st2) p2 = some C2 ∧ C1 ≠ C2 := by
  unfold frameLabelsDiffer at h
  split at h
  · rename_i C1 C2 h1 h2
    exact ⟨C1, C2, h1, h2, bne_iff_ne.1 h⟩
  · cases h

theorem mlabOperands_spec {st : SState} {r1 r2 : regId}
    (h : mlabOperands st = some (r1, r2)) : SState_instr_lookup st = some (MLab r1 r2) := by
  unfold mlabOperands at h
  split at h
  · rename_i r1' r2' hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hi
  · cases h

theorem member_spec {obs : Label} {st1 st2 : SState} (h : member (.Var obs st1 st2) = true) :
    is_low_SState st1 obs = true ∧ ∃ r1 r2,
      SState_instr_lookup st1 = some (MLab r1 r2) ∧ SState_instr_lookup st2 = some (MLab r1 r2) ∧
      regExists st1 r2 = true ∧ regExists st2 r2 = true ∧ ∃ p1 p2 K1 K2,
      registerContent (st_regs st1) r1 = some (Atm (Vptr p1) K1) ∧ isHigh K1 obs = true ∧
      registerContent (st_regs st2) r1 = some (Atm (Vptr p2) K2) ∧ isHigh K2 obs = true ∧
      frameLabelsDiffer st1 st2 p1 p2 = true := by
  simp only [member, Bool.and_eq_true] at h
  obtain ⟨hlow, h⟩ := h
  refine ⟨hlow, ?_⟩
  split at h
  · rename_i r1 r2 r1' r2' ho1 ho2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, he1⟩, he2⟩, h⟩ := h
    split at h
    · rename_i p1 p2 hp1 hp2
      obtain ⟨K1, c1, k1⟩ := highPointerIn_spec hp1
      obtain ⟨K2, c2, k2⟩ := highPointerIn_spec hp2
      exact ⟨r1, r2, mlabOperands_spec ho1, mlabOperands_spec ho2, he1, he2, p1, p2, K1, K2,
        c1, k1, c2, k2, h⟩
    · cases h
  · cases h

/-! ## BS -/

/-- One buggy `MLab` step on a pointer to a frame labelled `C`: the result holds `Vlab C @ L`. -/
theorem mlab_step_Sb {im : imem} {μ : memory} {σ : Stack} {rs : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} {p : Pointer} {K C : Label}
    (hi : SState_instr_lookup (St im μ σ rs (PAtm j LPC)) = some (MLab r1 r2))
    (hc : registerContent rs r1 = some (Atm (Vptr p) K)) (hm : mlab μ p = some C)
    (hex : (registerContent rs r2).isSome = true) :
    ∃ rs', registerUpdate rs r2 (Atm (Vlab C) bot) = some rs' ∧
      fstep IFC.Sb_OpMLab_1.rules (St im μ σ rs (PAtm j LPC)) =
        some (St im μ σ rs' (PAtm (j + 1) LPC)) := by
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  obtain ⟨rs', u⟩ := registerUpdate_some (Atm (Vlab C) bot) hex
  refine ⟨rs', u, ?_⟩
  simp only [fstep_mlab_Sb hi, mlabStep, mlabRegs, hc, hm, bugLab, u, Option.map_some]

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨hlow, r1, r2, hi1, hi2, he1, he2, p1, p2, K1, K2, c1, _, c2, _, hd⟩ := member_spec hm
  obtain ⟨C1, C2, m1, m2, hne⟩ := frameLabelsDiffer_spec hd
  simp only [st_regs, st_mem, regExists] at c1 c2 m1 m2 he1 he2
  obtain ⟨rs1', u1, hs1⟩ := mlab_step_Sb hi1 c1 m1 he1
  obtain ⟨rs2', u2, hs2⟩ := mlab_step_Sb hi2 c2 m2 he2
  have hregs := regs_not_indist (lab := lab) (fun h => hne (Value.Vlab.inj h)) u1 u2
  have hind' : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1))
      (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) LPC2)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨_, _, _, _, hr⟩ := Lib.indist_St_low h hlow
    rw [hregs] at hr; cases hr
  apply hP
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, hlow, hind', Bool.and_self, ite_true,
    Bool.false_and]

end IFC.Claims.OpMLab_1
