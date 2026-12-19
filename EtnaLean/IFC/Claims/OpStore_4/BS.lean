import EtnaLean.IFC.Claims.OpStore_4.Store
/-!
# IFC/OpStore_4: bug soundness

On a valid member, the PC is observable (`lp ⊔ pc ⊑ lf ⊑ lab`), so the second state executes the
same `Store r1 r2` through the same pointer (its label `lp` is observable) to a slot that exists
in its memory too, in a frame with the same label (`load_mlab_of_indist`). Both buggy steps
succeed and write `Atm v1 bot` and `Atm v2 bot` into that observable slot; `v1 ≠ v2`, so the two
results are distinguishable and `propSSNI_smart` answers `some false`.
-/

namespace IFC.Claims.OpStore_4
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom Stack SState Instr Variation

/-! ## Reading b -/

theorem storeRegs_some {st : SState} {r1 r2 : regId} (h : storeRegs st = some (r1, r2)) :
    SState_instr_lookup st = some (Store r1 r2) := by
  unfold storeRegs at h
  split at h
  · rename_i a b hi; cases h; exact hi
  · cases h

theorem ptrIn_some {st : SState} {r : regId} {p : Pointer} {lp : Label}
    (h : ptrIn st r = some (p, lp)) : registerContent (st_regs st) r = some (Atm (Vptr p) lp) := by
  unfold ptrIn at h
  split at h
  · rename_i p' lp' hr; cases h; exact hr
  · cases h

theorem valueIn_some {st : SState} {r : regId} {v : Value} (h : valueIn st r = some v) :
    ∃ l, registerContent (st_regs st) r = some (Atm v l) := by
  unfold valueIn at h
  split at h
  · rename_i v' l hr; cases h; exact ⟨l, hr⟩
  · cases h

theorem visibleEnabledTarget_true {lab : Label} {st : SState} {p : Pointer} {lp : Label}
    (h : visibleEnabledTarget lab st p lp = true) :
    ∃ lf old, mlab (st_mem st) p = some lf ∧ load (st_mem st) p = some old ∧
      flows (join lp (pc_lab (st_pc st))) lf = true ∧ flows lf lab = true ∧
      flows (Memory.stamp p.1) lab = true := by
  unfold visibleEnabledTarget at h
  split at h
  · rename_i lf old hl hld
    simp only [Bool.and_eq_true] at h
    exact ⟨lf, old, hl, hld, h.1.1, h.1.2, h.2⟩
  · cases h

/-! ## The argument -/

/-- The two results of the buggy steps hold `Atm v1 bot` and `Atm v2 bot` at an observable slot,
so they are distinguishable when `v1 ≠ v2`. -/
theorem indist_after_stores {obs : Label} {μ1 μ2 μ1' μ2' : memory} {fp : mframe} {addr : Int}
    {lf : Label} {v1 v2 : Value} (hs : flows fp.2 obs = true)
    (hl : mlab μ1 (Ptr fp addr) = some lf) (hlf : flows lf obs = true)
    (h1 : store μ1 (Ptr fp addr) (Atm v1 bot) = some μ1')
    (h2 : store μ2 (Ptr fp addr) (Atm v2 bot) = some μ2') (hne : v1 ≠ v2)
    {im1 im2 : imem} {σ1 σ2 : Stack} {rs1 rs2 : regSet} {pc1 pc2 : Ptr_atom} :
    indist obs (St im1 μ1' σ1 rs1 pc1) (St im2 μ2' σ2 rs2 pc2) = false := by
  cases hi : indist obs (St im1 μ1' σ1 rs1 pc1) (St im2 μ2' σ2 rs2 pc2) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨s1⟩ := σ1
    obtain ⟨s2⟩ := σ2
    obtain ⟨-, hm, -⟩ := indist_St.1 hi
    have ha := load_indist hm hs (by rw [mlab_store h1]; exact hl) hlf (load_store_same h1)
      (load_store_same h2)
    exact hne ((indist_atom_iff.1 ha).2 (flows_bot obs))

theorem bs_propSSNI {obs : Label} {st1 st2 : SState}
    (hv : validB (Var obs st1 st2) = true) (hm : member (Var obs st1 st2) = true) :
    propSSNI_smart Sb_OpStore_4.rules (Var obs st1 st2) = some false := by
  -- reading b
  cases hsr : storeRegs st1 with
  | none => simp [member, hsr] at hm
  | some rr =>
  obtain ⟨ra, rb⟩ := rr
  cases hp : ptrIn st1 ra with
  | none => simp [member, hsr, hp] at hm
  | some pl =>
  obtain ⟨p, lp⟩ := pl
  cases hv1 : valueIn st1 rb with
  | none => simp [member, hsr, hp, hv1] at hm
  | some v1 =>
  cases hv2 : valueIn st2 rb with
  | none => simp [member, hsr, hp, hv1, hv2] at hm
  | some v2 =>
  simp only [member, hsr, hp, hv1, hv2, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
  obtain ⟨hvis, hne⟩ := hm
  obtain ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩ := st2
  have hi := storeRegs_some hsr
  have hr1 := ptrIn_some hp
  obtain ⟨l1, hr2⟩ := valueIn_some hv1
  obtain ⟨l2, hr2'⟩ := valueIn_some hv2
  obtain ⟨lf, old, hl, hld, hen, hlf, hst⟩ := visibleEnabledTarget_true hvis
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem, pc_lab]
    at hi hr1 hr2 hr2' hl hld hen
  obtain ⟨fp, addr⟩ := p
  simp only [Memory.stamp] at hst
  -- the PC and the pointer are observable
  have hlp : flows lp obs = true := flows_trans (flows_of_join_left hen) hlf
  have hpc : flows LPC1 obs = true := flows_trans (flows_of_join_right hen) hlf
  have hind : indist obs (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
      (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) = true := by
    simp only [validB, Bool.and_eq_true] at hv; exact hv.1.1
  obtain ⟨rfl, hmem, hpceq, -, hregs⟩ := indist_St_low hind hpc
  cases hpceq
  -- the second state's operands
  have hr1' : registerContent rs2 ra = some (Atm (Vptr (Ptr fp addr)) lp) := by
    have h := indist_list_nth_error_Z hregs ra
    simp only [registerContent] at hr1 ⊢
    rw [hr1] at h
    cases h2 : nth_error_Z rs2 ra with
    | none => rw [h2] at h; cases h
    | some a =>
      rw [h2, indist_option_some_some] at h
      obtain ⟨v, l⟩ := a
      obtain ⟨rfl, hv⟩ := indist_atom_iff.1 h
      rw [hv hlp]
  obtain ⟨hl2, old2, hld2⟩ := load_mlab_of_indist hmem hst hl hlf hld
  -- both buggy steps succeed
  obtain ⟨μ1', hs1⟩ := store_of_load hld (Atm v1 bot)
  obtain ⟨μ2', hs2⟩ := store_of_load hld2 (Atm v2 bot)
  have hstep1 := fstep_store (σ := .ST s1) (run_tmr_Sb_store lp lf l1 LPC1) hi hr1 hr2 hl
  have hstep2 := fstep_store (σ := .ST s2) (run_tmr_Sb_store lp lf l2 LPC1) hi hr1' hr2' hl2
  simp only [hen, ite_true, hs1, Option.map_some] at hstep1
  simp only [hen, ite_true, hs2, Option.map_some] at hstep2
  have hdist := indist_after_stores (im1 := im1) (im2 := im1) (σ1 := .ST s1) (σ2 := .ST s2)
    (rs1 := rs1) (rs2 := rs2) (pc1 := PAtm (j1 + 1) LPC1) (pc2 := PAtm (j1 + 1) LPC1)
    hst hl hlf hs1 hs2 hne
  simp only [validB] at hv
  unfold propSSNI_smart
  simp only [hv, ite_true, hstep1, hstep2, is_low_SState, st_pc, pc_lab, isLow, hpc, hdist,
    Bool.false_and]

/-- **Bug soundness.** -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨obs, st1, st2⟩ hv hm hP
  exact hP (bs_propSSNI hv hm)

end IFC.Claims.OpStore_4
