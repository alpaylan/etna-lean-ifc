import EtnaLean.IFC.Claims.OpWrite_10.Common
/-!
# IFC/OpWrite_10: bug soundness

`Valid x → member x = true → ¬ P x`; in fact `propSSNI_smart Sb.rules x = some false`
(`bug_soundness_core`). The buggy `Write` labels the stored atom `L`, so the observer always sees
it.

- High PC (b's first disjunct): the side condition with an observable frame label forces the old
  label `lOld ≠ L` (`old_ne_L`), so the first state's step changes the label of an observable slot
  from `lOld` to `L` and is distinguishable from the first state (`not_memIndist_high`).
- Low PC (b's second disjunct): both states step (same instruction); in the slot of the observable
  target, the two results hold either two different values labelled `L` (same pointer) or `v @ L`
  against the other state's untouched old atom, labelled `lOld ≠ L` (different pointers, so the
  pointer label is high, so `lOld ≠ L` again by `old_ne_L`) (`not_memIndist_low`).

Uses only basic library lemmas: the lattice, `indist_St`, `indist_St_low`, `indist_atom_iff`,
`MemIndist.symm`, `indist_list_nth_error_Z_some`, and the memory lemmas of `Common.lean`. No
correctness theorem of `IFC.Lib` is used.
-/

namespace IFC.Claims.OpWrite_10
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- An enabled write into a frame with an observable label, with a high PC or a high pointer
label, overwrites an atom whose label is not `L`. -/
theorem old_ne_L {lab pc lp lf lv lOld : Label} (hen : writeCond pc lp lf lv lOld = true)
    (hlf : flows lf lab = true) (h : flows pc lab = false ∨ flows lp lab = false) :
    lOld ≠ .L := by
  intro e
  subst e
  obtain ⟨h1, h2⟩ := writeCond_old_L hen
  rcases h with h | h
  · rw [flows_trans h1 hlf] at h; cases h
  · rw [flows_trans h2 hlf] at h; cases h

/-! ## Memories after the buggy stores -/

/-- Relabelling an observable slot from `lOld ≠ L` to `L` is visible. -/
theorem not_memIndist_high {lab : Label} {m m' : memory} {f : mframe} {addr : Int}
    {lf lOld : Label} {vOld v : Value} (hst : flows f.2 lab = true)
    (hm : mlab m (Ptr f addr) = some lf) (hlf : flows lf lab = true)
    (hl : load m (Ptr f addr) = some (Atm vOld lOld)) (hlo : lOld ≠ .L)
    (hs : store m (Ptr f addr) (Atm v .L) = some m') : ¬ MemIndist lab m m' := by
  intro h
  obtain ⟨a2, h2, hi⟩ := memIndist_load h hst hm hlf hl
  rw [load_store_same hs] at h2
  cases h2
  exact hlo (indist_atom_iff.1 hi).1

/-- Two buggy stores, `va @ L` at the observable slot `Ptr f addr` of `ma` and `vb @ L` at `pb` of
`mb`, give distinguishable memories when the pointers agree and the values differ, or when the
pointers differ and the old atom at `Ptr f addr` is not labelled `L`. -/
theorem not_memIndist_low {lab : Label} {ma mb ma' mb' : memory} (hm : MemIndist lab ma mb)
    {f : mframe} {addr : Int} {pb : Pointer} {lf lOld : Label} {vOld va vb : Value}
    (hst : flows f.2 lab = true) (hmla : mlab ma (Ptr f addr) = some lf)
    (hlf : flows lf lab = true) (hla : load ma (Ptr f addr) = some (Atm vOld lOld))
    (hsa : store ma (Ptr f addr) (Atm va .L) = some ma') (hsb : store mb pb (Atm vb .L) = some mb')
    (hsame : pb = Ptr f addr → va ≠ vb) (hother : pb ≠ Ptr f addr → lOld ≠ .L) :
    ¬ MemIndist lab ma' mb' := by
  intro h
  have hmla' : mlab ma' (Ptr f addr) = some lf := by rw [mlab_store hsa]; exact hmla
  obtain ⟨a2, h2, hi⟩ := memIndist_load h hst hmla' hlf (load_store_same hsa)
  by_cases hp : pb = Ptr f addr
  · subst hp
    rw [load_store_same hsb] at h2
    cases h2
    exact hsame rfl ((indist_atom_iff.1 hi).2 (flows_L lab))
  · rw [load_store_other hsb (Ne.symm hp)] at h2
    obtain ⟨⟨v0, l0⟩, h0, hi0⟩ := memIndist_load hm hst hmla hlf hla
    rw [h0] at h2
    cases h2
    exact hother hp ((indist_atom_iff.1 hi0).1.trans (indist_atom_iff.1 hi).1.symm)

/-! ## Bug soundness -/

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_10.rules x = some false := by
  obtain ⟨lab, ⟨im1, m1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, m2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  have hpre := hv
  simp only [Valid, validB] at hpre
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, -⟩, -⟩ := hv
  simp only [member, Bool.or_eq_true] at hb
  cases hpc : flows pc1 lab
  · -- high PC: the first state's step relabels an observable slot
    have hh : highPcWriteToLowCell lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1)) = true := by
      rcases hb with h | h
      · exact h
      · simp [lowPcDifferingWrites, is_low_SState, st_pc, pc_lab, hpc] at h
    simp only [highPcWriteToLowCell] at hh
    split at hh
    · rename_i w hw
      simp only [Bool.and_eq_true] at hh
      obtain ⟨-, hen, hobs⟩ := hh
      obtain ⟨m1', hs, hstep⟩ := step_Sb hw hen
      obtain ⟨-, -, vOld, -, -, -, hl, hm⟩ := writeOperands_some hw
      obtain ⟨⟨f, addr⟩, lp, v, lv, lf, lOld⟩ := w
      simp only [targetObservable, Memory.stamp, Bool.and_eq_true] at hobs
      simp only [writeEnabled_eq, st_pc, pc_lab] at hen
      simp only [st_mem] at hl hm
      have hlo := old_ne_L hen hobs.2 (Or.inl hpc)
      have hnot : indist lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
          (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1)) = false := by
        cases h : indist lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
          (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
        · rfl
        · exact absurd (indist_St.1 h).2.1 (not_memIndist_high hobs.1 hm hobs.2 hl hlo hs)
      simp only [propSSNI_smart, hpre, ite_true, hstep, is_low_SState, st_pc, pc_lab, hpc, hnot,
        Bool.false_and]
      rfl
    · simp at hh
  · -- low PC: both states step, and the observable slot tells the results apart
    have hl' : lowPcDifferingWrites lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
        (St im2 m2 (.ST s2) rs2 (PAtm j2 pc2)) = true := by
      rcases hb with h | h
      · simp [highPcWriteToLowCell, is_low_SState, st_pc, pc_lab, hpc] at h
      · exact h
    obtain ⟨rfl, hm, hpceq, -, hregs⟩ := indist_St_low hind hpc
    cases hpceq
    simp only [lowPcDifferingWrites] at hl'
    split at hl'
    · rename_i w1 w2 hw1 hw2
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hl'
      obtain ⟨-, ⟨⟨hen1, hen2⟩, hobs⟩, hdiff⟩ := hl'
      obtain ⟨m1', hs1, hstep1⟩ := step_Sb hw1 hen1
      obtain ⟨m2', hs2, hstep2⟩ := step_Sb hw2 hen2
      obtain ⟨r1, r2, vOld1, hi1, h11, -, hl1, hm1⟩ := writeOperands_some hw1
      obtain ⟨r1', r2', vOld2, hi2, h21, -, hl2, hm2⟩ := writeOperands_some hw2
      simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi1 hi2
      simp only [st_regs, st_mem] at h11 h21 hl1 hl2 hm1 hm2
      rw [hi1] at hi2
      cases hi2
      obtain ⟨hlp, hpv⟩ := indist_atom_iff.1 (indist_list_nth_error_Z_some hregs h11 h21)
      obtain ⟨⟨f1, a1⟩, lp1, v1, lv1, lf1, lOld1⟩ := w1
      obtain ⟨⟨f2, a2⟩, lp2, v2, lv2, lf2, lOld2⟩ := w2
      simp only at hlp hpv hs1 hs2 hl1 hl2 hm1 hm2 hdiff
      subst hlp
      simp only [writeEnabled_eq, st_pc, pc_lab] at hen1 hen2
      simp only [targetObservable, Memory.stamp, Bool.and_eq_true] at hobs
      have hlpHigh : Ptr f1 a1 ≠ Ptr f2 a2 → flows lp1 lab = false := by
        intro hne
        cases h : flows lp1 lab
        · rfl
        · exact absurd (Vptr.inj (hpv h)) hne
      have hmem : ¬ MemIndist lab m1' m2' := by
        rcases hobs with hobs | hobs
        · refine not_memIndist_low hm hobs.1 hm1 hobs.2 hl1 hs1 hs2 ?_ ?_
          · intro he hv; simp [he, hv] at hdiff
          · exact fun hne => old_ne_L hen1 hobs.2 (Or.inr (hlpHigh (Ne.symm hne)))
        · intro h
          refine not_memIndist_low hm.symm hobs.1 hm2 hobs.2 hl2 hs2 hs1 ?_ ?_ h.symm
          · intro he hv; simp [he, hv] at hdiff
          · exact fun hne => old_ne_L hen2 hobs.2 (Or.inr (hlpHigh hne))
      have hnot : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
          (St im1 m2' (.ST s2) rs2 (PAtm (j1 + 1) pc1)) = false := by
        cases h : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
          (St im1 m2' (.ST s2) rs2 (PAtm (j1 + 1) pc1))
        · rfl
        · exact absurd (indist_St_low h hpc).2.1 hmem
      simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc,
        hstep2, hnot, Bool.false_and]
    · simp at hl'

theorem bug_soundness_thm (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun h => h (bug_soundness_core x hv hb)

end IFC.Claims.OpWrite_10
