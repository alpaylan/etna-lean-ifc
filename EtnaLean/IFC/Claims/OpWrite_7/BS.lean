import EtnaLean.IFC.Claims.OpWrite_7.Common
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpWrite_7: bug soundness

`Valid x → member x → ¬ P x`. b says that st1 is at an enabled buggy `Write` (`lv ⊑ lf ⊔ lOld`)
and either
- (a) st1's PC is not observable and the target cell is observable (stamp, frame label, old label)
  and gets a new value: the buggy step keeps the PC label, so SSNI_smart compares st1 with its
  successor, whose memory differs at that observable cell (`cell_differs`); or
- (b) st1's PC is observable, st2 is at an enabled buggy `Write` too, the two pointers differ, and
  one of the two target cells is observable and gets a new value: that state's successor holds
  the new value there, the other state's successor still holds the old one
  (`other_write_distinguishes`).
In both cases SSNI_smart answers `some false`.

Uses only basic library lemmas: `indist_St`, `indist_St_low`, `indist_atom_iff`, `MemIndist`
(`Lib/Indist.lean`), the memory lemmas of `Common.lean`. No correctness theorem of `IFC.Lib`.
-/

namespace IFC.Claims.OpWrite_7
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Unpacking b -/

theorem writeSite_some {im : imem} {m : memory} {s : Stack} {r : regSet} {j : Int} {pc : Label}
    {w : WriteSite} (h : writeSite (St im m s r (PAtm j pc)) = some w) :
    ∃ r1 r2 f addr lp v lv vOld lOld lf,
      w = ⟨Ptr f addr, lp, Atm v lv, Atm vOld lOld, lf⟩ ∧ nth_error_Z im j = some (Write r1 r2) ∧
      registerContent r r1 = some (Atm (Vptr (Ptr f addr)) lp) ∧
      registerContent r r2 = some (Atm v lv) ∧
      load m (Ptr f addr) = some (Atm vOld lOld) ∧ mlab m (Ptr f addr) = some lf := by
  simp only [writeSite, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem] at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p lp a h1 h2
      split at h
      · rename_i old lf hl hm
        cases h
        obtain ⟨f, addr⟩ := p
        obtain ⟨v, lv⟩ := a
        obtain ⟨vOld, lOld⟩ := old
        exact ⟨r1, r2, f, addr, lp, v, lv, vOld, lOld, lf, rfl, hi, h1, h2, hl, hm⟩
      · cases h
    · cases h
  · cases h

theorem writeEnabled_eq (p : Pointer) (lp lv lOld lf : Label) (v vOld : Value) :
    writeEnabled ⟨p, lp, Atm v lv, Atm vOld lOld, lf⟩ = flows lv (join lf lOld) := rfl

theorem targets_iff (lab : Label) (f : mframe) (addr : Int) (lp lv lOld lf : Label)
    (v vOld : Value) :
    targetsObservableCellWithNewValue lab ⟨Ptr f addr, lp, Atm v lv, Atm vOld lOld, lf⟩ = true ↔
      flows f.2 lab = true ∧ flows lf lab = true ∧ flows lOld lab = true ∧ v ≠ vOld := by
  simp only [targetsObservableCellWithNewValue, Memory.stamp, ptrBlock, atom_lab, atomValue,
    Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]

/-! ## The buggy `Write` step -/

theorem fstep_Sb_write {im : imem} {m : memory} {s : Stack} {r : regSet} {j : Int} {pc : Label}
    {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load m p = some (Atm vOld lOld)) (hm : mlab m p = some lf)
    (he : flows lv (join lf lOld) = true) :
    ∃ m', store m p (Atm v lOld) = some m' ∧
      fstep IFC.Sb_OpWrite_7.rules (St im m s r (PAtm j pc)) =
        some (St im m' s r (PAtm (j + 1) pc)) := by
  obtain ⟨m', hs⟩ := store_of_load hl (Atm v lOld)
  exact ⟨m', hs, fstep_write hi h1 h2 hl hm (by rw [run_tmr_Sb_write, ite_eq_left he]) hs⟩

/-! ## Distinguishing memories at one observable cell -/

/-- Indistinguishable memories cannot hold different values at a cell with observable stamp,
frame label and atom label. -/
theorem cell_differs {lab : Label} {mA mB : memory} (hm : MemIndist lab mA mB) {f : mframe}
    {addr : Int} {lf l lB : Label} {vA vB : Value} (hst : flows f.2 lab = true)
    (hmlab : mlab mA (Ptr f addr) = some lf) (hlf : flows lf lab = true)
    (hl : flows l lab = true) (hA : load mA (Ptr f addr) = some (Atm vA l))
    (hB : load mB (Ptr f addr) = some (Atm vB lB)) (hv : vA ≠ vB) : False := by
  obtain ⟨a2, h2, hia⟩ := memIndist_load hm hst hmlab hlf hA
  rw [hB] at h2
  cases h2
  exact hv ((indist_atom_iff.1 hia).2 hl)

/-- State A writes a new value into an observable cell, state B writes elsewhere: the results
are distinguishable. -/
theorem other_write_distinguishes {lab : Label} {mA mB mA' mB' : memory}
    (hm : MemIndist lab mA mB) (hm' : MemIndist lab mA' mB') {f : mframe} {addr : Int}
    {v vOld : Value} {lOld lf : Label} {pB : Pointer} {xB : Atom}
    (hA : store mA (Ptr f addr) (Atm v lOld) = some mA') (hB : store mB pB xB = some mB')
    (hne : Ptr f addr ≠ pB) (hl : load mA (Ptr f addr) = some (Atm vOld lOld))
    (hmlab : mlab mA (Ptr f addr) = some lf) (hst : flows f.2 lab = true)
    (hlf : flows lf lab = true) (hlOld : flows lOld lab = true) (hv : v ≠ vOld) : False := by
  obtain ⟨⟨vB, lB⟩, h2, hia⟩ := memIndist_load hm hst hmlab hlf hl
  obtain ⟨-, hvB⟩ := indist_atom_iff.1 hia
  cases hvB hlOld
  have hA' : load mA' (Ptr f addr) = some (Atm v lOld) := by rw [load_store hA, ite_eq_left rfl]
  have hB' : load mB' (Ptr f addr) = some (Atm vOld lB) := by
    rw [load_store hB, ite_eq_right hne, h2]
  exact cell_differs hm' hst (by rw [mlab_store hA, hmlab]) hlf hlOld hA' hB' hv

/-! ## Bug soundness -/

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_7.rules x = some false := by
  obtain ⟨lab, ⟨im1, m1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, m2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  have hpre := hv
  simp only [Valid, validB] at hpre
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, -⟩, -⟩ := hv
  simp only [member] at hb
  cases hw1 : writeSite (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1)) with
  | none => rw [hw1] at hb; cases hb
  | some w1 =>
  rw [hw1] at hb
  obtain ⟨_, _, f1, a1, lp1, v1, lv1, vOld1, lOld1, lf1, rfl, hi1, h11, h21, hl1, hm1⟩ :=
    writeSite_some hw1
  have hlow : is_low_SState (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1)) lab = flows pc1 lab := rfl
  rw [hlow] at hb
  cases hpc : flows pc1 lab
  · -- (a) a high PC: the step is compared with the state itself
    simp only [hpc, Bool.not_false, ite_true, Bool.and_eq_true, writeEnabled_eq, targets_iff] at hb
    obtain ⟨he1, hst, hlf, hlOld, hne⟩ := hb
    obtain ⟨m1', hs1, hstep1⟩ := fstep_Sb_write (s := .ST s1) (pc := pc1) hi1 h11 h21 hl1 hm1 he1
    have hnot : indist lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
        (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1)) = false := by
      cases h : indist lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
        (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
      · rfl
      · obtain ⟨-, hm, -⟩ := indist_St.1 h
        have hl1' : load m1' (Ptr f1 a1) = some (Atm v1 lOld1) := by
          rw [load_store hs1, ite_eq_left rfl]
        exact (cell_differs hm hst hm1 hlf hlOld hl1 hl1' (Ne.symm hne)).elim
    simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc,
      Bool.false_eq_true, ite_false, hnot, Bool.false_and]
  · -- (b) an observable PC: the two states write at different pointers
    simp only [hpc, Bool.not_true, Bool.false_eq_true, ite_false] at hb
    cases hw2 : writeSite (St im2 m2 (.ST s2) rs2 (PAtm j2 pc2)) with
    | none => rw [hw2] at hb; cases hb
    | some w2 =>
    rw [hw2] at hb
    obtain ⟨_, _, f2, a2, lp2, v2, lv2, vOld2, lOld2, lf2, rfl, hi2, h12, h22, hl2, hm2⟩ :=
      writeSite_some hw2
    simp only [Bool.and_eq_true, Bool.or_eq_true, writeEnabled_eq, targets_iff, bne_iff_ne,
      ne_eq] at hb
    obtain ⟨⟨⟨he1, he2⟩, hne⟩, htarget⟩ := hb
    obtain ⟨rfl, hm, hpceq, -, -⟩ := indist_St_low hind hpc
    cases hpceq
    obtain ⟨m1', hs1, hstep1⟩ := fstep_Sb_write (s := .ST s1) (pc := pc1) hi1 h11 h21 hl1 hm1 he1
    obtain ⟨m2', hs2, hstep2⟩ := fstep_Sb_write (s := .ST s2) (pc := pc1) hi2 h12 h22 hl2 hm2 he2
    have hnot : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
        (St im1 m2' (.ST s2) rs2 (PAtm (j1 + 1) pc1)) = false := by
      cases h : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
        (St im1 m2' (.ST s2) rs2 (PAtm (j1 + 1) pc1))
      · rfl
      · obtain ⟨-, hm', -⟩ := indist_St.1 h
        rcases htarget with ⟨hst, hlf, hlOld, hv⟩ | ⟨hst, hlf, hlOld, hv⟩
        · exact (other_write_distinguishes hm hm' hs1 hs2 hne hl1 hm1 hst hlf hlOld hv).elim
        · exact (other_write_distinguishes hm.symm hm'.symm hs2 hs1 (Ne.symm hne) hl2 hm2 hst
            hlf hlOld hv).elim
    simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc,
      hstep2, hnot, Bool.false_and]

theorem bug_soundness_thm (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun h => h (bug_soundness_core x hv hb)

end IFC.Claims.OpWrite_7
