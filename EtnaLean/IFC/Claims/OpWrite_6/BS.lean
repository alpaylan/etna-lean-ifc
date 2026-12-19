import EtnaLean.IFC.Claims.OpWrite_6.Common
/-!
# IFC/OpWrite_6: bug soundness

`Valid x → member x → ¬ P x`. b says that `st1` runs an enabled `Write` (`lv ⊑ lOld`, the buggy
side condition, so the buggy step stores `v @ lOld` at the pointer: `step_Sb_write`), and either
- (a) the PC is observable, `st2` runs an enabled `Write` too through a different pointer, and one
  of the two target slots is visible and gets a different value: the other run leaves that slot
  as it was, and indistinguishability of the inputs says it held the same old atom there, so the
  results differ at it (`other_run_conflict`); or
- (b) the PC is not observable (and stays so), and the target slot is visible and gets a different
  value: the result differs from `st1` at it (`slots_differ`).
In both cases SSNI_smart answers `some false`.

Uses only basic library lemmas: `indist_St`, `indist_St_low`, `indist_atom_iff`,
`indist_frame_iff`, `MemIndist.frames`, `MemIndist.symm` (`Lib/Indist.lean`), list and memory
lookups (`Lib/Lists.lean`, `Lib/Mem.lean`). No correctness theorem of `IFC.Lib` is used.
-/

namespace IFC.Claims.OpWrite_6
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Unpacking b -/

theorem enabledWrite_some {st : SState} {o : WriteOperands} (h : enabledWrite st = some o) :
    ∃ r1 r2 f addr lp v lv w lw lf d, SState_instr_lookup st = some (Write r1 r2) ∧
      registerContent (st_regs st) r1 = some (Atm (Vptr (Ptr f addr)) lp) ∧
      registerContent (st_regs st) r2 = some (Atm v lv) ∧
      Memory.get_memframe (st_mem st) f = some (.Fr lf d) ∧
      nth_error_Z d addr = some (Atm w lw) ∧ flows lv lw = true ∧
      o = ⟨Ptr f addr, v, w, lw, lf⟩ := by
  unfold enabledWrite at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p lp v lv h1 h2
      split at h
      · rename_i w lw lf hl hm
        split at h
        · rename_i hfl
          cases h
          obtain ⟨f, addr⟩ := p
          obtain ⟨lab0, d, hf, hn⟩ := load_some hl
          obtain ⟨d', hf'⟩ := mlab_some hm
          rw [hf] at hf'; cases hf'
          exact ⟨r1, r2, f, addr, lp, v, lv, w, lw, lf, d, hi, h1, h2, hf, hn, hfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem overwrites_unpack {lab : Label} {f : mframe} {addr : Int} {v w : Value} {lw lf : Label}
    (h : overwritesVisibleCell lab ⟨Ptr f addr, v, w, lw, lf⟩ = true) :
    flows f.2 lab = true ∧ flows lf lab = true ∧ flows lw lab = true ∧ v ≠ w := by
  simpa [overwritesVisibleCell, ptrStamp, Memory.stamp, Bool.and_eq_true, and_assoc] using h

/-! ## The buggy `Write` step into a slot that exists -/

theorem step_Sb_write {im : imem} {m : memory} {s : Stack} {rs : regSet} {j : Int} {pc : Label}
    {r1 r2 : regId} {f : mframe} {addr : Int} {lp lv lf lw : Label} {v w : Value}
    {d : List Atom} (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent rs r1 = some (Atm (Vptr (Ptr f addr)) lp))
    (h2 : registerContent rs r2 = some (Atm v lv))
    (hf : Memory.get_memframe m f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some (Atm w lw)) (hfl : flows lv lw = true) :
    ∃ m' d', store m (Ptr f addr) (Atm v lw) = some m' ∧
      fstep IFC.Sb_OpWrite_6.rules (St im m s rs (PAtm j pc)) =
        some (St im m' s rs (PAtm (j + 1) pc)) ∧
      Memory.get_memframe m' f = some (.Fr lf d') ∧ nth_error_Z d' addr = some (Atm v lw) := by
  obtain ⟨m', d', hs, hf', hn'⟩ := store_exists hf hn (Atm v lw)
  refine ⟨m', d', hs, fstep_write (lf := lf) (lOld := lw) (vOld := w) hi h1 h2
    (by simp [load, hf, hn]) (by simp [mlab, hf]) ?_ hs, hf', hn'⟩
  rw [run_tmr_Sb_write, ite_eq_left hfl]

/-! ## Distinguishable memories -/

/-- Two memories whose frames at an observable block hold different values at a slot with an
observable label (and an observable frame label) are not indistinguishable. -/
theorem slots_differ {lab : Label} {m1 m2 : memory} {f : mframe} {addr : Int} {lf lf' l l' : Label}
    {d1 d2 : List Atom} {v w : Value} (hst : flows f.2 lab = true) (hlf : flows lf lab = true)
    (hl : flows l lab = true) (hne : v ≠ w)
    (hf1 : Memory.get_memframe m1 f = some (.Fr lf d1)) (hn1 : nth_error_Z d1 addr = some (Atm v l))
    (hf2 : Memory.get_memframe m2 f = some (.Fr lf' d2)) (hn2 : nth_error_Z d2 addr = some (Atm w l')) :
    ¬ MemIndist lab m1 m2 := by
  intro hm
  obtain ⟨-, hd⟩ := indist_frame_iff.1 (MemIndist.frames hm hst hf1 hf2)
  exact hne ((indist_atom_iff.1 (indist_list_nth_error_Z_some (hd hlf) hn1 hn2)).2 hl)

/-- Run A wrote `v` into a visible slot that held `w ≠ v` in A's input; run B stored through a
different pointer. With indistinguishable inputs, B's result still holds `w` there. -/
theorem other_run_conflict {lab : Label} {mA mB mA' mB' : memory} {f : mframe} {addr : Int}
    {lf lw : Label} {d dA' : List Atom} {v w : Value} {pB : Pointer} {aB : Atom}
    (hm : MemIndist lab mA mB) (hst : flows f.2 lab = true) (hlf : flows lf lab = true)
    (hlw : flows lw lab = true) (hne : v ≠ w)
    (hf : Memory.get_memframe mA f = some (.Fr lf d)) (hn : nth_error_Z d addr = some (Atm w lw))
    (hfA' : Memory.get_memframe mA' f = some (.Fr lf dA'))
    (hnA' : nth_error_Z dA' addr = some (Atm v lw))
    (hsB : store mB pB aB = some mB') (hp : Ptr f addr ≠ pB) : ¬ MemIndist lab mA' mB' := by
  obtain ⟨⟨lf2, d2⟩, hf2, hfr⟩ := memIndist_frame_some hm hst hf
  obtain ⟨rfl, hd⟩ := indist_frame_iff.1 hfr
  obtain ⟨⟨w2, lw2⟩, hn2, hat⟩ := indist_list_nth_some (hd hlf) hn
  obtain ⟨rfl, hw⟩ := indist_atom_iff.1 hat
  cases hw hlw
  obtain ⟨dB', hfB', hnB'⟩ := store_other_slot hsB hp hf2 hn2
  exact slots_differ hst hlf hlw hne hfA' hnA' hfB' hnB'

/-! ## Bug soundness -/

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_6.rules x = some false := by
  obtain ⟨lab, ⟨im1, m1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, m2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  have hpre := hv
  simp only [Valid, validB] at hpre
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, -⟩, -⟩ := hv
  simp only [member] at hb
  cases he1 : enabledWrite (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1)) with
  | none => rw [he1] at hb; cases hb
  | some o1 =>
  rw [he1] at hb
  obtain ⟨_, _, f1, a1, _, v1, _, w1, lw1, lf1, d1, hi1, hr1, hr2, hf1, hn1, hfl1, rfl⟩ :=
    enabledWrite_some he1
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem] at hi1 hr1 hr2 hf1
  obtain ⟨m1', d1', hs1, hstep1, hf1', hn1'⟩ :=
    step_Sb_write (s := .ST s1) (pc := pc1) hi1 hr1 hr2 hf1 hn1 hfl1
  cases hpc : flows pc1 lab
  · -- (b): the PC is not observable and stays so; the result differs from `st1`
    simp only [st_pc, pc_lab, hpc, Bool.false_eq_true, ite_false] at hb
    obtain ⟨hst, hlf, hlw, hne⟩ := overwrites_unpack hb
    have hnot : indist lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
        (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1)) = false := by
      cases h : indist lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
        (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
      · rfl
      · exact absurd (indist_St.1 h).2.1 (slots_differ hst hlf hlw hne.symm hf1 hn1 hf1' hn1')
    simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc,
      Bool.false_eq_true, ite_false, hnot, Bool.false_and]
  · -- (a): the PC is observable; the two runs store through different pointers
    simp only [st_pc, pc_lab, hpc, ite_true] at hb
    cases he2 : enabledWrite (St im2 m2 (.ST s2) rs2 (PAtm j2 pc2)) with
    | none => rw [he2] at hb; cases hb
    | some o2 =>
    rw [he2] at hb
    obtain ⟨_, _, f2, a2, _, v2, _, w2, lw2, lf2, d2, hi2, hr1', hr2', hf2, hn2, hfl2, rfl⟩ :=
      enabledWrite_some he2
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem] at hi2 hr1' hr2' hf2
    obtain ⟨m2', d2', hs2, hstep2, hf2', hn2'⟩ :=
      step_Sb_write (s := .ST s2) (pc := pc2) hi2 hr1' hr2' hf2 hn2 hfl2
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
    obtain ⟨hpne, hvis⟩ := hb
    obtain ⟨-, hm, -⟩ := indist_St_low hind hpc
    have hnot : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
        (St im2 m2' (.ST s2) rs2 (PAtm (j2 + 1) pc2)) = false := by
      cases h : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
        (St im2 m2' (.ST s2) rs2 (PAtm (j2 + 1) pc2))
      · rfl
      · obtain ⟨-, hm', -⟩ := indist_St_low h hpc
        rcases hvis with hv | hv
        · obtain ⟨hst, hlf, hlw, hne⟩ := overwrites_unpack hv
          exact absurd hm' (other_run_conflict hm hst hlf hlw hne hf1 hn1 hf1' hn1' hs2 hpne)
        · obtain ⟨hst, hlf, hlw, hne⟩ := overwrites_unpack hv
          exact absurd hm'.symm (other_run_conflict hm.symm hst hlf hlw hne hf2 hn2 hf2' hn2' hs1
            (Ne.symm hpne))
    simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc, hstep2,
      hnot, Bool.false_and]

theorem bug_soundness_thm (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun h => h (bug_soundness_core x hv hb)

end IFC.Claims.OpWrite_6
