import EtnaLean.IFC.Claims.OpWrite_2.Common
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpWrite_2: bug soundness

`member x → Valid x → ¬ P x`. b says: `st1` is at an observable PC on `Write r1 r2`, `r1` holds a
pointer `p` (label `lp`) into an existing slot with `pc ⊔ lp ⊑ lf`, the frame's stamp, its label
`lf` and the old label `lOld` are observable, and `r2` holds different values in the two states.
Indistinguishability then gives `st2` the same instruction, pointer, frame label and old atom, so
both buggy steps pass the side condition `pc ⊔ lp ⊑ lf` and store the two different values, both
labelled `lOld`, in the same observable slot (`step_Sb_write`): the results are distinguishable,
and SSNI_smart answers `some false`. (b's clause "`lv` is not observable" is not needed.)

Uses only basic library lemmas: the lattice, `indist_St_low`, `indist_atom_iff`,
`indist_frame_iff`, `MemIndist.frames` (`Lib/Indist.lean`), list and memory lookups
(`Lib/Lists.lean`, `Lib/Mem.lean`). No correctness theorem of `IFC.Lib` is used.
-/

namespace IFC.Claims.OpWrite_2
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Unpacking b -/

theorem writeOperands_some {st1 st2 : SState} {p : Pointer} {lp lf lv lold : Label}
    {v1 v2 : Value} (h : writeOperands st1 st2 = some (p, lp, lf, v1, v2, lv, lold)) :
    ∃ r1 r2 vOld lv2, SState_instr_lookup st1 = some (Write r1 r2) ∧
      registerContent (st_regs st1) r1 = some (Atm (Vptr p) lp) ∧
      registerContent (st_regs st1) r2 = some (Atm v1 lv) ∧
      registerContent (st_regs st2) r2 = some (Atm v2 lv2) ∧
      load (st_mem st1) p = some (Atm vOld lold) ∧ mlab (st_mem st1) p = some lf := by
  unfold writeOperands at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p' lp' v1' lv' v2' lv2 ha hb1 hb2
      split at h
      · rename_i vOld lold' lf' hl hm
        cases h
        exact ⟨r1, r2, vOld, lv2, hi, ha, hb1, hb2, hl, hm⟩
      · cases h
    · cases h
  · cases h

theorem member_unpack {lab : Label} {st1 st2 : SState} (hb : member (.Var lab st1 st2) = true) :
    ∃ r1 r2 f addr lp lf v1 v2 lv lv2 vOld lold,
      SState_instr_lookup st1 = some (Write r1 r2) ∧
      registerContent (st_regs st1) r1 = some (Atm (Vptr (Ptr f addr)) lp) ∧
      registerContent (st_regs st1) r2 = some (Atm v1 lv) ∧
      registerContent (st_regs st2) r2 = some (Atm v2 lv2) ∧
      load (st_mem st1) (Ptr f addr) = some (Atm vOld lold) ∧
      mlab (st_mem st1) (Ptr f addr) = some lf ∧
      flows (pc_lab (st_pc st1)) lab = true ∧ flows (join (pc_lab (st_pc st1)) lp) lf = true ∧
      flows f.2 lab = true ∧ flows lf lab = true ∧ flows lold lab = true ∧ v1 ≠ v2 := by
  simp only [member, writeLeak] at hb
  cases hw : writeOperands st1 st2 with
  | none => simp [hw] at hb
  | some o =>
    obtain ⟨⟨f, addr⟩, lp, lf, v1, v2, lv, lold⟩ := o
    obtain ⟨r1, r2, vOld, lv2, hi, ha, hb1, hb2, hl, hm⟩ := writeOperands_some hw
    simp only [hw, stampLow, Memory.stamp, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    exact ⟨r1, r2, f, addr, lp, lf, v1, v2, lv, lv2, vOld, lold, hi, ha, hb1, hb2, hl, hm,
      hb.1.1.1.1.1.1, hb.1.1.1.1.1.2, hb.1.1.1.1.2, hb.1.1.1.2, hb.1.1.2, hb.2⟩

/-! ## The buggy `Write` step into a slot that exists -/

theorem step_Sb_write {im : imem} {m : memory} {s : Stack} {rs : regSet} {j : Int} {pc : Label}
    {a b : regId} {f : mframe} {addr : Int} {lp lv lf lOld : Label} {v vOld : Value}
    {d : List Atom} (hi : nth_error_Z im j = some (Write a b))
    (ha : registerContent rs a = some (Atm (Vptr (Ptr f addr)) lp))
    (hb : registerContent rs b = some (Atm v lv))
    (hf : Memory.get_memframe m f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some (Atm vOld lOld))
    (hrule : flows (join pc lp) lf = true) :
    ∃ m' d', fstep IFC.Sb_OpWrite_2.rules (St im m s rs (PAtm j pc)) =
        some (St im m' s rs (PAtm (j + 1) pc)) ∧
      Memory.get_memframe m' f = some (.Fr lf d') ∧ nth_error_Z d' addr = some (Atm v lOld) := by
  obtain ⟨m', d', hs, hf', hn'⟩ := store_exists hf hn (Atm v lOld)
  refine ⟨m', d', fstep_write (lf := lf) (lOld := lOld) (vOld := vOld) hi ha hb
    (by simp [load, hf, hn]) (by simp [mlab, hf]) ?_ hs, hf', hn'⟩
  rw [run_tmr_Sb_write, ite_eq_left hrule]

/-! ## Bug soundness -/

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_2.rules x = some false := by
  obtain ⟨lab, ⟨im1, m1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, m2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  have hpre := hv
  simp only [Valid, validB] at hpre
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, -⟩, -⟩ := hv
  obtain ⟨a, b, f, addr, lp, lf, v1, v2, lv, lv2, vOld, lOld, hi, ha1, hb1, hb2, hl, hm, hpc,
    hctx, hst, hlf, hlOld, hne⟩ := member_unpack hb
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem, pc_lab]
    at hi ha1 hb1 hb2 hl hm hpc hctx
  obtain ⟨lf0, d1, hf1, hn1⟩ := load_some hl
  obtain ⟨d1', hf1'⟩ := mlab_some hm
  simp only at hf1 hn1 hf1'
  rw [hf1] at hf1'; cases hf1'
  have hlp : flows lp lab = true := flows_trans (flows_join_right pc1 lp) (flows_trans hctx hlf)
  -- st2 runs the same instruction on the same pointer, frame label and old atom
  obtain ⟨rfl, hmem, hpceq, -, hregs⟩ := indist_St_low hind hpc
  cases hpceq
  obtain ⟨⟨pv, lp2⟩, ha2, hia⟩ := indist_list_nth_some hregs ha1
  obtain ⟨rfl, hpv⟩ := indist_atom_iff.1 hia
  cases hpv hlp
  obtain ⟨⟨lf2, d2⟩, hf2, hfr⟩ := memIndist_frame_some hmem hst hf1
  obtain ⟨rfl, hd⟩ := indist_frame_iff.1 hfr
  obtain ⟨⟨vOld2, lOld2⟩, hn2, hat⟩ := indist_list_nth_some (hd hlf) hn1
  obtain ⟨rfl, hvo⟩ := indist_atom_iff.1 hat
  cases hvo hlOld
  -- both buggy steps store the two different values at the same observable slot, labelled lOld
  obtain ⟨m1', d1', hstep1, hf1', hn1'⟩ := step_Sb_write (s := .ST s1) hi ha1 hb1 hf1 hn1 hctx
  obtain ⟨m2', d2', hstep2, hf2', hn2'⟩ := step_Sb_write (s := .ST s2) hi ha2 hb2 hf2 hn2 hctx
  have hnot : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
      (St im1 m2' (.ST s2) rs2 (PAtm (j1 + 1) pc1)) = false := by
    cases h : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
      (St im1 m2' (.ST s2) rs2 (PAtm (j1 + 1) pc1))
    · rfl
    · obtain ⟨-, hm', -⟩ := indist_St_low h hpc
      obtain ⟨-, hd'⟩ := indist_frame_iff.1 (MemIndist.frames hm' hst hf1' hf2')
      have hat' := indist_list_nth_error_Z_some (hd' hlf) hn1' hn2'
      exact absurd ((indist_atom_iff.1 hat').2 hlOld) hne
  simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc, hstep2,
    hnot, Bool.false_and]

theorem bug_soundness_thm (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun h => h (bug_soundness_core x hv hb)

end IFC.Claims.OpWrite_2
