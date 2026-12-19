import EtnaLean.IFC.Claims.OpWrite_4.Common
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpWrite_4: bug soundness

`member x → Valid x → ¬ P x`. b says: `st1` is at an observable PC on `Write a b`, `a` holds an
observable pointer into a slot the observer sees (stamp, frame label `lf` and old label `lOld`
observable) with `pc ⊔ lp ⊑ lOld`, and `b` holds different values in the two states.
Indistinguishability then gives `st2` the same instruction, pointer, frame label and old atom
(`member_low_write`), so both buggy steps pass the side condition `pc ⊔ lp ⊑ lf ⊔ lOld` and store
the two different values, both labelled `lOld`, in the same observable slot
(`step_Sb_write`): the results are distinguishable, and SSNI_smart answers `some false`.

Uses only basic library lemmas: the lattice, `indist_St_low`, `indist_atom_iff`,
`indist_frame_iff`, `MemIndist.frames` (`Lib/Indist.lean`), list lookups (`Lib/Lists.lean`).
No correctness theorem of `IFC.Lib` is used.
-/

namespace IFC.Claims.OpWrite_4
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Unpacking b -/

theorem member_unpack {lab : Label} {st1 st2 : SState} (hb : member (.Var lab st1 st2) = true) :
    ∃ a b p lp, SState_instr_lookup st1 = some (Write a b) ∧
      registerContent (st_regs st1) a = some (Atm (Vptr p) lp) ∧
      flows (pc_lab (st_pc st1)) lab = true ∧ flows lp lab = true ∧
      observableSlotBelow lab (join (pc_lab (st_pc st1)) lp) (st_mem st1) p = true ∧
      regValuesDiffer (st_regs st1) (st_regs st2) b = true := by
  simp only [member, lowWriteOfSecret] at hb
  split at hb
  · rename_i a b _
    split at hb
    · rename_i p lp _
      simp only [Bool.and_eq_true] at hb
      exact ⟨a, b, p, lp, ‹_›, ‹_›, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
    · cases hb
  · cases hb

theorem slot_unpack {lab ctx : Label} {m : memory} {f : mframe} {addr : Int}
    (h : observableSlotBelow lab ctx m (Ptr f addr) = true) :
    ∃ lf d vOld lOld, Memory.get_memframe m f = some (.Fr lf d) ∧
      nth_error_Z d addr = some (Atm vOld lOld) ∧ flows f.2 lab = true ∧ flows lf lab = true ∧
      flows lOld lab = true ∧ flows ctx lOld = true := by
  simp only [observableSlotBelow, load, mlab] at h
  cases hf : Memory.get_memframe m f with
  | none => simp [hf] at h
  | some fr =>
    obtain ⟨lf, d⟩ := fr
    cases hn : nth_error_Z d addr with
    | none => simp [hf, hn] at h
    | some at0 =>
      obtain ⟨vOld, lOld⟩ := at0
      simp only [hf, hn, Bool.and_eq_true] at h
      exact ⟨lf, d, vOld, lOld, rfl, hn, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem diff_unpack {rs1 rs2 : regSet} {r : regId} (h : regValuesDiffer rs1 rs2 r = true) :
    ∃ v1 l1 v2 l2, registerContent rs1 r = some (Atm v1 l1) ∧
      registerContent rs2 r = some (Atm v2 l2) ∧ v1 ≠ v2 := by
  simp only [regValuesDiffer] at h
  split at h
  · rename_i v1 l1 v2 l2 h1 h2
    exact ⟨v1, l1, v2, l2, h1, h2, by simpa using h⟩
  · cases h

/-! ## The buggy `Write` step into a slot that exists -/

theorem step_Sb_write {im : imem} {m : memory} {s : Stack} {rs : regSet} {j : Int} {pc : Label}
    {a b : regId} {f : mframe} {addr : Int} {lp lv lf lOld : Label} {v vOld : Value}
    {d : List Atom} (hi : nth_error_Z im j = some (Write a b))
    (ha : registerContent rs a = some (Atm (Vptr (Ptr f addr)) lp))
    (hb : registerContent rs b = some (Atm v lv))
    (hf : Memory.get_memframe m f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some (Atm vOld lOld))
    (hrule : flows (join pc lp) (join lf lOld) = true) :
    ∃ m' d', fstep IFC.Sb_OpWrite_4.rules (St im m s rs (PAtm j pc)) =
        some (St im m' s rs (PAtm (j + 1) pc)) ∧
      Memory.get_memframe m' f = some (.Fr lf d') ∧ nth_error_Z d' addr = some (Atm v lOld) := by
  obtain ⟨m', d', hs, hf', hn'⟩ := store_exists hf hn (Atm v lOld)
  refine ⟨m', d', fstep_write (lf := lf) (lOld := lOld) (vOld := vOld) hi ha hb (by simp [load, hf, hn]) (by simp [mlab, hf]) ?_ hs, hf', hn'⟩
  rw [run_tmr_Sb_write, ite_eq_left hrule]

/-! ## Bug soundness -/

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_4.rules x = some false := by
  obtain ⟨lab, ⟨im1, m1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, m2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  have hpre := hv
  simp only [Valid, validB] at hpre
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, -⟩, -⟩ := hv
  obtain ⟨a, b, ⟨f, addr⟩, lp, hi, ha1, hpc, hlp, hslot, hdiff⟩ := member_unpack hb
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem, pc_lab]
    at hi ha1 hpc hslot hdiff
  obtain ⟨lf, d1, vOld, lOld, hf1, hn1, hst, hlf, hlOld, hctx⟩ := slot_unpack hslot
  obtain ⟨v1, lv1, v2, lv2, hb1, hb2, hne⟩ := diff_unpack hdiff
  -- st2 runs the same instruction on the same pointer, frame label and old atom
  obtain ⟨rfl, hm, hpceq, -, hregs⟩ := indist_St_low hind hpc
  cases hpceq
  obtain ⟨⟨pv, lp2⟩, ha2, hia⟩ := indist_list_nth_some hregs ha1
  obtain ⟨rfl, hpv⟩ := indist_atom_iff.1 hia
  cases hpv hlp
  obtain ⟨⟨lf2, d2⟩, hf2, hfr⟩ := memIndist_frame_some hm hst hf1
  obtain ⟨rfl, hd⟩ := indist_frame_iff.1 hfr
  obtain ⟨⟨vOld2, lOld2⟩, hn2, hat⟩ := indist_list_nth_some (hd hlf) hn1
  obtain ⟨rfl, hvo⟩ := indist_atom_iff.1 hat
  cases hvo hlOld
  -- both buggy steps store the two different values at the same observable slot, labelled lOld
  have hrule : flows (join pc1 lp) (join lf lOld) = true := flows_trans hctx (flows_join_right lf lOld)
  obtain ⟨m1', d1', hstep1, hf1', hn1'⟩ := step_Sb_write (s := .ST s1) hi ha1 hb1 hf1 hn1 hrule
  obtain ⟨m2', d2', hstep2, hf2', hn2'⟩ := step_Sb_write (s := .ST s2) hi ha2 hb2 hf2 hn2 hrule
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

end IFC.Claims.OpWrite_4
