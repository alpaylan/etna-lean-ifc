import EtnaLean.IFC.Claims.OpWrite_3.Common
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpWrite_3: bug soundness

`Valid x → member x → ¬ P x`. b requires the buggy `Write` steps that SSNI_smart takes to be
enabled (`pc ⊔ lp ⊑ lOld`, in `st1`, and in `st2` when the PC is observable), so they succeed
(`step_Sb_write`: the store finds the slot; the slot then holds `v @ lOld`, every other frame is
unchanged). Then one of:

1. leak (observable PC): the old label `lOld` and the frame label `lf` are observable, and the
   written values differ. The pointer is observable (`lp ⊑ lOld ⊑ lab`), so it is the same in
   `st2` and its frame is reachable at `lab`, hence stamped below `lab` (well-formedness of
   `st1`). The two results then hold different values under an observable label in the same
   observable slot: they are distinguishable (`leak_not_indist`).
2. bad pointer (in `st1`, or in `st2` when the PC is observable): the target frame `f` is
   reachable at some `l` before the step, so it still is after it (`reach_store`: the store
   changes only `f`'s cells, and a path through `f`'s cells has reached `f` already); the stored
   atom `v @ lOld` (with `lf`, `lOld ⊑ l`) is then an observable edge from `f` to `v`'s frame,
   whose stamp does not flow to `l`: the result is not well formed (`not_wf_of_badPointer`).

Every branch of SSNI_smart checks the well-formedness of `st1`'s result, and of `st2`'s when the
PC is observable; a `Write` keeps the PC label, so a high PC stays high.

Uses only basic library lemmas: the lattice, `Reach` and `well_formed_iff` (`Lib/Reach.lean`),
`indist_St_low`, `indist_atom_iff`, `indist_frame_iff`, `MemIndist.frames`, list lookups. No
correctness theorem of `IFC.Lib` (`ssni_smart_correct`, `Steps/`, `Step.wf`) is used.
-/

namespace IFC.Claims.OpWrite_3
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Unpacking b -/

theorem writeOperands_some {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {pc : Label} {p : Pointer} {lp lv lOld lf : Label} {v : Value}
    (h : writeOperands (St im μ s r (PAtm j pc)) = some (p, lp, v, lv, lOld, lf)) :
    ∃ r1 r2 vOld, nth_error_Z im j = some (Write r1 r2) ∧
      registerContent r r1 = some (Atm (Vptr p) lp) ∧ registerContent r r2 = some (Atm v lv) ∧
      load μ p = some (Atm vOld lOld) ∧ mlab μ p = some lf := by
  simp only [writeOperands, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem]
    at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p' lp' v' lv' h1 h2
      split at h
      · rename_i vOld lOld' lf' hl hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨r1, r2, vOld, hi, h1, h2, hl, hm⟩
      · cases h
    · cases h
  · cases h

theorem writeEnabled_some {st : SState} (h : writeEnabled st = true) :
    ∃ p lp v lv lOld lf, writeOperands st = some (p, lp, v, lv, lOld, lf) ∧
      flows (join (pc_lab (st_pc st)) lp) lOld = true := by
  simp only [writeEnabled] at h
  split at h
  · rename_i p lp v lv lOld lf hw
    exact ⟨p, lp, v, lv, lOld, lf, hw, h⟩
  · cases h

theorem secret_unpack {lab : Label} {st1 st2 : SState}
    (h : secretIntoObservableCell lab st1 st2 = true) :
    ∃ p1 lp1 v1 lv1 lOld1 lf1 p2 lp2 v2 lv2 lOld2 lf2,
      writeOperands st1 = some (p1, lp1, v1, lv1, lOld1, lf1) ∧
      writeOperands st2 = some (p2, lp2, v2, lv2, lOld2, lf2) ∧
      flows lOld1 lab = true ∧ flows lf1 lab = true ∧ v1 ≠ v2 := by
  simp only [secretIntoObservableCell, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i p1 lp1 v1 lv1 lOld1 lf1 p2 lp2 v2 lv2 lOld2 lf2 hw1 hw2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨p1, lp1, v1, lv1, lOld1, lf1, p2, lp2, v2, lv2, lOld2, lf2, hw1, hw2, h.1.1.1, h.1.1.2,
      h.2⟩
  · cases h

theorem badPointer_unpack {st : SState} (h : badPointer st = true) :
    ∃ l f addr lp v lv lOld lf s, writeOperands st = some (Ptr f addr, lp, v, lv, lOld, lf) ∧
      f ∈ reachable l st ∧ flows lf l = true ∧ flows lOld l = true ∧
      pointerStamp v = some s ∧ flows s l = false := by
  simp only [badPointer, List.any_eq_true] at h
  obtain ⟨l, -, h⟩ := h
  simp only [badPointerAt] at h
  split at h
  · rename_i f addr lp v lv lOld lf hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hlf⟩, hlOld⟩, hs⟩ := h
    split at hs
    · rename_i s hps
      exact ⟨l, f, addr, lp, v, lv, lOld, lf, s, hw, hr, hlf, hlOld, hps, by simpa using hs⟩
    · cases hs
  · cases h

/-! ## The buggy `Write` step, when enabled -/

theorem step_Sb_write {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int} {pc : Label}
    {f : mframe} {addr : Int} {lp lv lOld lf : Label} {v : Value}
    (hw : writeOperands (St im μ s r (PAtm j pc)) = some (Ptr f addr, lp, v, lv, lOld, lf))
    (hc : flows (join pc lp) lOld = true) :
    ∃ μ' d', fstep IFC.Sb_OpWrite_3.rules (St im μ s r (PAtm j pc)) =
        some (St im μ' s r (PAtm (j + 1) pc)) ∧
      Memory.get_memframe μ' f = some (.Fr lf d') ∧ nth_error_Z d' addr = some (Atm v lOld) ∧
      ∀ b, b ≠ f → Memory.get_memframe μ' b = Memory.get_memframe μ b := by
  obtain ⟨r1, r2, vOld, hi, h1, h2, hl, hm⟩ := writeOperands_some hw
  obtain ⟨lab0, d, hf, hn⟩ := load_some hl
  obtain ⟨d0, hf0⟩ := mlab_some hm
  rw [hf] at hf0; cases hf0
  obtain ⟨μ', d', hs, hf', hn', hother⟩ := store_exists hf hn (Atm v lOld)
  exact ⟨μ', d', fstep_write hi h1 h2 hl hm (by rw [run_tmr_Sb_write, ite_eq_left hc]) hs, hf',
    hn', hother⟩

/-! ## Case 2: a bad pointer breaks well-formedness -/

/-- A store into the frame `f` that leaves the roots and every other frame unchanged keeps `f`
reachable: a path to `f` through `f`'s own cells has reached `f` already. -/
theorem reach_store {l : Label} {im : imem} {μ μ' : memory} {s : Stack} {r : regSet} {j j' : Int}
    {pc : Label} {f : mframe}
    (hother : ∀ b, b ≠ f → Memory.get_memframe μ' b = Memory.get_memframe μ b)
    (hf : Reach l (St im μ s r (PAtm j pc)) f) : Reach l (St im μ' s r (PAtm j' pc)) f := by
  have key : ∀ b, Reach l (St im μ s r (PAtm j pc)) b →
      Reach l (St im μ' s r (PAtm j' pc)) f ∨ Reach l (St im μ' s r (PAtm j' pc)) b := by
    intro b hb
    induction hb with
    | root ha hp => exact Or.inr (Reach.root ha hp)
    | @step b0 b _ hs ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases hb0 : b0 = f
        · subst hb0; exact Or.inl h
        · obtain ⟨lf, atoms, a, hm, hlf, ha, hp⟩ := hs
          exact Or.inr (Reach.step h ⟨lf, atoms, a, (hother _ hb0).trans hm, hlf, ha, hp⟩)
  exact (key f hf).elim id id

theorem not_wf_of_badPointer {l : Label} {im : imem} {μ μ' : memory} {s : Stack} {r : regSet}
    {j j' : Int} {pc : Label} {f : mframe} {addr : Int} {lOld lf sv : Label} {d' : List Atom}
    {v : Value}
    (hreach : f ∈ reachable l (St im μ s r (PAtm j pc)))
    (hother : ∀ b, b ≠ f → Memory.get_memframe μ' b = Memory.get_memframe μ b)
    (hf' : Memory.get_memframe μ' f = some (.Fr lf d'))
    (hn' : nth_error_Z d' addr = some (Atm v lOld))
    (hlf : flows lf l = true) (hlOld : flows lOld l = true)
    (hv : pointerStamp v = some sv) (hsv : flows sv l = false) :
    well_formed (St im μ' s r (PAtm j' pc)) = false := by
  cases v with
  | Vptr q =>
    obtain ⟨fq, o⟩ := q
    simp only [pointerStamp, Option.some.injEq, Memory.stamp] at hv
    subst hv
    have hq : Reach l (St im μ' s r (PAtm j' pc)) fq :=
      Reach.step (reach_store hother (reach_of_mem_reachable hreach))
        ⟨lf, d', _, hf', hlf, mem_of_nth_error_Z hn', ⟨o, lOld, rfl, hlOld⟩⟩
    cases hwf : well_formed (St im μ' s r (PAtm j' pc))
    · rfl
    · have := well_formed_iff.1 hwf l fq hq
      rw [hsv] at this; cases this
  | Vint _ => simp [pointerStamp] at hv
  | Vlab _ => simp [pointerStamp] at hv

/-- An enabled `Write` with a bad pointer: the buggy step succeeds, and its result is not well
formed. -/
theorem step_Sb_badPointer {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {pc : Label} (hen : writeEnabled (St im μ s r (PAtm j pc)) = true)
    (hbad : badPointer (St im μ s r (PAtm j pc)) = true) :
    ∃ μ', fstep IFC.Sb_OpWrite_3.rules (St im μ s r (PAtm j pc)) =
        some (St im μ' s r (PAtm (j + 1) pc)) ∧
      well_formed (St im μ' s r (PAtm (j + 1) pc)) = false := by
  obtain ⟨l, f, addr, lp, v, lv, lOld, lf, sv, hw, hr, hlf, hlOld, hv, hsv⟩ :=
    badPointer_unpack hbad
  obtain ⟨_, _, _, _, _, _, hw', hc⟩ := writeEnabled_some hen
  rw [hw] at hw'
  simp only [Option.some.injEq, Prod.mk.injEq] at hw'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw'
  obtain ⟨μ', d', hstep, hf', hn', hother⟩ := step_Sb_write hw hc
  exact ⟨μ', hstep, not_wf_of_badPointer hr hother hf' hn' hlf hlOld hv hsv⟩

/-- An enabled `Write`: the buggy step succeeds. -/
theorem step_Sb_enabled {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {pc : Label} (hen : writeEnabled (St im μ s r (PAtm j pc)) = true) :
    ∃ μ', fstep IFC.Sb_OpWrite_3.rules (St im μ s r (PAtm j pc)) =
        some (St im μ' s r (PAtm (j + 1) pc)) := by
  obtain ⟨⟨f, addr⟩, _, _, _, _, _, hw, hc⟩ := writeEnabled_some hen
  obtain ⟨μ', _, hstep, -⟩ := step_Sb_write hw hc
  exact ⟨μ', hstep⟩

/-! ## Case 1: a secret into an observable cell breaks indistinguishability -/

theorem leak_not_indist {lab : Label} {im : imem} {m1 m2 : memory} {s1 s2 : List StackFrame}
    {rs1 rs2 : regSet} {j : Int} {pc : Label}
    (hind : indist lab (St im m1 (.ST s1) rs1 (PAtm j pc)) (St im m2 (.ST s2) rs2 (PAtm j pc))
      = true)
    (hwf : well_formed (St im m1 (.ST s1) rs1 (PAtm j pc)) = true)
    (hpc : flows pc lab = true)
    (hen2 : writeEnabled (St im m2 (.ST s2) rs2 (PAtm j pc)) = true)
    (hsec : secretIntoObservableCell lab (St im m1 (.ST s1) rs1 (PAtm j pc))
      (St im m2 (.ST s2) rs2 (PAtm j pc)) = true)
    (hen1 : writeEnabled (St im m1 (.ST s1) rs1 (PAtm j pc)) = true) :
    ∃ m1' m2', fstep IFC.Sb_OpWrite_3.rules (St im m1 (.ST s1) rs1 (PAtm j pc)) =
        some (St im m1' (.ST s1) rs1 (PAtm (j + 1) pc)) ∧
      fstep IFC.Sb_OpWrite_3.rules (St im m2 (.ST s2) rs2 (PAtm j pc)) =
        some (St im m2' (.ST s2) rs2 (PAtm (j + 1) pc)) ∧
      indist lab (St im m1' (.ST s1) rs1 (PAtm (j + 1) pc))
        (St im m2' (.ST s2) rs2 (PAtm (j + 1) pc)) = false := by
  obtain ⟨⟨f, addr⟩, lp, v1, lv1, lOld, lf, p2, lp2, v2, lv2, lOld2, lf2, hw1, hw2, hlOld, hlf,
    hne⟩ := secret_unpack hsec
  obtain ⟨_, _, _, _, _, _, hw1', hc1⟩ := writeEnabled_some hen1
  rw [hw1] at hw1'
  simp only [Option.some.injEq, Prod.mk.injEq] at hw1'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw1'
  obtain ⟨_, _, _, _, _, _, hw2', hc2⟩ := writeEnabled_some hen2
  rw [hw2] at hw2'
  simp only [Option.some.injEq, Prod.mk.injEq] at hw2'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw2'
  simp only [st_pc, pc_lab] at hc1 hc2
  obtain ⟨a, b, -, hi, ha1, -, -, -⟩ := writeOperands_some hw1
  obtain ⟨a2, b2, -, hi2, ha2, -, -, -⟩ := writeOperands_some hw2
  rw [hi] at hi2; cases hi2
  -- the pointer is observable, hence the same in st2, and its frame is stamped below lab
  obtain ⟨-, hm, -, -, hregs⟩ := indist_St_low hind hpc
  have hlp : flows lp lab = true :=
    flows_trans (flows_of_join_right hc1) hlOld
  have hia := indist_list_nth_error_Z_some hregs ha1 ha2
  obtain ⟨-, hpv⟩ := indist_atom_iff.1 hia
  cases hpv hlp
  have hst : flows f.2 lab = true :=
    well_formed_iff.1 hwf lab f
      (Reach.root (Or.inl ⟨hpc, mem_of_nth_error_Z ha1⟩) ⟨addr, lp, rfl, hlp⟩)
  -- both buggy steps store into the same observable slot
  obtain ⟨m1', d1', hstep1, hf1', hn1', -⟩ := step_Sb_write hw1 hc1
  obtain ⟨m2', d2', hstep2, hf2', hn2', -⟩ := step_Sb_write hw2 hc2
  refine ⟨m1', m2', hstep1, hstep2, ?_⟩
  cases h : indist lab (St im m1' (.ST s1) rs1 (PAtm (j + 1) pc))
    (St im m2' (.ST s2) rs2 (PAtm (j + 1) pc))
  · rfl
  · obtain ⟨-, hm', -⟩ := indist_St_low h hpc
    obtain ⟨-, hd'⟩ := indist_frame_iff.1 (MemIndist.frames hm' hst hf1' hf2')
    have hat' := indist_list_nth_error_Z_some (hd' hlf) hn1' hn2'
    exact absurd ((indist_atom_iff.1 hat').2 hlOld) hne

/-! ## Bug soundness -/

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_3.rules x = some false := by
  obtain ⟨lab, ⟨im1, m1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, m2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  have hpre := hv
  simp only [Valid, validB] at hpre
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, -⟩ := hv
  simp only [member, neededStepsEnabled, Bool.and_eq_true, Bool.or_eq_true] at hb
  obtain ⟨⟨hen1, hen2⟩, hcase⟩ := hb
  simp only [st_pc, pc_lab, isLow] at hen2 hcase
  by_cases hpc : flows pc1 lab = true
  · -- observable PC: both steps succeed, at the same instruction and PC
    obtain ⟨rfl, -, hpceq, -, -⟩ := indist_St_low hind hpc
    cases hpceq
    have hen2' : writeEnabled (St im1 m2 (.ST s2) rs2 (PAtm j1 pc1)) = true := by
      simpa [hpc] using hen2
    simp only [hpc, true_and] at hcase
    rcases hcase with (hsec | hbad1) | hbad2
    · obtain ⟨m1', m2', hstep1, hstep2, hnot⟩ :=
        leak_not_indist hind hwf1 hpc hen2' hsec hen1
      simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc,
        hstep2, hnot, Bool.false_and]
    · obtain ⟨m1', hstep1, hwf1'⟩ := step_Sb_badPointer hen1 hbad1
      obtain ⟨m2', hstep2⟩ := step_Sb_enabled hen2'
      simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc,
        hstep2, hwf1', Bool.and_false, Bool.false_and]
    · obtain ⟨m1', hstep1⟩ := step_Sb_enabled hen1
      obtain ⟨m2', hstep2, hwf2'⟩ := step_Sb_badPointer hen2' hbad2
      simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc,
        hstep2, hwf2', Bool.and_false]
  · -- high PC: only the bad-pointer case of st1 applies; the step stays high
    have hpc' : flows pc1 lab = false := by simpa using hpc
    have hbad1 : badPointer (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1)) = true := by
      simpa [hpc', secretIntoObservableCell, st_pc, pc_lab] using hcase
    obtain ⟨m1', hstep1, hwf1'⟩ := step_Sb_badPointer hen1 hbad1
    simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, hpc',
      Bool.false_eq_true, ite_false, hwf1', Bool.and_false]

theorem bug_soundness_thm (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun h => h (bug_soundness_core x hv hb)

end IFC.Claims.OpWrite_3
