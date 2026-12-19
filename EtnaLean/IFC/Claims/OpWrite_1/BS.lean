import EtnaLean.IFC.Claims.OpWrite_1.Common
/-!
# IFC/OpWrite_1: bug soundness

`Valid x → member x → ¬ P x`. The buggy `Write` rule has no side condition, so a `Write` whose
operands exist always steps, storing the value with the old slot's label (`step_Sb`). b's three
cases each give an observable slot whose two atoms (after the steps, or before and after the
single high step) have the same observable label but different values, so the memories are not
indistinguishable (`not_memIndist`), and SSNI_smart answers `some false` (`low_false`,
`high_false`):
- `lowPcSamePtr`: both runs write different values into the same observable slot;
- `lowPcDiffPtr`: one run writes into an observable slot the other run leaves alone
  (`load_store`: a store at `p2 ≠ p1` does not touch `p1`), and the values differ;
- `highPcLowSlot`: the high step changes the value of an observable slot.

Uses only basic library lemmas: `indist_atom_iff`, `indist_frame_iff`, `indist_mem_iff`,
`MemIndist.frames`, `MemIndist.symm` (`Lib/Indist.lean`), `load_some`, `mlab_some`, `store_some`
(`Lib/Mem.lean`), list lookups (`Lib/Lists.lean`). No correctness theorem of `IFC.Lib` is used.
-/

namespace IFC.Claims.OpWrite_1
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Unpacking b's helpers -/

theorem writeRegs_some {st : SState} {r1 r2 : regId} (h : writeRegs st = some (r1, r2)) :
    SState_instr_lookup st = some (Write r1 r2) := by
  unfold writeRegs at h
  split at h
  · next a b hi => cases h; exact hi
  · cases h

theorem regPointer_some {st : SState} {r : regId} {p : Pointer} (h : regPointer st r = some p) :
    ∃ lp, registerContent (st_regs st) r = some (Atm (Vptr p) lp) := by
  unfold regPointer at h
  split at h
  · next p' lp hr => cases h; exact ⟨lp, hr⟩
  · cases h

theorem regValue_some {st : SState} {r : regId} {v : Value} (h : regValue st r = some v) :
    ∃ lv, registerContent (st_regs st) r = some (Atm v lv) := by
  unfold regValue at h
  split at h
  · next v' lv hr => cases h; exact ⟨lv, hr⟩
  · cases h

theorem someDiffer_true {a b : Option Value} (h : someDiffer a b = true) :
    ∃ x y, a = some x ∧ b = some y ∧ x ≠ y := by
  cases a with
  | none => simp [someDiffer] at h
  | some x =>
    cases b with
    | none => simp [someDiffer] at h
    | some y => exact ⟨x, y, rfl, rfl, by simpa [someDiffer] using h⟩

theorem lowSlotValue_some {lab : Label} {st : SState} {f : mframe} {i : Int} {w : Value}
    (h : lowSlotValue lab st (Ptr f i) = some w) :
    ∃ k lf, load (st_mem st) (Ptr f i) = some (Atm w k) ∧ mlab (st_mem st) (Ptr f i) = some lf ∧
      flows f.2 lab = true ∧ flows lf lab = true ∧ flows k lab = true := by
  cases hl : load (st_mem st) (Ptr f i) with
  | none => simp [lowSlotValue, hl] at h
  | some a =>
    obtain ⟨v, k⟩ := a
    cases hm : mlab (st_mem st) (Ptr f i) with
    | none => simp [lowSlotValue, hl, hm] at h
    | some lf =>
      simp only [lowSlotValue, hl, hm, Memory.stamp] at h
      cases hc : (isLow f.snd lab && isLow lf lab && isLow k lab)
      · simp [hc] at h
      · simp only [hc, ite_true, Option.some.injEq] at h
        cases h
        simp only [Bool.and_eq_true] at hc
        exact ⟨k, lf, rfl, rfl, hc.1.1, hc.1.2, hc.2⟩

theorem slotExists_true {st : SState} {p : Pointer} (h : slotExists st p = true) :
    ∃ a lf, load (st_mem st) p = some a ∧ mlab (st_mem st) p = some lf := by
  simp only [slotExists, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨a, ha⟩, ⟨lf, hm⟩⟩ := h
  exact ⟨a, lf, ha, hm⟩

/-! ## The buggy `Write` step -/

/-- Under the buggy table a `Write` whose operands and slot exist steps: it stores the value with
the old slot label and keeps the PC label. -/
theorem step_Sb {st : SState} {r1 r2 : regId} {p : Pointer} {v vOld : Value} {k lf : Label}
    (hw : writeRegs st = some (r1, r2)) (hp : regPointer st r1 = some p)
    (hv : regValue st r2 = some v) (hl : load (st_mem st) p = some (Atm vOld k))
    (hm : mlab (st_mem st) p = some lf) :
    ∃ st', fstep IFC.Sb_OpWrite_1.rules st = some st' ∧
      store (st_mem st) p (Atm v k) = some (st_mem st') ∧ pc_lab (st_pc st') = pc_lab (st_pc st) := by
  obtain ⟨im, μ, s, r, ⟨j, pc⟩⟩ := st
  have hi := writeRegs_some hw
  obtain ⟨lp, h1⟩ := regPointer_some hp
  obtain ⟨lv, h2⟩ := regValue_some hv
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem] at hi h1 h2 hl hm
  obtain ⟨μ', hs⟩ := store_of_load hl hm (Atm v k)
  exact ⟨_, fstep_write hi h1 h2 hl hm (run_tmr_Sb_write lp lf lv k pc) hs, hs, rfl⟩

/-! ## Distinguishable memories, and the two SSNI branches -/

/-- An observable slot (stamp, frame label, and the first atom's label observable) holding
different values in two memories. -/
theorem not_memIndist {lab : Label} {m1 m2 : memory} {f : mframe} {i : Int} {u1 u2 : Value}
    {k1 k2 lf : Label} (hl1 : load m1 (Ptr f i) = some (Atm u1 k1))
    (hl2 : load m2 (Ptr f i) = some (Atm u2 k2)) (hm1 : mlab m1 (Ptr f i) = some lf)
    (hs : flows f.2 lab = true) (hlf : flows lf lab = true) (hk : flows k1 lab = true)
    (hne : u1 ≠ u2) : ¬ MemIndist lab m1 m2 := by
  intro h
  obtain ⟨l1, d1, hf1, hn1⟩ := load_some hl1
  obtain ⟨l2, d2, hf2, hn2⟩ := load_some hl2
  obtain ⟨d1', hf1'⟩ := mlab_some hm1
  simp only at hf1 hn1 hf2 hn2 hf1'
  rw [hf1] at hf1'
  cases hf1'
  obtain ⟨-, hd⟩ := indist_frame_iff.1 (MemIndist.frames h hs hf1 hf2)
  have hat := indist_list_nth_error_Z_some (hd hlf) hn1 hn2
  exact hne ((indist_atom_iff.1 hat).2 hk)

theorem memIndist_of_indist {lab : Label} {st1 st2 : SState} (h : indist lab st1 st2 = true) :
    MemIndist lab (st_mem st1) (st_mem st2) := by
  simp only [indist, Bool.and_eq_true] at h
  exact indist_mem_iff.1 h.1.2

/-- Observable PC: both steps succeed and their memories are distinguishable. -/
theorem low_false (t : table) {lab : Label} {st1 st2 st1' st2' : SState}
    (hv : Valid (.Var lab st1 st2)) (hlow : is_low_SState st1 lab = true)
    (h1 : fstep t st1 = some st1') (h2 : fstep t st2 = some st2')
    (hm : ¬ MemIndist lab (st_mem st1') (st_mem st2')) :
    propSSNI_smart t (.Var lab st1 st2) = some false := by
  have hind : indist lab st1' st2' = false := by
    cases h : indist lab st1' st2'
    · rfl
    · exact absurd (memIndist_of_indist h) hm
  simp only [Valid, validB] at hv
  simp only [propSSNI_smart, hv, ite_true, h1, hlow, h2, hind, Bool.false_and]

/-- Unobservable PC that stays unobservable: the step changes the memory distinguishably. -/
theorem high_false (t : table) {lab : Label} {st1 st2 st1' : SState}
    (hv : Valid (.Var lab st1 st2)) (hlow : is_low_SState st1 lab = false)
    (h1 : fstep t st1 = some st1') (hlow' : is_low_SState st1' lab = false)
    (hm : ¬ MemIndist lab (st_mem st1) (st_mem st1')) :
    propSSNI_smart t (.Var lab st1 st2) = some false := by
  have hind : indist lab st1 st1' = false := by
    cases h : indist lab st1 st1'
    · rfl
    · exact absurd (memIndist_of_indist h) hm
  simp only [Valid, validB] at hv
  simp only [propSSNI_smart, hv, ite_true, h1, hlow, hlow', hind, Bool.false_and,
    Bool.false_eq_true, ite_false]

/-! ## b's three cases -/

theorem bs_lowPcSamePtr {lab : Label} {st1 st2 : SState} (hv : Valid (.Var lab st1 st2))
    (h : lowPcSamePtr lab st1 st2 = true) :
    propSSNI_smart IFC.Sb_OpWrite_1.rules (.Var lab st1 st2) = some false := by
  unfold lowPcSamePtr at h
  split at h
  · next r1 r2 hw1 =>
    split at h
    · next p1 p2 hp1 hp2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨hlow, hw2⟩, ⟨⟨rfl, ⟨w1, hs1⟩⟩, ⟨w2, hs2⟩⟩, hd⟩ := h
      obtain ⟨f, i⟩ := p1
      obtain ⟨k1, lf1, hl1, hm1, hst, hlf, hk⟩ := lowSlotValue_some hs1
      obtain ⟨k2, lf2, hl2, hm2, -, -, -⟩ := lowSlotValue_some hs2
      obtain ⟨v1, v2, hv1, hv2, hne⟩ := someDiffer_true hd
      obtain ⟨st1', hstep1, hst1, -⟩ := step_Sb hw1 hp1 hv1 hl1 hm1
      obtain ⟨st2', hstep2, hst2, -⟩ := step_Sb hw2 hp2 hv2 hl2 hm2
      refine low_false _ hv hlow hstep1 hstep2 (not_memIndist (k2 := k2) ?_ ?_ (mlab_store hst1 hm1) hst hlf hk hne)
      · simpa using load_store hst1 hl1
      · simpa using load_store hst2 hl2
    · simp at h
  · cases h

theorem bs_lowPcDiffPtr {lab : Label} {st1 st2 : SState} (hv : Valid (.Var lab st1 st2))
    (h : lowPcDiffPtr lab st1 st2 = true) :
    propSSNI_smart IFC.Sb_OpWrite_1.rules (.Var lab st1 st2) = some false := by
  unfold lowPcDiffPtr at h
  split at h
  · next r1 r2 hw1 =>
    split at h
    · next p1 p2 hp1 hp2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.or_eq_true,
        Option.isSome_iff_exists] at h
      obtain ⟨⟨hlow, hw2⟩, ⟨⟨⟨⟨hne12, he1⟩, he2⟩, ⟨v2, hv2⟩⟩, ⟨v1, hv1⟩⟩, hcase⟩ := h
      obtain ⟨⟨vo1, ko1⟩, lfo1, hlo1, hmo1⟩ := slotExists_true he1
      obtain ⟨⟨vo2, ko2⟩, lfo2, hlo2, hmo2⟩ := slotExists_true he2
      obtain ⟨st1', hstep1, hst1, -⟩ := step_Sb hw1 hp1 hv1 hlo1 hmo1
      obtain ⟨st2', hstep2, hst2, -⟩ := step_Sb hw2 hp2 hv2 hlo2 hmo2
      refine low_false _ hv hlow hstep1 hstep2 ?_
      rcases hcase with ⟨⟨w1, hs1⟩, hd⟩ | ⟨⟨w2, hs2⟩, hd⟩
      · -- run 1 writes `v1` into the observable slot `p1`, which run 2 leaves at `w ≠ v1`
        obtain ⟨f, i⟩ := p1
        obtain ⟨x, w, hx, hw, hne⟩ := someDiffer_true hd
        rw [hv1] at hx; cases hx
        obtain ⟨k1, lf1, hl1, hm1, hst, hlf, hk⟩ := lowSlotValue_some hs1
        obtain ⟨k, -, hl2, -, -, -, -⟩ := lowSlotValue_some hw
        rw [hl1] at hlo1; cases hlo1
        refine not_memIndist (k2 := k) ?_ ?_ (mlab_store hst1 hm1) hst hlf hk hne
        · simpa using load_store hst1 hl1
        · simpa [hne12] using load_store hst2 hl2
      · -- run 2 writes `v2` into the observable slot `p2`, which run 1 leaves at `w ≠ v2`
        obtain ⟨f, i⟩ := p2
        obtain ⟨x, w, hx, hw, hne⟩ := someDiffer_true hd
        rw [hv2] at hx; cases hx
        obtain ⟨k2, lf2, hl2, hm2, hst, hlf, hk⟩ := lowSlotValue_some hs2
        obtain ⟨k, -, hl1, -, -, -, -⟩ := lowSlotValue_some hw
        rw [hl2] at hlo2; cases hlo2
        refine fun hm => not_memIndist (k2 := k) ?_ ?_ (mlab_store hst2 hm2) hst hlf hk hne hm.symm
        · simpa using load_store hst2 hl2
        · simpa [Ne.symm hne12] using load_store hst1 hl1
    · simp at h
  · cases h

theorem bs_highPcLowSlot {lab : Label} {st1 st2 : SState} (hv : Valid (.Var lab st1 st2))
    (h : highPcLowSlot lab st1 = true) :
    propSSNI_smart IFC.Sb_OpWrite_1.rules (.Var lab st1 st2) = some false := by
  unfold highPcLowSlot at h
  split at h
  · next r1 r2 hw1 =>
    split at h
    · next p hp =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hlow, hd⟩ := h
      obtain ⟨f, i⟩ := p
      obtain ⟨v, w, hv1, hw, hne⟩ := someDiffer_true hd
      obtain ⟨k, lf, hl, hm, hst, hlf, hk⟩ := lowSlotValue_some hw
      obtain ⟨st1', hstep1, hst1, hpc⟩ := step_Sb hw1 hp hv1 hl hm
      have hlow' : is_low_SState st1' lab = false := by
        unfold is_low_SState at hlow ⊢; rw [hpc]; exact hlow
      refine high_false _ hv hlow hstep1 hlow' (not_memIndist (k2 := k) hl ?_ hm hst hlf hk (Ne.symm hne))
      simpa using load_store hst1 hl
    · simp at h
  · cases h

/-! ## Bug soundness -/

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_1.rules x = some false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, Bool.or_eq_true] at hb
  rcases hb with (h | h) | h
  · exact bs_lowPcSamePtr hv h
  · exact bs_lowPcDiffPtr hv h
  · exact bs_highPcLowSlot hv h

theorem bug_soundness_thm (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun h => h (bug_soundness_core x hv hb)

end IFC.Claims.OpWrite_1
