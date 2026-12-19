import EtnaLean.IFC.Claims.OpWrite_5.Common
/-!
# IFC/OpWrite_5: bug soundness

`Valid x → member x → ¬ P x`. b says: the instruction is an enabled (under the bug) `Write` into
a slot the observer sees (stamp, frame label and old atom label observable) with a value
different from the slot's; and either the PC is not observable, or it is and the two states
write through different pointers (one of them changing an observable slot).

The buggy step stores `v @ lOld` and keeps the PC label (`target_step`).
- High PC (`leak_self`): the step stays at a non-observable PC, and its memory differs from the
  input's at the observable slot, so `indist lab st1 st1'` fails.
- Low PC (`leak_other`): the state writing the observable slot changes it; the other state's
  copy of that slot holds the old atom (`memIndist_cell`) and its store, through a different
  pointer, leaves it there (`store_other`); so the two results are distinguishable.

Uses only basic library lemmas: `indist_St`, `indist_St_low`, `MemIndist` (`Lib/Indist.lean`),
`load_some` / `mlab_some` / `store_some` (`Lib/Mem.lean`), list lookups (`Lib/Lists.lean`).
No correctness theorem of `IFC.Lib` is used.
-/

namespace IFC.Claims.OpWrite_5
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Unpacking b -/

theorem writeTarget_some {im : imem} {m : memory} {s : Stack} {rs : regSet} {j : Int}
    {pc : Label} {p : Pointer} {v : Value} {old : Atom}
    (h : writeTarget (St im m s rs (PAtm j pc)) = some (p, v, old)) :
    ∃ r1 r2 lp lv lf, nth_error_Z im j = some (Write r1 r2) ∧
      registerContent rs r1 = some (Atm (Vptr p) lp) ∧ registerContent rs r2 = some (Atm v lv) ∧
      load m p = some old ∧ mlab m p = some lf ∧ flows lv lf = true := by
  simp only [writeTarget, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem] at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p0 lp v0 lv h1 h2
      split at h
      · rename_i old0 lf hl hm
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨r1, r2, lp, lv, lf, hi, h1, h2, hl, hm, hc⟩
        · cases h
      all_goals cases h
    all_goals cases h
  all_goals cases h

theorem visible_unpack {obs : Label} {m : memory} {p : Pointer} {v : Value} {old : Atom}
    (h : visibleCellChange obs m p v old = true) :
    ∃ f addr lf ov ol, p = Ptr f addr ∧ mlab m p = some lf ∧ old = Atm ov ol ∧
      flows f.2 obs = true ∧ flows lf obs = true ∧ flows ol obs = true ∧ v ≠ ov := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨ov, ol⟩ := old
  simp only [visibleCellChange] at h
  cases hm : mlab m (Ptr f addr) with
  | none => simp [hm] at h
  | some lf =>
    simp only [hm, Memory.stamp, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨f, addr, lf, ov, ol, rfl, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem changes_unpack {obs : Label} {st : SState} (h : writeChangesVisibleCell obs st = true) :
    ∃ p v old, writeTarget st = some (p, v, old) ∧ visibleCellChange obs (st_mem st) p v old = true := by
  simp only [writeChangesVisibleCell] at h
  split at h
  · rename_i p v old ht
    exact ⟨p, v, old, ht, h⟩
  · cases h

theorem differ_unpack {st1 st2 : SState} (h : writeTargetsDiffer st1 st2 = true) :
    ∃ p1 v1 o1 p2 v2 o2, writeTarget st1 = some (p1, v1, o1) ∧
      writeTarget st2 = some (p2, v2, o2) ∧ p1 ≠ p2 := by
  simp only [writeTargetsDiffer] at h
  split at h
  · rename_i p1 v1 o1 p2 v2 o2 h1 h2
    exact ⟨p1, v1, o1, p2, v2, o2, h1, h2, by simpa using h⟩
  · cases h

/-! ## The buggy `Write` step at an enabled target -/

/-- An enabled `Write` target: the buggy step stores `v @ lOld` at `p`, keeping the PC label. -/
theorem target_step {im : imem} {m : memory} {s : Stack} {rs : regSet} {j : Int} {pc : Label}
    {p : Pointer} {v ov : Value} {ol : Label}
    (h : writeTarget (St im m s rs (PAtm j pc)) = some (p, v, Atm ov ol)) :
    ∃ m', store m p (Atm v ol) = some m' ∧
      fstep IFC.Sb_OpWrite_5.rules (St im m s rs (PAtm j pc)) =
        some (St im m' s rs (PAtm (j + 1) pc)) := by
  obtain ⟨r1, r2, lp, lv, lf, hi, h1, h2, hl, hm, hc⟩ := writeTarget_some h
  obtain ⟨f, addr⟩ := p
  obtain ⟨d, hf, hn⟩ := slot_of_load_mlab hl hm
  obtain ⟨m', hs⟩ := store_exists hf hn (Atm v ol)
  exact ⟨m', hs, fstep_write hi h1 h2 hl hm (by rw [run_tmr_Sb_write, ite_eq_left hc]) hs⟩

/-! ## The leaks, on memories -/

/-- Storing a different value into an observable slot makes the memory distinguishable from
the original. -/
theorem leak_self {lab : Label} {m m' : memory} {f : mframe} {addr : Int} {lf ol : Label}
    {d : List Atom} {v ov : Value} (hf : Memory.get_memframe m f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some (Atm ov ol)) (hst : flows f.2 lab = true)
    (hlf : flows lf lab = true) (hol : flows ol lab = true) (hne : v ≠ ov)
    (hs : store m (Ptr f addr) (Atm v ol) = some m') : ¬ MemIndist lab m m' := by
  intro h
  obtain ⟨d', hf', hn'⟩ := store_cell hs hf
  obtain ⟨d2, hf2, hn2⟩ := memIndist_cell h hst hlf hol hf hn
  rw [hf'] at hf2; cases hf2
  rw [hn'] at hn2
  simp only [Option.some.injEq, Atm.injEq] at hn2
  exact hne hn2.1

/-- One memory stores a different value into an observable slot, an indistinguishable one
stores through a different pointer: the results are distinguishable. -/
theorem leak_other {lab : Label} {mA mB mA' mB' : memory} (hm : MemIndist lab mA mB)
    {f : mframe} {addr : Int} {lf ol : Label} {d : List Atom} {v ov : Value} {pB : Pointer}
    {aB : Atom} (hf : Memory.get_memframe mA f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some (Atm ov ol)) (hst : flows f.2 lab = true)
    (hlf : flows lf lab = true) (hol : flows ol lab = true) (hne : v ≠ ov)
    (hsA : store mA (Ptr f addr) (Atm v ol) = some mA') (hsB : store mB pB aB = some mB')
    (hp : Ptr f addr ≠ pB) : ¬ MemIndist lab mA' mB' := by
  intro h
  obtain ⟨dA', hfA', hnA'⟩ := store_cell hsA hf
  obtain ⟨dB, hfB, hnB⟩ := memIndist_cell hm hst hlf hol hf hn
  obtain ⟨fB, addrB⟩ := pB
  obtain ⟨dB', hfB', hnB'⟩ := store_other hsB hfB hnB hp
  obtain ⟨d2, hf2, hn2⟩ := memIndist_cell h hst hlf hol hfA' hnA'
  rw [hfB'] at hf2; cases hf2
  rw [hnB'] at hn2
  simp only [Option.some.injEq, Atm.injEq] at hn2
  exact hne hn2.1.symm

/-- A state's enabled observable-slot change, read off b: the frame and the slot. -/
theorem changes_slot {lab : Label} {im : imem} {m : memory} {s : Stack} {rs : regSet} {j : Int}
    {pc : Label} {p : Pointer} {v ov : Value} {ol : Label}
    (ht : writeTarget (St im m s rs (PAtm j pc)) = some (p, v, Atm ov ol))
    (hvis : visibleCellChange lab m p v (Atm ov ol) = true) :
    ∃ f addr lf d, p = Ptr f addr ∧ Memory.get_memframe m f = some (.Fr lf d) ∧
      nth_error_Z d addr = some (Atm ov ol) ∧ flows f.2 lab = true ∧ flows lf lab = true ∧
      flows ol lab = true ∧ v ≠ ov := by
  obtain ⟨f, addr, lf, ov', ol', rfl, hm, hold, hst, hlf, hol, hne⟩ := visible_unpack hvis
  simp only [Atm.injEq] at hold
  obtain ⟨rfl, rfl⟩ := hold
  obtain ⟨-, -, -, -, -, -, -, -, hl, -, -⟩ := writeTarget_some ht
  obtain ⟨d, hf, hn⟩ := slot_of_load_mlab hl hm
  exact ⟨f, addr, lf, d, rfl, hf, hn, hst, hlf, hol, hne⟩

/-! ## Bug soundness -/

theorem bug_soundness_core (x : Input) (hv : Valid x) (hb : member x = true) :
    propSSNI_smart IFC.Sb_OpWrite_5.rules x = some false := by
  obtain ⟨lab, ⟨im1, m1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, m2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  have hpre := hv
  simp only [Valid, validB] at hpre
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, -⟩, -⟩ := hv
  have hmem := (indist_St.1 hind).2.1
  simp only [member, is_low_SState, st_pc, pc_lab, isLow] at hb
  cases hpc : flows pc1 lab
  · -- (B) the PC is not observable: the step stays there and changes an observable slot
    simp only [hpc, Bool.false_eq_true, ite_false] at hb
    obtain ⟨p, v, ⟨ov, ol⟩, ht, hvis⟩ := changes_unpack hb
    obtain ⟨f, addr, lf, d, rfl, hf, hn, hst, hlf, hol, hne⟩ := changes_slot ht hvis
    obtain ⟨m1', hs, hstep⟩ := target_step ht
    have hnot : indist lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
        (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1)) = false := by
      cases h : indist lab (St im1 m1 (.ST s1) rs1 (PAtm j1 pc1))
        (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
      · rfl
      · exact absurd (indist_St.1 h).2.1 (leak_self hf hn hst hlf hol hne hs)
    simp only [propSSNI_smart, hpre, ite_true, hstep, is_low_SState, st_pc, pc_lab, isLow, hpc,
      Bool.false_eq_true, ite_false, hnot, Bool.false_and]
  · -- (A) the PC is observable: different pointers, one of them changes an observable slot
    simp only [hpc, ite_true, Bool.and_eq_true, Bool.or_eq_true] at hb
    obtain ⟨hd, hch⟩ := hb
    obtain ⟨p1, v1, ⟨ov1, ol1⟩, p2, v2, ⟨ov2, ol2⟩, ht1, ht2, hp⟩ := differ_unpack hd
    obtain ⟨m1', hs1, hstep1⟩ := target_step ht1
    obtain ⟨m2', hs2, hstep2⟩ := target_step ht2
    have hnot : ¬ MemIndist lab m1' m2' := by
      rcases hch with hc | hc
      · obtain ⟨p, v, old, ht, hvis⟩ := changes_unpack hc
        rw [ht1] at ht
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        obtain ⟨f, addr, lf, d, rfl, hf, hn, hst, hlf, hol, hne⟩ := changes_slot ht1 hvis
        exact leak_other hmem hf hn hst hlf hol hne hs1 hs2 hp
      · obtain ⟨p, v, old, ht, hvis⟩ := changes_unpack hc
        rw [ht2] at ht
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        obtain ⟨f, addr, lf, d, rfl, hf, hn, hst, hlf, hol, hne⟩ := changes_slot ht2 hvis
        exact fun h => leak_other hmem.symm hf hn hst hlf hol hne hs2 hs1 (Ne.symm hp) h.symm
    have hnotI : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
        (St im2 m2' (.ST s2) rs2 (PAtm (j2 + 1) pc2)) = false := by
      cases h : indist lab (St im1 m1' (.ST s1) rs1 (PAtm (j1 + 1) pc1))
        (St im2 m2' (.ST s2) rs2 (PAtm (j2 + 1) pc2))
      · rfl
      · exact absurd (indist_St_low h hpc).2.1 hnot
    simp only [propSSNI_smart, hpre, ite_true, hstep1, is_low_SState, st_pc, pc_lab, isLow, hpc,
      hstep2, hnotI, Bool.false_and]

theorem bug_soundness_thm (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x :=
  fun h => h (bug_soundness_core x hv hb)

end IFC.Claims.OpWrite_5
