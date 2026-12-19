import EtnaLean.IFC.Claims.OpStore_3.Store
/-!
# IFC/OpStore_3: bug soundness

`member x` and `Valid x` force `propSSNI_smart IFC.Sb_OpStore_3.rules x = some false`. The PC is
observable, so both states run the same `Store r1 r2` (`indist_St_low`). Both buggy stores are
enabled (`storeTargetOk`), and the two pointers differ, so each result holds its own state's atom
at its own target and the other state's old atom at the other target. One `observableCellDiffers`
check then makes the two result memories distinguishable (`store_breaks_MemIndist`).
-/

namespace IFC.Claims.OpStore_3
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom SState Instr Variation

/-! ## The pieces of b -/

theorem storeRegs_some {st : SState} {r1 r2 : regId} (h : storeRegs st = some (r1, r2)) :
    SState_instr_lookup st = some (Store r1 r2) := by
  unfold storeRegs at h
  split at h
  · rename_i r1' r2' hi; cases h; exact hi
  · cases h

theorem pointerIn_some {st : SState} {r : regId} {p : Pointer} {l : Label}
    (h : pointerIn st r = some (p, l)) :
    registerContent (st_regs st) r = some (Atm (Vptr p) l) := by
  unfold pointerIn at h
  split at h
  · rename_i p' l' hr; cases h; exact hr
  · cases h

theorem storeTargetOk_true {st : SState} {p : Pointer} (h : storeTargetOk st p = true) :
    ∃ lf old, mlab (st_mem st) p = some lf ∧ load (st_mem st) p = some old ∧
      flows (pc_lab (st_pc st)) lf = true := by
  unfold storeTargetOk at h
  split at h
  · rename_i lf old hl hld; exact ⟨lf, old, hl, hld, h⟩
  · cases h

theorem observableCellDiffers_true {obs : Label} {st : SState} {fp : mframe} {addr : Int}
    {a : Atom} (h : observableCellDiffers obs st (Ptr fp addr) a = true) :
    ∃ lf c, mlab (st_mem st) (Ptr fp addr) = some lf ∧ load (st_mem st) (Ptr fp addr) = some c ∧
      flows fp.2 obs = true ∧ flows lf obs = true ∧ indist_atom obs a c = false := by
  unfold observableCellDiffers at h
  dsimp only at h
  cases hl : mlab (st_mem st) (Ptr fp addr) with
  | none => rw [hl] at h; cases h
  | some lf =>
  cases hld : load (st_mem st) (Ptr fp addr) with
  | none => rw [hl, hld] at h; cases h
  | some c =>
  rw [hl, hld] at h
  simp only [Memory.stamp, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨lf, c, rfl, rfl, h.1.1, h.1.2, h.2⟩

/-! ## The buggy step of one state -/

/-- A `Store r1 r2` whose pointer register holds `p`, whose value register exists and whose
target is enabled (`storeTargetOk`) steps under the buggy table, changing only the memory. -/
theorem sb_store_step {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} {p : Pointer} {lp : Label} {a : Atom}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Store r1 r2))
    (h1 : pointerIn (St im μ σ r (PAtm j LPC)) r1 = some (p, lp))
    (h2 : registerContent r r2 = some a)
    (hok : storeTargetOk (St im μ σ r (PAtm j LPC)) p = true) :
    ∃ μ', store μ p a = some μ' ∧
      fstep Sb_OpStore_3.rules (St im μ σ r (PAtm j LPC)) = some (St im μ' σ r (PAtm (j + 1) LPC)) := by
  obtain ⟨lf, old, hl, hld, hflow⟩ := storeTargetOk_true hok
  obtain ⟨μ', hs⟩ := store_of_load hld a
  exact ⟨μ', hs, fstep_Sb_store hi (pointerIn_some h1) h2 hl hflow hs⟩

/-! ## Bug soundness -/

/-- Two stores through different pointers, one of which makes an observable cell of the other
memory differ: the result memories are distinguishable. -/
theorem split_store_breaks {obs : Label} {st1 st2 : SState} {μ1' μ2' : memory} {p1 p2 : Pointer}
    {a1 a2 : Atom} (hst1 : store (st_mem st1) p1 a1 = some μ1')
    (hst2 : store (st_mem st2) p2 a2 = some μ2') (hne : p1 ≠ p2)
    (hd : (observableCellDiffers obs st2 p1 a1 || observableCellDiffers obs st1 p2 a2) = true) :
    ¬ MemIndist obs μ1' μ2' := by
  intro hmi
  simp only [Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · -- the cell `p1`, in an observable frame of the second memory
    obtain ⟨fp, addr⟩ := p1
    obtain ⟨lf, c, hl, hld, hs, hlf, hdiff⟩ := observableCellDiffers_true hd
    exact store_breaks_MemIndist hst1 hs (by rw [mlab_store hst2]; exact hl) hlf
      (by rw [load_store_other hst2 hne]; exact hld) hdiff hmi
  · -- the cell `p2`, in an observable frame of the first memory
    obtain ⟨fp, addr⟩ := p2
    obtain ⟨lf, c, hl, hld, hs, hlf, hdiff⟩ := observableCellDiffers_true hd
    exact store_breaks_MemIndist hst2 hs (by rw [mlab_store hst1]; exact hl) hlf
      (by rw [load_store_other hst1 (Ne.symm hne)]; exact hld) hdiff hmi.symm

theorem bs_core {obs : Label} {st1 st2 : SState}
    (hv : (indist obs st1 st2 && well_formed st1 && well_formed st2) = true)
    (hm : member (Var obs st1 st2) = true) :
    propSSNI_smart Sb_OpStore_3.rules (Var obs st1 st2) = some false := by
  obtain ⟨im1, μ1, ⟨σ1⟩, rs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨σ2⟩, rs2, ⟨j2, LPC2⟩⟩ := st2
  unfold member at hm
  dsimp only at hm
  cases hr : storeRegs (St im1 μ1 (.ST σ1) rs1 (PAtm j1 LPC1)) with
  | none => rw [hr] at hm; cases hm
  | some rr =>
  obtain ⟨r1, r2⟩ := rr
  rw [hr] at hm
  dsimp only at hm
  split at hm
  · rename_i p1 lp p2 lp2 a1 a2 hp1 hp2 ha1 ha2
    simp only [is_low_SState, st_pc, pc_lab, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
    obtain ⟨⟨⟨⟨⟨hpc, -⟩, hne⟩, hok1⟩, hok2⟩, hd⟩ := hm
    simp only [st_regs] at ha1 ha2
    have hind1 : indist obs (St im1 μ1 (.ST σ1) rs1 (PAtm j1 LPC1))
        (St im2 μ2 (.ST σ2) rs2 (PAtm j2 LPC2)) = true := by
      simp only [Bool.and_eq_true] at hv; exact hv.1.1
    obtain ⟨rfl, -, hpceq, -, -⟩ := indist_St_low hind1 hpc
    cases hpceq
    have hi1 := storeRegs_some hr
    have hi2 : SState_instr_lookup (St im1 μ2 (.ST σ2) rs2 (PAtm j1 LPC1)) = some (Store r1 r2) :=
      hi1
    obtain ⟨μ1', hst1, hstep1⟩ := sb_store_step hi1 hp1 ha1 hok1
    obtain ⟨μ2', hst2, hstep2⟩ := sb_store_step hi2 hp2 ha2 hok2
    have hind : indist obs (St im1 μ1' (.ST σ1) rs1 (PAtm (j1 + 1) LPC1))
        (St im1 μ2' (.ST σ2) rs2 (PAtm (j1 + 1) LPC1)) = false := by
      cases hi : indist obs (St im1 μ1' (.ST σ1) rs1 (PAtm (j1 + 1) LPC1))
        (St im1 μ2' (.ST σ2) rs2 (PAtm (j1 + 1) LPC1)) with
      | false => rfl
      | true =>
        obtain ⟨-, hmi, -⟩ := indist_St.1 hi
        exact (split_store_breaks (st1 := St im1 μ1 (.ST σ1) rs1 (PAtm j1 LPC1))
          (st2 := St im1 μ2 (.ST σ2) rs2 (PAtm j1 LPC1)) hst1 hst2 hne hd hmi).elim
    unfold propSSNI_smart
    simp [hv, hstep1, hstep2, is_low_SState, st_pc, pc_lab, hpc, hind]
  · cases hm

/-- **Bug soundness.** -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨obs, st1, st2⟩ hv hm hP
  exact hP (bs_core hv hm)

end IFC.Claims.OpStore_3
