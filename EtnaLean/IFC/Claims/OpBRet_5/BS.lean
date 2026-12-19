import EtnaLean.IFC.Claims.OpBRet_5.Step
import EtnaLean.IFC.Lib.Indist
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpBRet_5: bug soundness

An enabled `BRet` (b's `bretEnabled`: `LPC ⊑ B`, the result register `r` in the current and in
the saved registers) steps under the buggy table, to `PAtm jp LPC'` with the saved registers, `r`
replaced by the returned atom relabelled `B` (`bret_step`). Then b's two ways for P to fail:

- (a) the leak (`leak_not_indist`): at an observable PC, `indist` gives both states the same
  observable top frame and the same label at `r`, so different returned atoms are different
  values; at the observable label `B` the results are distinguishable;
- (b) the pointer exposure (`not_wf_of_returnsUnstampedPointer`): the returned pointer, labelled
  `B ⊑ l` in registers observable at `l` (`LPC' ⊑ l`), is an `l`-root of the result. Every frame
  `reachable_from_root_set` lists from it is `Reach`-able in the result (same memory,
  `reachable_from_root_set_congr`, `reachable_from_root_set_sound`), and one of them is stamped
  above `l`, so the result is not `WF` (`well_formed_iff`).

`bug_soundness` then follows `propSSNI_smart`'s three branches. Valid is used for the
precondition and, in (a), for `indist` of the inputs. Only basic library lemmas are used
(`Lib/Lists.lean`, `Lib/Indist.lean`'s eliminators, `Lib/Reach.lean`'s `Reach`,
`reachable_from_root_set_sound` and `well_formed_iff`); none of the correctness theorems.
-/

namespace IFC.Claims.OpBRet_5
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## What b says -/

theorem bretFrame_some {st : SState} {sf : StackFrame} (h : bretFrame st = some sf) :
    SState_instr_lookup st = some BRet ∧ ∃ rest, unStack (st_stack st) = sf :: rest := by
  unfold bretFrame at h
  split at h
  · next sf' rest hi hs =>
    cases h
    exact ⟨hi, rest, hs⟩
  · cases h

theorem bretEnabled_true {st : SState} (h : bretEnabled st = true) :
    ∃ jp LPC' saved r B v R, bretFrame st = some (SF (PAtm jp LPC') saved r B) ∧
      registerContent (st_regs st) r = some (Atm v R) ∧ flows (pc_lab (st_pc st)) B = true ∧
      (registerContent saved r).isSome = true := by
  unfold bretEnabled at h
  split at h
  · next p saved r B hf =>
    obtain ⟨jp, LPC'⟩ := p
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hpc, hc⟩, hs⟩ := h
    obtain ⟨⟨v, R⟩, hc⟩ := Option.isSome_iff_exists.1 hc
    exact ⟨jp, LPC', saved, r, B, v, R, hf, hc, hpc, hs⟩
  · cases h

/-! ## The buggy step -/

/-- An enabled `BRet` steps under the buggy table: pop the top frame, return the result register
at `B` into the saved registers, and go to the return address. -/
theorem fstep_Sb_of_frame {st : SState} {jp LPC' saved r B v R} {r' : regSet}
    (hf : bretFrame st = some (SF (PAtm jp LPC') saved r B))
    (hc : registerContent (st_regs st) r = some (Atm v R))
    (hpc : flows (pc_lab (st_pc st)) B = true)
    (hu : registerUpdate saved r (Atm v B) = some r') :
    ∃ rest, unStack (st_stack st) = SF (PAtm jp LPC') saved r B :: rest ∧
      fstep IFC.Sb_OpBRet_5.rules st =
        some (St (st_imem st) (st_mem st) (.ST rest) r' (PAtm jp LPC')) := by
  obtain ⟨hi, rest, hs⟩ := bretFrame_some hf
  refine ⟨rest, hs, ?_⟩
  obtain ⟨im, μ, ⟨s⟩, regs, ⟨j, LPC⟩⟩ := st
  simp only [st_stack, st_regs, st_pc, st_imem, st_mem, unStack, pc_lab, SState_instr_lookup,
    instr_lookup] at hs hi hc hpc ⊢
  subst hs
  rw [fstep_BRet _ hi, hc]
  simp only [run_tmr_Sb_BRet, hpc, ite_true, hu, Option.map_some]

/-! ## (b) pointer exposure breaks well-formedness -/

/-- `reachable_from_root_set` reads only the memory of its state. -/
theorem reachable_from_root_set_congr {obs : Label} {st st' : SState}
    (hm : st_mem st = st_mem st') (fuel : Nat) (visited worklist : List mframe) :
    reachable_from_root_set obs st fuel visited worklist =
      reachable_from_root_set obs st' fuel visited worklist := by
  induction fuel generalizing visited worklist with
  | zero => rfl
  | succ fuel ih =>
    cases worklist with
    | nil => rfl
    | cons h t => simp only [reachable_from_root_set, hm, ih]

/-- The returned pointer exposes a frame stamped above a label `l` at which the result's PC
(`LPC'`) and the pointer's new label (`B`) are observable: the result is not well formed. -/
theorem not_wf_of_returnsUnstampedPointer {st : SState} {jp LPC' saved r B v R} {r' : regSet}
    {σ : Stack} (hf : bretFrame st = some (SF (PAtm jp LPC') saved r B))
    (hc : registerContent (st_regs st) r = some (Atm v R))
    (hu : registerUpdate saved r (Atm v B) = some r')
    (he : returnsUnstampedPointer st = true) :
    well_formed (St (st_imem st) (st_mem st) σ r' (PAtm jp LPC')) = false := by
  have hra : returnedAtom st = some (Atm v R) := by simp [returnedAtom, hf, hc]
  unfold returnsUnstampedPointer at he
  obtain ⟨l, -, hl⟩ := List.any_eq_true.1 he
  simp only [frameObservable, hf, hra, Bool.and_eq_true] at hl
  obtain ⟨⟨hLPC', hB⟩, hp⟩ := hl
  obtain ⟨fp, i, rfl⟩ : ∃ fp i, v = Vptr (Ptr fp i) := by
    rcases v with _ | ⟨fp, i⟩ | _
    · simp at hp
    · exact ⟨fp, i, rfl⟩
    · simp at hp
  simp only [unstampedFrom] at hp
  obtain ⟨mf, hmf, hs⟩ := List.any_eq_true.1 hp
  cases hw : well_formed (St (st_imem st) (st_mem st) σ r' (PAtm jp LPC'))
  · rfl
  · exfalso
    have hmem : Atm (Vptr (Ptr fp i)) B ∈ r' := by
      have := nth_error_Z_update (l := saved) hu r
      simp only [ite_true] at this
      exact mem_of_nth_error_Z this
    have hroot : Reach l (St (st_imem st) (st_mem st) σ r' (PAtm jp LPC')) fp :=
      Reach.root (a := Atm (Vptr (Ptr fp i)) B) (Or.inl ⟨hLPC', hmem⟩) ⟨i, B, rfl, hB⟩
    rw [reachable_from_root_set_congr (st := st)
      (st' := St (st_imem st) (st_mem st) σ r' (PAtm jp LPC')) rfl] at hmf
    have hreach := reachable_from_root_set_sound _ [] [fp] (by simp)
      (by simpa using hroot) mf hmf
    have := well_formed_iff.1 hw l mf hreach
    simp [Memory.stamp, this] at hs

/-- An enabled `BRet` steps under the buggy table, the result's PC is observable exactly when the
return address is, and if the returned pointer exposes a frame stamped too high
(`exposesUnstamped`), the result is not well formed. -/
theorem bret_step {st : SState} (he : bretEnabled st = true) (lab : Label) :
    ∃ st', fstep IFC.Sb_OpBRet_5.rules st = some st' ∧
      flows (pc_lab (st_pc st')) lab = returnAddrObservable lab st ∧
      (exposesUnstamped st = true → well_formed st' = false) := by
  obtain ⟨jp, LPC', saved, r, B, v, R, hf, hc, hpc, hsv⟩ := bretEnabled_true he
  obtain ⟨r', hu⟩ := exists_registerUpdate (Atm v B) hsv
  obtain ⟨rest, -, hstep⟩ := fstep_Sb_of_frame hf hc hpc hu
  refine ⟨_, hstep, by simp [returnAddrObservable, hf, st_pc, pc_lab], fun hx => ?_⟩
  simp only [exposesUnstamped, Bool.and_eq_true] at hx
  exact not_wf_of_returnsUnstampedPointer hf hc hu hx.2

/-! ## (a) the leak at an observable PC -/

/-- Register sets that hold different values at an observable label in register `rr` are
distinguishable. -/
theorem regs_distinct {lab B : Label} {r1 r2 : regSet} {rr : regId} {v1 v2 : Value}
    (hB : flows B lab = true) (hne : v1 ≠ v2)
    (h1 : registerContent r1 rr = some (Atm v1 B)) (h2 : registerContent r2 rr = some (Atm v2 B)) :
    indist_list indist_atom lab r1 r2 = false := by
  cases h : indist_list indist_atom lab r1 r2
  · rfl
  · have := indist_atom_iff.1 (indist_list_nth_error_Z_some h h1 h2)
    exact absurd (this.2 hB) hne

/-- Two indistinguishable states at an observable PC, both at an enabled `BRet` whose top frame
is observable (`frameObservable`) in the first, returning different atoms: the buggy steps give
distinguishable results. -/
theorem leak_not_indist {lab : Label} {st1 st2 : SState} (he1 : bretEnabled st1 = true)
    (he2 : bretEnabled st2 = true) (hind : indist lab st1 st2 = true)
    (hlow : flows (pc_lab (st_pc st1)) lab = true) (hobs : frameObservable lab st1 = true)
    (hdiff : returnedDiffers st1 st2 = true) :
    ∃ st1' st2', fstep IFC.Sb_OpBRet_5.rules st1 = some st1' ∧
      fstep IFC.Sb_OpBRet_5.rules st2 = some st2' ∧ indist lab st1' st2' = false := by
  obtain ⟨jp1, LPC1, saved1, r1, B1, v1, R1, hf1, hc1, hpc1, hsv1⟩ := bretEnabled_true he1
  obtain ⟨jp2, LPC2, saved2, r2, B2, v2, R2, hf2, hc2, hpc2, hsv2⟩ := bretEnabled_true he2
  obtain ⟨r1', hu1⟩ := exists_registerUpdate (Atm v1 B1) hsv1
  obtain ⟨r2', hu2⟩ := exists_registerUpdate (Atm v2 B2) hsv2
  obtain ⟨rest1, hs1, hstep1⟩ := fstep_Sb_of_frame hf1 hc1 hpc1 hu1
  obtain ⟨rest2, hs2, hstep2⟩ := fstep_Sb_of_frame hf2 hc2 hpc2 hu2
  refine ⟨_, _, hstep1, hstep2, ?_⟩
  simp only [frameObservable, hf1, Bool.and_eq_true] at hobs
  obtain ⟨hLPC, hB⟩ := hobs
  have hne : Atm v1 R1 ≠ Atm v2 R2 := by
    simpa [returnedDiffers, returnedAtom, hf1, hf2, hc1, hc2] using hdiff
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, pc1⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, pc2⟩ := st2
  simp only [st_stack, st_regs, st_pc, st_imem, st_mem, unStack] at hs1 hs2 hc1 hc2 hlow ⊢
  subst hs1 hs2
  -- indistinguishability at the observable PC: the same observable top frame, related registers
  obtain ⟨-, -, -, hstk, hregs⟩ := indist_St_low hind hlow
  simp only [indist_list_cons, Bool.and_eq_true] at hstk
  obtain ⟨hp, -, rfl, rfl⟩ := indist_stackFrame_iff.1 hstk.1 (Or.inl hLPC)
  simp only [Ptr_atom.PAtm.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨rfl, -⟩ := indist_atom_iff.1 (indist_list_nth_error_Z_some hregs hc1 hc2)
  have hv : v1 ≠ v2 := fun h => hne (h ▸ rfl)
  -- the results hold different values at the observable label `B` in register `r`
  cases h : indist lab (St im1 μ1 (.ST rest1) r1' (PAtm jp1 LPC1))
    (St im2 μ2 (.ST rest2) r2' (PAtm jp1 LPC1))
  · rfl
  · obtain ⟨-, -, -, -, hr⟩ := indist_St_low h hLPC
    have e1 := nth_error_Z_update hu1 r1
    have e2 := nth_error_Z_update hu2 r1
    simp only [ite_true] at e1 e2
    rw [regs_distinct hB hv e1 e2] at hr
    cases hr

/-! ## Bug soundness -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro ⟨lab, st1, st2⟩ hv hm
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hw1⟩, hw2⟩ := hv
  unfold member at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨he1, hm⟩ := hm
  obtain ⟨st1', hstep1, hpc1, hx1⟩ := bret_step he1 lab
  unfold P Etna.Holds propSSNI_smart
  simp only [hind, hw1, hw2, Bool.and_self, ite_true, hstep1, is_low_SState]
  by_cases hlow : flows (pc_lab (st_pc st1)) lab = true
  · -- observable PC: both steps are compared
    simp only [isLow, hlow, ite_true] at hm
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hm
    obtain ⟨he2, hm⟩ := hm
    obtain ⟨st2', hstep2, -, hx2⟩ := bret_step he2 lab
    simp only [hlow, ite_true, hstep2]
    rcases hm with (⟨⟨-, hobs⟩, hdiff⟩ | h1) | h2
    · obtain ⟨a, b, ha, hb, hi⟩ := leak_not_indist he1 he2 hind hlow hobs hdiff
      rw [hstep1] at ha
      rw [hstep2] at hb
      cases ha; cases hb
      simp [hi]
    · simp [hx1 h1]
    · simp [hx2 h2]
  · simp only [isLow, hlow, Bool.false_eq_true, ite_false] at hm
    simp only [hlow, Bool.false_eq_true, ite_false, hpc1]
    by_cases hret : returnAddrObservable lab st1 = true
    · -- the step returns to an observable PC: st2's step is compared when it does too
      simp only [hret, ite_true] at hm
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hm
      obtain ⟨⟨he2, hret2⟩, hm⟩ := hm
      obtain ⟨st2', hstep2, hpc2, hx2⟩ := bret_step he2 lab
      simp only [hret, ite_true, hstep2, hpc2, hret2]
      rcases hm with h1 | h2
      · simp [hx1 h1]
      · simp [hx2 h2]
    · -- the step stays unobservable: only st1's result is checked
      simp only [hret, Bool.false_eq_true, ite_false] at hm
      simp only [hret, Bool.false_eq_true, ite_false]
      simp [hx1 hm]

end IFC.Claims.OpBRet_5
