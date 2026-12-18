import EtnaLean.IFC.Lib.Steps.Common
/-!
# IFC correctness: noninterference when the PC is observable

`ssni_low`: two indistinguishable states with an observable PC, the first well formed, run the
same instruction; their steps give indistinguishable states. Per instruction: the rule's labels
are the same in both runs (indistinguishable atoms have equal labels); an observable result has
equal values (equal inputs at observable labels; frames at observable pointers have observable
stamps by well-formedness, so the two memories agree on them); a non-observable new PC leaves
only the memories and the cropped stacks to compare.
-/

namespace IFC.Lib
open IFC Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

variable {obs : Label}

theorem ssni_low {i i' : Instr} {st1 st2 st1' st2' : SState} (hind : indist obs st1 st2 = true)
    (hwf : WF st1) (hlow : flows (pc_lab (st_pc st1)) obs = true)
    (hi1 : SState_instr_lookup st1 = some i) (hi2 : SState_instr_lookup st2 = some i')
    (h1 : Step i st1 st1') (h2 : Step i' st2 st2') : indist obs st1' st2' = true := by
  obtain ⟨im1, μ1, ⟨s1⟩, r1, ⟨j, LPC⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, r2, pc2⟩ := st2
  obtain ⟨rfl, hm, rfl, hs, hr⟩ := indist_St_low hind hlow
  have : i' = i := by
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi1 hi2
    rw [hi1] at hi2
    exact (Option.some.inj hi2).symm
  subst this
  simp only [st_pc, pc_lab] at hlow
  clear hind hi1 hi2
  cases h1 with
  | lab ha hb =>
    cases h2 with
    | lab ha' hb' =>
      obtain ⟨rfl, -⟩ := reg_indist hr ha ha'
      exact indist_intro hm hs fun _ => ⟨rfl, regs_update_indist hr (indist_atom_refl _) hb hb'⟩
  | pcLab hb =>
    cases h2 with
    | pcLab hb' =>
      exact indist_intro hm hs fun _ => ⟨rfl, regs_update_indist hr (indist_atom_refl _) hb hb'⟩
  | putLab hb =>
    cases h2 with
    | putLab hb' =>
      exact indist_intro hm hs fun _ => ⟨rfl, regs_update_indist hr (indist_atom_refl _) hb hb'⟩
  | put hb =>
    cases h2 with
    | put hb' =>
      exact indist_intro hm hs fun _ => ⟨rfl, regs_update_indist hr (indist_atom_refl _) hb hb'⟩
  | nop =>
    cases h2 with
    | nop => exact indist_intro hm hs fun _ => ⟨rfl, hr⟩
  | mov ha hb =>
    cases h2 with
    | mov ha' hb' =>
      exact indist_intro hm hs fun _ =>
        ⟨rfl, regs_update_indist hr (indist_list_nth_error_Z_some hr ha ha') hb hb'⟩
  | pGetOff ha hb =>
    cases h2 with
    | pGetOff ha' hb' =>
      obtain ⟨rfl, hv⟩ := reg_indist hr ha ha'
      refine indist_intro hm hs fun _ => ⟨rfl, regs_update_indist hr ?_ hb hb'⟩
      exact indist_atom_same_label fun hK => by cases hv hK; rfl
  | binOp ha hb hc hd =>
    cases h2 with
    | binOp ha' hb' hc' hd' =>
      obtain ⟨rfl, hv1⟩ := reg_indist hr ha ha'
      obtain ⟨rfl, hv2⟩ := reg_indist hr hb hb'
      refine indist_intro hm hs fun _ => ⟨rfl, regs_update_indist hr ?_ hd hd'⟩
      refine indist_atom_same_label fun hl => ?_
      rw [hv1 (flows_of_join_left hl), hv2 (flows_of_join_right hl), hc'] at hc
      cases hc
      rfl
  | pSetOff ha hb hc =>
    cases h2 with
    | pSetOff ha' hb' hc' =>
      obtain ⟨rfl, hv1⟩ := reg_indist hr ha ha'
      obtain ⟨rfl, hv2⟩ := reg_indist hr hb hb'
      refine indist_intro hm hs fun _ => ⟨rfl, regs_update_indist hr ?_ hc hc'⟩
      refine indist_atom_same_label fun hl => ?_
      cases hv1 (flows_of_join_left hl)
      cases hv2 (flows_of_join_right hl)
      rfl
  | mLab ha hb hc =>
    cases h2 with
    | mLab ha' hb' hc' =>
      obtain ⟨rfl, hv⟩ := reg_indist hr ha ha'
      refine indist_intro hm hs fun _ => ⟨rfl, regs_update_indist hr ?_ hc hc'⟩
      refine indist_atom_same_label fun hK => ?_
      cases hv hK
      obtain ⟨d1, hf1⟩ := mlab_some hb
      obtain ⟨d2, hf2⟩ := mlab_some hb'
      have := hm.frames (wf_reg_ptr hwf hlow ha hK) hf1 hf2
      rw [indist_frame_iff] at this
      rw [this.1]
  | @mSize _ _ _ _ _ _ _ _ _ _ K _ _ _ ha hb hc hd =>
    cases h2 with
    | mSize ha' hb' hc' hd' =>
      obtain ⟨rfl, hv⟩ := reg_indist hr ha ha'
      refine indist_intro hm hs fun hl => ?_
      have hK : flows K obs = true := by
        rcases hl with hl | hl <;> exact flows_of_join_right hl
      cases hv hK
      obtain ⟨d1, hf1⟩ := mlab_some hb
      obtain ⟨d2, hf2⟩ := mlab_some hb'
      have hfr := hm.frames (wf_reg_ptr hwf hlow ha hK) hf1 hf2
      rw [indist_frame_iff] at hfr
      obtain ⟨rfl, hdd⟩ := hfr
      refine ⟨rfl, regs_update_indist hr (indist_atom_same_label fun hC => ?_) hd hd'⟩
      obtain ⟨lab1, data1, hg1, rfl⟩ := msize_some hc
      obtain ⟨lab2, data2, hg2, rfl⟩ := msize_some hc'
      simp only at hg1 hg2
      rw [hf1] at hg1
      rw [hf2] at hg2
      simp only [Option.some.injEq, memframe.Fr.injEq] at hg1 hg2
      obtain ⟨rfl, rfl⟩ := hg1
      obtain ⟨rfl, rfl⟩ := hg2
      rw [indist_list_length (hdd hC)]
  | @load _ _ _ _ _ _ _ _ _ _ K _ _ C _ ha hb hc hd =>
    cases h2 with
    | load ha' hb' hc' hd' =>
      obtain ⟨rfl, hv⟩ := reg_indist hr ha ha'
      refine indist_intro hm hs fun hl => ?_
      have hK : flows K obs = true := by
        rcases hl with hl | hl <;> exact flows_of_join_left (flows_of_join_right hl)
      cases hv hK
      obtain ⟨d1, hf1, hn1⟩ := load_frame hb hc
      obtain ⟨d2, hf2, hn2⟩ := load_frame hb' hc'
      have hfr := hm.frames (wf_reg_ptr hwf hlow ha hK) hf1 hf2
      rw [indist_frame_iff] at hfr
      obtain ⟨rfl, hdd⟩ := hfr
      have hC : flows C obs = true := by
        rcases hl with hl | hl <;> exact flows_of_join_right (flows_of_join_right hl)
      exact ⟨rfl, regs_update_indist hr (indist_list_nth_error_Z_some (hdd hC) hn1 hn2) hd hd'⟩
  | @jump _ _ _ _ _ _ _ _ Ll ha =>
    cases h2 with
    | jump ha' =>
      obtain ⟨rfl, hv⟩ := reg_indist hr ha ha'
      refine indist_intro hm hs fun hl => ?_
      have hL : flows Ll obs = true := by
        rcases hl with hl | hl <;> exact flows_of_join_right hl
      cases hv hL
      exact ⟨rfl, hr⟩
  | @bnz _ _ _ _ _ _ _ _ _ K ha =>
    cases h2 with
    | bnz ha' =>
      obtain ⟨rfl, hv⟩ := reg_indist hr ha ha'
      refine indist_intro hm hs fun hl => ?_
      have hK : flows K obs = true := by
        rcases hl with hl | hl <;> exact flows_of_join_left hl
      cases hv hK
      exact ⟨rfl, hr⟩
  | @bCall _ _ _ _ _ _ _ _ _ _ Ll _ K ha hb =>
    cases h2 with
    | bCall ha' hb' =>
      obtain ⟨rfl, hv1⟩ := reg_indist hr ha ha'
      obtain ⟨rfl, hv2⟩ := reg_indist hr hb hb'
      refine indist_intro hm ?_ fun hl => ?_
      · rw [indist_list_cons, hs, Bool.and_true, indist_stackFrame_iff]
        intro hl
        have hK : flows K obs = true := by
          rcases hl with hl | hl <;> exact flows_of_join_left hl
        cases hv2 hK
        exact ⟨rfl, hr, rfl, rfl⟩
      · have hL : flows Ll obs = true := by
          rcases hl with hl | hl <;> exact flows_of_join_left hl
        cases hv1 hL
        exact ⟨rfl, hr⟩
  | @bRet _ _ _ _ _ _ _ LPC' _ _ _ _ _ _ ha hf hb =>
    cases h2 with
    | bRet ha' hf' hb' =>
      rw [indist_list_cons, Bool.and_eq_true] at hs
      obtain ⟨hsf, hst⟩ := hs
      refine indist_intro hm hst fun hl => ?_
      obtain ⟨he, hsv, rfl, rfl⟩ := indist_stackFrame_iff.1 hsf hl
      cases he
      have hLPC' : flows LPC' obs = true := by
        rcases hl with hl | hl <;> exact hl
      obtain ⟨rfl, hv⟩ := reg_indist hr ha ha'
      refine ⟨rfl, regs_update_indist hsv (indist_atom_same_label fun hB => ?_) hb hb'⟩
      exact hv (flows_of_join_left (flows_trans hf (flows_join_of hB hLPC')))
  | @alloc _ _ _ _ _ _ _ _ _ _ K _ K' _ _ _ ha hb hc hd =>
    cases h2 with
    | alloc ha' hb' hc' hd' =>
      obtain ⟨rfl, hv1⟩ := reg_indist hr ha ha'
      obtain ⟨rfl, hv2⟩ := reg_indist hr hb hb'
      cases hst : flows (join K (join K' LPC)) obs
      · have hm' := (alloc_indist_self hc hst).symm.trans (hm.trans (alloc_indist_self hc' hst))
        refine indist_intro hm' hs fun _ => ⟨rfl, regs_update_indist hr (indist_atom_of_high ?_) hd hd'⟩
        cases hKK : flows (join K K') obs
        · rfl
        · rw [← join_assoc, flows_join_of hKK hlow] at hst
          cases hst
      · cases hv1 (flows_of_join_left hst)
        cases hv2 (flows_of_join_left (flows_of_join_right hst))
        obtain ⟨rfl, hm'⟩ := alloc_indist_same hm hc hc' hst
        exact indist_intro hm' hs fun _ => ⟨rfl, regs_update_indist hr (indist_atom_refl _) hd hd'⟩
  | @store _ _ _ _ _ _ _ _ _ _ lp _ _ _ _ ha hb hc hf hd =>
    cases h2 with
    | store ha' hb' hc' hf' hd' =>
      obtain ⟨rfl, hv1⟩ := reg_indist hr ha ha'
      obtain ⟨rfl, hv2⟩ := reg_indist hr hb hb'
      refine indist_intro ?_ hs fun _ => ⟨rfl, hr⟩
      cases hlp : flows lp obs
      · have hself : ∀ {μ μ' : memory} {fp : mframe} {addr : Int} {a : Atom} {lf : Label},
            mlab μ (Ptr fp addr) = some lf → flows (join lp LPC) lf = true →
            IFC.store μ (Ptr fp addr) a = some μ' → MemIndist obs μ μ' := by
          intro μ μ' fp addr a lf hc hf hd
          refine store_indist_self hd fun lab data old hfr _ hlab => ?_
          rw [mlab_frame hc hfr] at hlab
          rw [flows_of_join_left (flows_trans hf hlab)] at hlp
          cases hlp
        exact (hself hc hf hd).symm.trans (hm.trans (hself hc' hf' hd'))
      · cases hv1 hlp
        exact store_indist_same hm hd hd' fun _ _ _ _ _ => indist_atom_same_label hv2
  | @write _ _ _ _ _ _ _ _ _ _ lp _ lv _ _ _ _ ha hb hc hd hf he =>
    cases h2 with
    | write ha' hb' hc' hd' hf' he' =>
      obtain ⟨rfl, hv1⟩ := reg_indist hr ha ha'
      obtain ⟨rfl, hv2⟩ := reg_indist hr hb hb'
      refine indist_intro ?_ hs fun _ => ⟨rfl, hr⟩
      cases hlp : flows lp obs
      · have hself : ∀ {μ μ' : memory} {fp : mframe} {addr : Int} {v v0 : Value} {lv' lf : Label},
            IFC.load μ (Ptr fp addr) = some (Atm v0 lv') → mlab μ (Ptr fp addr) = some lf →
            flows (join (join LPC lp) lv) (join lf lv') = true →
            IFC.store μ (Ptr fp addr) (Atm v lv') = some μ' → MemIndist obs μ μ' := by
          intro μ μ' fp addr v v0 lv' lf hc hd hf he
          refine store_indist_self he fun lab data old hfr hn hlab => ?_
          obtain ⟨d, hfd, hnd⟩ := load_frame hc hd
          rw [hfd] at hfr
          simp only [Option.some.injEq, memframe.Fr.injEq] at hfr
          obtain ⟨rfl, rfl⟩ := hfr
          rw [hnd] at hn
          cases hn
          refine indist_atom_of_high ?_
          cases hlv : flows lv' obs
          · rfl
          · have := flows_trans hf (flows_join_of hlab hlv)
            rw [flows_of_join_right (flows_of_join_left this)] at hlp
            cases hlp
        exact (hself hc hd hf he).symm.trans (hm.trans (hself hc' hd' hf' he'))
      · cases hv1 hlp
        refine store_indist_same hm he he' fun lab data hfp hfr hlab => ?_
        obtain ⟨d1, hf1, hn1⟩ := load_frame hc hd
        obtain ⟨d2, hf2, hn2⟩ := load_frame hc' hd'
        rw [hf1] at hfr
        simp only [Option.some.injEq, memframe.Fr.injEq] at hfr
        obtain ⟨rfl, rfl⟩ := hfr
        have hfr := hm.frames hfp hf1 hf2
        rw [indist_frame_iff] at hfr
        obtain ⟨rfl, hdd⟩ := hfr
        obtain ⟨rfl, -⟩ := indist_atom_iff.1 (indist_list_nth_error_Z_some (hdd hlab) hn1 hn2)
        refine indist_atom_same_label fun hlv => ?_
        exact hv2 (flows_of_join_right (flows_trans hf (flows_join_of hlab hlv)))

end IFC.Lib
