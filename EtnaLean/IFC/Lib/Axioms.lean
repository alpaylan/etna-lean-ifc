import EtnaLean.IFC.Lib.Summary
/-!
# Axioms of the IFC correctness library

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/IFC/Lib/Axioms.lean` (not part of the build).
-/

-- Lib/Lattice.lean
#print axioms IFC.Lib.flows_refl
#print axioms IFC.Lib.flows_trans
#print axioms IFC.Lib.flows_antisymm
#print axioms IFC.Lib.flows_bot
#print axioms IFC.Lib.flows_L
#print axioms IFC.Lib.flows_join
#print axioms IFC.Lib.flows_join_left
#print axioms IFC.Lib.flows_join_right
#print axioms IFC.Lib.join_comm
#print axioms IFC.Lib.join_assoc
#print axioms IFC.Lib.join_bot_left
#print axioms IFC.Lib.join_bot_right
#print axioms IFC.Lib.flows_join_iff
#print axioms IFC.Lib.flows_join_of
#print axioms IFC.Lib.flows_of_join_left
#print axioms IFC.Lib.flows_of_join_right
#print axioms IFC.Lib.mem_all_labels
#print axioms IFC.Lib.mem_allThingsBelow
-- Lib/Lists.lean
#print axioms IFC.Lib.update_list_eq
#print axioms IFC.Lib.update_list_Z_eq
#print axioms IFC.Lib.update_list_Z_some
#print axioms IFC.Lib.update_list_Z_length
#print axioms IFC.Lib.nth_error_Z_eq
#print axioms IFC.Lib.nth_error_Z_update
#print axioms IFC.Lib.mem_of_nth_error_Z
#print axioms IFC.Lib.mem_of_update_list_Z
#print axioms IFC.Lib.nth_error_Z_some_iff
#print axioms IFC.Lib.indist_list_nil
#print axioms IFC.Lib.indist_list_nil_cons
#print axioms IFC.Lib.indist_list_cons_nil
#print axioms IFC.Lib.indist_list_cons
#print axioms IFC.Lib.indist_list_length
#print axioms IFC.Lib.indist_list_refl
#print axioms IFC.Lib.indist_list_symm
#print axioms IFC.Lib.indist_list_trans
#print axioms IFC.Lib.indist_list_getElem?
#print axioms IFC.Lib.indist_list_nth_error_Z
#print axioms IFC.Lib.indist_list_nth_error_Z_some
#print axioms IFC.Lib.indist_list_set
#print axioms IFC.Lib.indist_list_update_list_Z
-- Lib/Mem.lean
#print axioms IFC.Lib.findRaw_addRaw
#print axioms IFC.Lib.Map.find_add
#print axioms IFC.Lib.get_memframe_eq
#print axioms IFC.Lib.get_memframe_add
#print axioms IFC.Lib.Memory_next_eq
#print axioms IFC.Lib.get_memframe_isSome_iff
#print axioms IFC.Lib.upd_memframe_some
#print axioms IFC.Lib.upd_memframe_isSome
#print axioms IFC.Lib.Memory_alloc_eq
#print axioms IFC.Lib.load_some
#print axioms IFC.Lib.mlab_some
#print axioms IFC.Lib.msize_some
#print axioms IFC.Lib.store_some
#print axioms IFC.Lib.alloc_some
-- Lib/Indist.lean
#print axioms IFC.Lib.indist_atom_iff
#print axioms IFC.Lib.indist_atom_refl
#print axioms IFC.Lib.indist_atom_symm
#print axioms IFC.Lib.indist_atom_trans
#print axioms IFC.Lib.indist_atom_of_high
#print axioms IFC.Lib.indist_atom_same_label
#print axioms IFC.Lib.indist_frame_iff
#print axioms IFC.Lib.indist_frame_refl
#print axioms IFC.Lib.indist_frame_symm
#print axioms IFC.Lib.indist_frame_trans
#print axioms IFC.Lib.indist_option_symm
#print axioms IFC.Lib.indist_option_trans
#print axioms IFC.Lib.indist_option_refl
#print axioms IFC.Lib.indist_option_some_some
#print axioms IFC.Lib.mem_blocks_stamped_below
#print axioms IFC.Lib.indistMemAsym_iff
#print axioms IFC.Lib.indist_mem_iff
#print axioms IFC.Lib.MemIndist.refl
#print axioms IFC.Lib.MemIndist.symm
#print axioms IFC.Lib.MemIndist.trans
#print axioms IFC.Lib.MemIndist.frames
#print axioms IFC.Lib.MemIndist.next_eq
#print axioms IFC.Lib.indist_stackFrame_iff
#print axioms IFC.Lib.indist_stackFrame_refl
#print axioms IFC.Lib.indist_stackFrame_symm
#print axioms IFC.Lib.cropTop_nil
#print axioms IFC.Lib.cropTop_cons
#print axioms IFC.Lib.sfLow_eq_of_indist
#print axioms IFC.Lib.indist_cropTop
#print axioms IFC.Lib.indist_stack_iff
#print axioms IFC.Lib.indist_stackFrames_refl
#print axioms IFC.Lib.indist_St
#print axioms IFC.Lib.indist_St_low
#print axioms IFC.Lib.indist_St_high
-- Lib/Reach.lean
#print axioms IFC.Lib.sfRegs_SF
#print axioms IFC.Lib.sfLow_SF
#print axioms IFC.Lib.mem_nub_by_aux
#print axioms IFC.Lib.length_nub_by_aux
#print axioms IFC.Lib.ptrTo_iff
#print axioms IFC.Lib.mem_get_mframes_from_atoms
#print axioms IFC.Lib.length_get_mframes_from_atoms
#print axioms IFC.Lib.mem_newCands
#print axioms IFC.Lib.mem_get_root_set_stack
#print axioms IFC.Lib.mem_get_root_set
#print axioms IFC.Lib.reachable_from_root_set_sound
#print axioms IFC.Lib.reach_of_mem_reachable
#print axioms IFC.Lib.auFrames_le_sum
#print axioms IFC.Lib.au_le_sum
#print axioms IFC.Lib.mem_atoms_eq
#print axioms IFC.Lib.au_le_mem_atoms
#print axioms IFC.Lib.auFrames_mono
#print axioms IFC.Lib.au_mono
#print axioms IFC.Lib.auFrames_visit
#print axioms IFC.Lib.au_visit
#print axioms IFC.Lib.reachable_from_root_set_complete
#print axioms IFC.Lib.mem_reachable_of_reach
#print axioms IFC.Lib.mem_reachable_iff
#print axioms IFC.Lib.well_formed_iff
-- Lib/Step.lean
#print axioms IFC.Lib.step_of_fstep
-- Lib/WF.lean
#print axioms IFC.Lib.reach_induction
#print axioms IFC.Lib.Reach.induct'
#print axioms IFC.Lib.reach_root_reg
#print axioms IFC.Lib.reach_root_stack
#print axioms IFC.Lib.mem_of_registerContent
#print axioms IFC.Lib.mem_of_registerUpdate
#print axioms IFC.Lib.not_ptrTo_int
#print axioms IFC.Lib.not_ptrTo_lab
#print axioms IFC.Lib.ptrTo_inv
#print axioms IFC.Lib.ptrTo_relabel
#print axioms IFC.Lib.ptrTo_label
#print axioms IFC.Lib.eval_binop_not_ptr
#print axioms IFC.Lib.WF.of_reach
#print axioms IFC.Lib.reach_regs_step
#print axioms IFC.Lib.reach_update_step
#print axioms IFC.Lib.reach_pc_step
#print axioms IFC.Lib.Step.wf
-- Lib/MemIndist.lean
#print axioms IFC.Lib.indist_list_set_self
#print axioms IFC.Lib.store_indist_self
#print axioms IFC.Lib.store_indist_same
#print axioms IFC.Lib.alloc_indist_self
#print axioms IFC.Lib.alloc_indist_same
-- Lib/Steps/Common.lean
#print axioms IFC.Lib.reg_indist
#print axioms IFC.Lib.regs_update_indist
#print axioms IFC.Lib.wf_reg_ptr
#print axioms IFC.Lib.mlab_frame
#print axioms IFC.Lib.load_frame
#print axioms IFC.Lib.indist_intro
#print axioms IFC.Lib.indist_intro_high
#print axioms IFC.Lib.flows_false_of_join_left
#print axioms IFC.Lib.flows_false_of_join_right
#print axioms IFC.Lib.Step.pc_mono
-- Lib/Steps/Low.lean
#print axioms IFC.Lib.ssni_low
-- Lib/Steps/High.lean
#print axioms IFC.Lib.cropTop_cons_high
#print axioms IFC.Lib.cropTop_cons_low
#print axioms IFC.Lib.ssni_high_stay
#print axioms IFC.Lib.ssni_high_ret
-- Lib/SSNI.lean
#print axioms IFC.Lib.ssni_smart_correct
-- Lib/Refine.lean
#print axioms IFC.Lib.RuleRefines.refl
#print axioms IFC.Lib.run_tmr_refines
#print axioms IFC.Lib.run_tmr_refine
#print axioms IFC.Lib.fstep_refine
#print axioms IFC.Lib.propSSNI_smart_refine
#print axioms IFC.Lib.ssni_smart_of_refines
-- Lib/Mutants.lean
#print axioms IFC.Lib.table_OpBRet_8_refines
#print axioms IFC.Lib.table_OpBRet_9_refines
#print axioms IFC.Lib.table_OpWrite_8_refines
#print axioms IFC.Lib.table_OpWrite_9_refines
#print axioms IFC.Lib.ssni_smart_OpBRet_8
#print axioms IFC.Lib.ssni_smart_OpBRet_9
#print axioms IFC.Lib.ssni_smart_OpWrite_8
#print axioms IFC.Lib.ssni_smart_OpWrite_9
-- Lib/Summary.lean
#print axioms IFC.Lib.ssni_smart_correct_spec
#print axioms IFC.Lib.prop_SSNI_smart_nop
