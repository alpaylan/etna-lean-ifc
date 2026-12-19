# IFC/OpWrite_1 claims

b: the instruction at st1's PC is `Write r1 r2`, and the write lands in a memory slot that is fully
observable (stamp, frame label, and the label of the atom stored there all flow to `lab`), where
the observer can see the new value differ. There are three cases: (1) `lowPcSamePtr`: observable
PC, r1 holds the same pointer in both runs, the slot is observable in both runs, and r2 holds
different values; (2) `lowPcDiffPtr`: observable PC, r1 holds different pointers p1 ≠ p2, both
slots exist, and run 1's value differs from what run 2 holds in the observable slot p1, or the
same with the runs swapped at p2; (3) `highPcLowSlot`: st1's PC is not observable, and r2's value
differs from the value in the observable slot r1 points to.

The mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_1.lean`): `Write`'s side
condition `LE (JOIN (JOIN LabPC Lab1) Lab3) (JOIN Lab2 Lab4)` (pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld) becomes
`TRUE`. The result label (`Lab4` = lOld) and the PC label (`LabPC`) are the same in both tables.
So the base table rejects the write when pc ⊔ lp ⊔ lv ⋢ lf ⊔ lOld, and the bug never rejects it.
The bug never changes the result of a step that the base table allows.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`: `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | Each case of b gives an observable slot (stamp, frame label and one atom label observable) where the two memories SSNI compares hold atoms with different values: after both buggy steps (cases 1 and 2), or before and after the single high step (case 3). So the memories are not `MemIndist` (`not_memIndist`), and SSNI answers `some false` (`low_false` / `high_false`). The buggy step always succeeds once the operands and slot exist (`step_Sb`). In case 2, `load_store` shows that run 2's store at p2 ≠ p1 leaves p1 unchanged. Validity is used only to enter SSNI's main branch. Indistinguishability of the inputs is never needed. |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (the claim form) | from `IFC.Lib.ssni_smart_correct`, with `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself: `[Write 0 1]` at PC 0 @ L, r0 = Ptr (0,L) 0 @ L, r1 = Vint 0 @ H, memory {L ↦ [Fr L [Vint 0 @ L]]}, empty stack. The bug steps (it stores Vint 0 @ L). The base step is stuck (H ⋢ L). b is false: the r2 values are equal, the pointers are equal, and the PC is low. |
| FS quantified | exact footprint, pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inGap x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | ¬r = `inGap x = writeGap st1 ∨ writeGap st2`. `writeGap st` holds when the instruction at the PC is `Write r1 r2`, r1 = Vptr p @ lp, r2 = _ @ lv, `load`/`mlab` at p give lOld / lf, and pc ⊔ lp ⊔ lv ⋢ lf ⊔ lOld. In the footprint the base step is stuck and the buggy one steps (`fstep_of_writeGap`). Everywhere else the steps are equal (`fstep_eq_of_not_writeGap`). Factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so ¬P ⊆ ¬r (`notP_inGap`, with FC). **b ⊆ ¬r** on valid inputs (`member_inGap`, via b ⊆ ¬P ⊆ ¬r). ¬r ⊄ b, and ¬r ∖ b contains both kinds of input. Predicate incompleteness: `gap_incomplete`. wInc is wFS with r1 = Vptr (Ptr (0,H) 0) @ H. It is valid, b is false, and it is in the footprint with ¬P. The two results are equal, hence indistinguishable, but the observable slot now holds Ptr (0,H) 0 @ L, so the frame (0,H) is reachable at L and `well_formed` fails. OUTCOME predicted this "well-formedness-only" miss (its population has only L stamps). Collateral change: `gap_collateral`. wFS is valid, b is false, it is in the footprint, and P holds (both runs store the same value). |

effort: BS 250 lines (`BS.lean`, 198 code lines) plus the shared `Common.lean` (148 lines, 111 code
lines: the step pair Sb/Sf, the two `Write` rules, `fstep_write`, `store_exists`/`store_of_load`,
`load_store`, `mlab_store`; `run_tmr_Sf_write` and `fstep_write_inv` there are used only by FS).
FS + quantification: 176 lines (`FS.lean`, 132 code lines) plus the same `Common.lean`, plus about
40 lines in `Claims.lean` (witnesses and wrappers). Does BS or FS use Lib correctness? No for BS and
no for the exact footprint (`Sb_eq_Sf_iff`, `fs_footprint_eq/ne`). Those use only basic lemmas:
`indist_atom_iff`, `indist_frame_iff`, `indist_mem_iff`, `MemIndist.frames`, `MemIndist.symm`
(`Lib/Indist.lean`), `load_some`, `mlab_some`, `store_some`, `get_memframe_eq` (`Lib/Mem.lean`),
`nth_error_Z_update`, `nth_error_Z_some_iff`, `update_list_Z_eq`, `indist_list_nth_error_Z_some`
(`Lib/Lists.lean`). BS also needs no lattice lemma, because the bug has no side condition. `Refine`,
`Step.wf`, `Steps/` and `well_formed_iff` are not used. Only the corollaries `notP_inGap` /
`member_inGap` (¬P ⊆ ¬r, b ⊆ ¬r) use `ssni_smart_correct`, through FC. FC itself is the Lib theorem.

axioms:
```
'IFC.Claims.OpWrite_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.notP_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.member_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_1.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Not much, once the right invariant was chosen. A single observable slot with different values
  in the two compared memories refutes `indist` through `indist_mem` alone
  (`memIndist_of_indist`, `not_memIndist`). So none of b's cases needs to transport facts from
  st1 to st2 through the input's indistinguishability, and none needs to reason about stacks,
  registers or `well_formed`.
- Case 2 needs the non-written slot to be unchanged after a store (`load_store`: if the frames
  differ, `store_some`'s frame update leaves the frame; if the frame is the same and the offset
  differs, `nth_error_Z_update`). OUTCOME's worry about negative indices does not come up:
  `nth_error_Z_update` handles them.
- `simp` would not reduce the `if` in `lowSlotValue` with `split`. A `cases` on the Boolean
  condition fixed it. The rule evaluation (`run_tmr`) of the `TRUE` rule is `rfl`. The base
  rule's evaluation is stated as an `if` and proved by `show` and `cases`, as in OpWrite_4.
- The FS footprint proof reuses OpWrite_4's inversion of a `Write` step (`fstep_write_inv`).
  Every non-`Write` opcode is equal under both tables by `rfl` (`fstep_nonwrite`).
