# IFC/OpWrite_5 claims

b: the instruction is an enabled `Write r1 r2` (r1 holds a pointer p whose slot exists, r2 holds
`v @ lv`, and the buggy side condition lv ⊑ lf holds, where lf is the label of p's frame). It
writes into an observable slot: the frame's stamp, lf and the label of the slot's current atom
all flow to the observer, and v differs from the slot's current value. In addition, either
(B) st1's PC is not observable, or (A) it is observable, both states' Writes are enabled, they
write through different pointers, and at least one of them changes an observable slot.

The mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_5.lean`): `Write`'s
side condition `LE (JOIN (JOIN LabPC Lab1) Lab3) (JOIN Lab2 Lab4)` (pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld)
becomes `LE Lab3 Lab2` (lv ⊑ lf). The result label (`Lab4` = lOld) and the PC label (`LabPC`)
are the same in both tables. So the two side conditions are incomparable, and neither table
refines the other.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`; `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | The buggy step at an enabled target stores `v @ lOld` and keeps the PC label (`target_step`). (B) High PC: the step stays high, and its memory differs from st1's at the observable slot, so `indist lab st1 st1'` is false (`leak_self`). (A) Low PC: the state that changes an observable slot rewrites it. The other state's copy of that slot holds the same old atom (`memIndist_cell`), and that state's store through a different pointer leaves it unchanged (`store_other`, which covers same frame with a different offset). So the results are distinguishable (`leak_other`; the st2 case uses `MemIndist.symm`). |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (the claim form) | from `IFC.Lib.ssni_smart_correct`, using `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself: `[Write 0 1]` at PC 0 @ L, r0 = Ptr (0,L) 0 @ H, r1 = Vint 0 @ L, memory {L ↦ [Fr L [Vint 0 @ L]]}, empty stack. The bug steps (L ⊑ L). The base step is stuck (pc ⊔ lp ⊔ lv = H ⋢ L). b is false because the PC is low and both states use the same pointer. |
| FS quantified | exact footprint, pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inGap x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | ¬r = `inGap x = writeGap st1 ∨ writeGap st2`. `writeGap st` holds when the instruction at the PC is `Write r1 r2`, r1 = Vptr p @ lp, r2 = _ @ lv, `load`/`mlab` at p give lOld / lf, and `flows lv lf ≠ flows (pc ⊔ lp ⊔ lv) (lf ⊔ lOld)`. The gap is two-sided. In the footprint exactly one of the two steps is stuck (`fstep_ne_of_writeGap`). Everywhere else the steps are equal (`fstep_eq_of_not_writeGap`). Factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so ¬P ⊆ ¬r (`notP_inGap`, with FC). **b ⊆ ¬r** on valid inputs (`member_inGap`, via b ⊆ ¬P ⊆ ¬r). Also ¬r ⊄ b, and ¬r ∖ b contains both kinds of input. Predicate incompleteness: `gap_incomplete` is OUTCOME.md's own well-formedness counterexample (observer M1, PC @ H, the buggy write stores a low pointer to an H-stamped frame into an L-stamped frame labelled M2). It is valid, b is false (M2 ⋢ M1), it is in the footprint, and ¬P holds, all now machine-checked. Collateral change: `gap_collateral` (wFS: the bug steps, the base is stuck, P holds) and `gap_collateral_base` (wBase: lv = H, lf = L, lOld = H; the base steps, the bug is stuck, so SSNI_smart discards and P holds). |

effort: BS 204 lines (`BS.lean`, 159 code lines), plus the shared `Common.lean` (189 lines, 147
code lines). BS uses `run_tmr_Sb_write`, `fstep_write`, `slot_of_load_mlab`, `store_exists`,
`store_cell`, `store_other` and `memIndist_cell` from it. `fstep_write_none`, `fstep_write_inv`
and `run_tmr_Sf_write` are used only by FS. BS also has a 2-line wrapper in `Claims.lean`.
FS + quantification: 186 lines (`FS.lean`, 140 code lines), plus the same `Common.lean`, plus
about 45 lines in `Claims.lean` (four witnesses and wrappers). BS/FS use Lib correctness? No for BS
and no for the exact footprint (`Sb_eq_Sf_iff`, `fs_footprint_eq/ne`). Both use only basic
lemmas: `indist_St`, `indist_St_low`, `indist_atom_iff`, `indist_frame_iff`,
`indist_option_some_some`, `MemIndist.symm` (`Lib/Indist.lean`); `load_some`, `mlab_some`,
`store_some`, `get_memframe_eq`, `upd_memframe` (`Lib/Mem.lean`); and
`indist_list_nth_error_Z`, `nth_error_Z_update`, `nth_error_Z_some_iff`, `update_list_Z_eq`
(`Lib/Lists.lean`). The lattice lemmas, `Refine`, `Step.wf`, `well_formed_iff` and `Steps/`
are not used. Only the corollaries `notP_inGap` / `member_inGap` (¬P ⊆ ¬r, b ⊆ ¬r) use
`ssni_smart_correct`, through FC. FC itself is the Lib theorem.

axioms:
```
'IFC.Claims.OpWrite_5.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.notP_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.member_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_5.gap_collateral_base' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Case (A) of BS needs the other state's copy of the leaked slot to survive that state's own
  store. Two pointers can differ only in the offset, so `store_other` splits on the frame and
  then uses `nth_error_Z_update`. Moving the slot across `MemIndist` was factored into
  `memIndist_cell`: an observable stamp, frame label and atom label give the same atom. This is
  used three times: to move st1's slot to st2, to compare the two results, and in case (B) to
  compare st1 with st1'. Having that one lemma made `leak_self` and `leak_other` short. The st2
  case reuses `leak_other` with the roles swapped (`MemIndist.symm`).
- The buggy rule's condition does not mention the PC label. So `fstep_write`'s `LPC` could not be
  inferred from `run_tmr_Sb_write` and had to be given explicitly (`(LPC := LPC)`).
- The footprint is two-sided because the two side conditions are incomparable. So
  `fstep_ne_of_writeGap` handles both orientations (bug steps / base stuck, and the reverse), and
  `fstep_eq_of_not_writeGap` derives each condition from the other through the equality of the
  two Bools.
- OUTCOME's anticipated `get_blocks` / zip reasoning was not needed: `indist_St` and `MemIndist`
  (pointwise on observable blocks) reduce everything to one slot. OUTCOME's
  well-formedness counterexample is machine-checked here by `decide` (`gap_incomplete`).
