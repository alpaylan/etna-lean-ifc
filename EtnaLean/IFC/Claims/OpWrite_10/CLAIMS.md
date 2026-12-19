# IFC/OpWrite_10 claims

b: the current instruction is `Write r1 r2`, `r1` holds a pointer to an existing cell, the write's
side condition holds (pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld), and the target cell is visible to the observer
(frame stamp ⊑ lab and frame label lf ⊑ lab). On top of that, either (a) the first state's PC is
not observable, or (b) the PC is observable, the second state's write is enabled too, at least one
of the two targets is observable, and the two states write to different pointers or write
different values.

The mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_10.lean`): `Write`'s
result label `Lab4` (the overwritten atom's label lOld) becomes `BOT` (= `L`). The side condition
and the PC label (`LabPC`) are the same in both tables. So on an enabled `Write` the bug stores
`v @ L` and the base stores `v @ lOld`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`: `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | (a) High PC: the side condition with lf ⊑ lab forces lOld ≠ L (`old_ne_L`), so the step relabels an observable slot from lOld to L and `indist lab st1 st1'` fails (`not_memIndist_high`). (b) Low PC: indist gives the same instruction and related registers; both buggy steps succeed. In the observable target slot, the results hold two different values labelled L (same pointer), or `v @ L` against the other run's unchanged old atom labelled lOld. In the second case the pointers differ, so lp is high, so lOld ≠ L by `old_ne_L` (`not_memIndist_low`, used once per orientation through `MemIndist.symm`). |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (the claim form) | from `IFC.Lib.ssni_smart_correct`, with `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself, one register: `[Write 0 0]` at PC 0 @ L, r0 = Ptr (0,L) 0 @ L, memory {L ↦ [Fr H [Vint 0 @ H]]}, empty stack. Both tables step. The bug stores the pointer @ L and the base stores it @ H. b is false because the frame label H is not observable. |
| FS quantified | exact footprint, pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inFootprint x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | ¬r = `inFootprint x = writeRelabels st1 ∨ writeRelabels st2`. `writeRelabels st` holds when `writeOperands st = some w` (from `Pred.lean`: `Write r1 r2` at the PC, r1 = Vptr p @ lp, r2 = v @ lv, `load`/`mlab` at p give lOld / lf), `writeEnabled st w` holds (b's own side condition), and lOld ≠ L. In the footprint both steps succeed and store `v @ L` against `v @ lOld` at p, so they differ. Everywhere else the steps are equal (`fstep_eq_iff`). Factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so ¬P ⊆ ¬r (`notP_inFootprint`, with FC). **b ⊆ ¬r** on valid inputs (`member_inFootprint`, via b ⊆ ¬P ⊆ ¬r). ¬r ⊄ b, and ¬r ∖ b contains both kinds of input. Predicate incompleteness: `gap_incomplete`. wInc = observer L, one state against itself, `[Write 0 1]` at PC 0 @ L, r0 = Ptr (0,L) 0 @ L, r1 = Ptr (0,H) 0 @ H, memory {L ↦ [Fr L [Vint 0 @ H]]}. It is valid and b is false (same pointer and value in both runs). It is in the footprint, and ¬P holds: the bug stores the H-stamped pointer at L into the observable frame, so the result is not `well_formed`. This is OUTCOME's predicted gap, which does not occur in the checker population because there every stamp is L. Collateral change: `gap_collateral`. wFS is valid, b is false, it is in the footprint, and P holds (the written frame is not observable). |

effort: BS 168 lines (`BS.lean`, 132 code lines). It also uses the shared `Common.lean` (266
lines, 205 code lines), which holds the step pair Sb/Sf, the two `Write` rules, `fstep_write`,
`fstep_of_writeOperands`, `step_Sb`, `writeOperands_some`, `store_exists`/`store_of_load`,
`load_store(_same)`. About 45 code lines of `Common.lean` are BS-only (`writeCond_old_L`,
`load_store_other`, `mlab_store`, `memIndist_load`) and about 45 are FS-only (`run_tmr_Sf_write`,
`fstep_write_none`, `fstep_write_inv`, `writeOperands_eq`, `step_Sf`). FS + quantification takes
127 lines (`FS.lean`, 85 code lines), plus `Common.lean`, plus 42 code lines in
`Claims.lean` (witnesses and wrappers). BS/FS use Lib correctness? No for BS and for the exact
footprint (`Sb_eq_Sf_iff`, `fs_footprint_eq/ne`). Those use only basic lemmas: the lattice
(`flows_trans`, `flows_of_join_left/right`, `join_bot_right`, `flows_L`), `indist_St`,
`indist_St_low`, `indist_atom_iff`, `indist_frame_iff`, `MemIndist.symm`,
`indist_list_nth_error_Z(_some)`, `nth_error_Z_update`, `update_list_Z_eq`, `nth_error_Z_some_iff`,
`get_memframe_eq`, `store_some`, `load_some`, `mlab_some`. `Refine`, `Step.wf` and `Steps/` are not
used. Only the corollaries `notP_inFootprint` / `member_inFootprint` (¬P ⊆ ¬r, b ⊆ ¬r) use
`ssni_smart_correct`, through FC. FC itself is the Lib theorem.

axioms:
```
'IFC.Claims.OpWrite_10.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.notP_inFootprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.member_inFootprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_10.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- OUTCOME expected trouble with `blocks_stamped_below` and with first-match `Map.find`/`Map.add`.
  `MemIndist` (pointwise on observable blocks, `Lib/Indist.lean`) and `store_some` /
  `nth_error_Z_update` avoid both. The memory reasoning reduces to `load` after `store`, at the
  same pointer and at a different one (`load_store`), plus one transfer lemma, `memIndist_load`
  (an observable slot in one memory has an indistinguishable slot in the other).
- Case (b') (different pointers): the other run's old atom at the observable target comes from
  the original `MemIndist`, and `load_store_other` shows the other store does not touch it. lOld ≠ L
  comes from the pointer label being high: if lp were low, register indistinguishability would
  make the pointers equal.
- `rcases` on b's Boolean conjunctions: `is_low && match …` nests as `low ∧ ((en1 ∧ en2) ∧ obs) ∧
  diff`, not left-associated all the way. A wrong pattern makes `rcases` try `cases` on the `flows`
  equation.
- `L` in theorem statements has to be written `.L` / `Label.L`. A bare `L` is silently
  auto-bound as a variable.
