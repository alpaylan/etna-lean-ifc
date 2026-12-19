# IFC/OpWrite_7 claims

b: the instruction at st1's PC is `Write r1 r2`. r1 holds a pointer p to an existing cell, r2 holds
an atom, and the buggy write is enabled (lv ⊑ lf ⊔ lOld). Then one of two cases holds:
(a) st1's PC is not observable at obs, the cell p is observable (block stamp, frame label lf and
old atom label lOld all ⊑ obs), and r2's value differs from the value now at p. This is an
implicit flow.
(b) st1's PC is observable, st2 is also at an enabled `Write` with pointer p2 ≠ p (a secret
pointer), and st1's cell p or st2's cell p2 is observable and gets a new value.

The mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_7.lean`): `Write`'s side
condition `LE (JOIN (JOIN LabPC Lab1) Lab3) (JOIN Lab2 Lab4)` (pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld) becomes
`LE Lab3 (JOIN Lab2 Lab4)` (lv ⊑ lf ⊔ lOld), so the PC label and the pointer label are dropped.
Both tables keep the result label `Lab4` (= lOld) and the PC label.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`: `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | (a) The buggy step keeps the high PC, so SSNI_smart checks `indist st1 st1'`. The two memories differ at the observable cell (`cell_differs`). (b) Under indist at a low PC, the PCs and instruction memories are equal and the memories are `MemIndist`. Both buggy steps succeed. The state that writes a new value into its observable cell holds that value there, and the other state's store at a different pointer leaves its copy of the old value in place (`other_write_distinguishes`, using `load_store`, `mlab_store`, `memIndist_load`). The case where the cell is st2's is the same lemma with the states swapped (`MemIndist.symm`). |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (the claim form) | from `IFC.Lib.ssni_smart_correct`, with `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself. `[Write 0 1]` at PC 0 @ L, r0 = Ptr (0,L) 0 @ H, r1 = Vint 0 @ L, memory {L ↦ [Fr L [Vint 0 @ L]]}, empty stack. The buggy step succeeds (L ⊑ L). The base step is stuck (L ⊔ H ⊔ L = H ⋢ L). b is false because the PC is observable and the pointers are equal. |
| FS quantified | exact footprint, pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inGap x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | ¬r = `inGap x = writeGap st1 ∨ writeGap st2`. `writeGap st` holds when the instruction at the PC is `Write r1 r2`, r1 = Vptr p @ lp, r2 = _ @ lv, `load`/`mlab` at p give lOld / lf, lv ⊑ lf ⊔ lOld, and pc ⊔ lp ⊔ lv ⋢ lf ⊔ lOld. In the footprint the base step is stuck and the buggy one steps (`fstep_of_writeGap`). Everywhere else the steps are equal (`fstep_eq_of_not_writeGap`). Factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so ¬P ⊆ ¬r (`notP_inGap`, with FC). **b ⊆ ¬r** on valid inputs (`member_inGap`, via b ⊆ ¬P ⊆ ¬r). ¬r ⊄ b, and ¬r ∖ b contains both kinds of input. Predicate incompleteness: `gap_incomplete`, wInc = observer H, one state against itself, `Write 0 1` at PC 0 @ H. r0 points to frame (0,M1), labelled M1, holding Vint 0 @ M1. r1 = Vptr (Ptr (0,H) 0) @ L. A stack frame with return address 0 @ M1 roots (0,M1) at level M1. The buggy step (L ⊑ M1) stores the pointer, relabelled M1, into (0,M1), so the H-stamped frame becomes reachable at M1 and the result is not well formed. wInc is valid, b is false (the PC is observable at H and the pointers are equal), it is in the footprint, and ¬P holds. This is the well-formedness miss OUTCOME.md predicted for frames with non-bot stamps. Collateral change: `gap_collateral`, wFS is valid, b is false, it is in the footprint, and P holds (both runs make the same store). |

effort: BS 170 lines (`BS.lean`, including docs: unpacking b, the buggy step, two cell lemmas,
the two-case main proof) plus the shared `Common.lean` (157 lines: Sb/Sf, the two `Write` rules,
`fstep_write`, `store_of_load`, `load_store`, `mlab_store`, `memIndist_load`; `fstep_write_inv`
and `run_tmr_Sf_write` there are used only by FS). FS + quantification: 191 lines (`FS.lean`) plus
the same `Common.lean`, plus about 60 lines in `Claims.lean` (witnesses and wrappers). BS/FS use
Lib correctness? No for BS and for the exact footprint (`Sb_eq_Sf_iff`, `fs_footprint_eq/ne`). They
use only basic lemmas: the lattice (`flows_trans`, `flows_join_right`), `indist_St`,
`indist_St_low`, `indist_atom_iff`, `indist_frame_iff`, `MemIndist` (+ `.symm`),
`indist_list_nth_error_Z`, `nth_error_Z`/`update_list_Z` lemmas, `get_memframe_eq`, `store_some`,
`load_some`, `mlab_some`. `Refine`, `Step.wf` and `Steps/` are not used. Only the corollaries
`notP_inGap` / `member_inGap` (¬P ⊆ ¬r, b ⊆ ¬r) use `ssni_smart_correct`, through FC. FC itself is
the Lib theorem.

axioms:
```
'IFC.Claims.OpWrite_7.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.notP_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.member_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_7.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Case (b) of BS has to compare a cell that one state overwrites and the other does not. The
  clean route is at the level of `load`: `load_store` (a store changes `load` only at the stored
  pointer, the same-block/different-offset and different-block cases at once, via `store_some` and
  `nth_error_Z_update`), `mlab_store`, and `memIndist_load` (indistinguishable memories hold
  indistinguishable atoms at a cell with an observable stamp and frame label). With these, both
  sub-cases are one lemma (`other_write_distinguishes`) used in both directions.
- `split` on `member`'s `if` needs the PC condition rewritten into the hypothesis first
  (`cases hpc : flows pc lab` changes only the goal).
- The buggy rule's condition does not mention the PC label, so `fstep_write` needs the PC
  argument explicitly where Lean cannot infer it.
- OUTCOME anticipated `get_blocks`/`Z_seq` and zip reasoning. `Lib.indist_St`, `MemIndist`
  (pointwise on observable blocks) and `indist_list_nth_error_Z` remove it.
- FS reuses the `Write`-inversion structure of the OpWrite_4 proof (a sibling mutant on the same
  rule), with the side conditions changed.
