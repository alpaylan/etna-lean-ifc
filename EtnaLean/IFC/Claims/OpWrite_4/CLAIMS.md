# IFC/OpWrite_4 claims

b: st1 is at an observable PC (pc ⊑ lab) on `Write r1 r2`; r1 holds a pointer p with an observable
label lp (lp ⊑ lab); the slot at p is visible (block stamp ⊑ lab, frame label lf ⊑ lab, old atom
label lOld ⊑ lab) and the write context pc ⊔ lp flows to lOld (no sensitive upgrade); r2 holds
different values in st1 and st2 (so, by indistinguishability, its label is secret).

The mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_4.lean`): `Write`'s side
condition `LE (JOIN (JOIN LabPC Lab1) Lab3) (JOIN Lab2 Lab4)` (pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld) becomes
`LE (JOIN LabPC Lab1) (JOIN Lab2 Lab4)` (pc ⊔ lp ⊑ lf ⊔ lOld). The written value's label lv is
dropped from the check. The result label (`Lab4` = lOld) and the PC label are the same in both
tables. OUTCOME.md says the bug "drops the written value's own label" from the stored atom. In
fact both tables store the atom with label lOld; the base table rejects the write when lv ⋢ lf ⊔
lOld, and the bug does not.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`: `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | Under indist, st2 has the same instruction, pointer, frame label and old atom. Both buggy steps pass pc ⊔ lp ⊑ lOld ⊑ lf ⊔ lOld and store v1 @ lOld and v2 @ lOld (v1 ≠ v2) in the same observable slot, so the results are distinguishable. |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (the claim form) | from `IFC.Lib.ssni_smart_correct`, with `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself: `[Write 0 1]` at PC 0 @ L, r0 = Ptr (0,L) 0 @ L, r1 = Vint 0 @ H, memory {L ↦ [Fr L [Vint 0 @ L]]}, empty stack. The bug steps (stores Vint 0 @ L); the base step is stuck (H ⋢ L). b is false because the r1 values are equal. |
| FS quantified | exact footprint, pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inGap x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | ¬r = `inGap x = writeGap st1 ∨ writeGap st2`. `writeGap st` holds when the instruction at the PC is `Write r1 r2`, r1 = Vptr p @ lp, r2 = _ @ lv, `load`/`mlab` at p give lOld / lf, pc ⊔ lp ⊑ lf ⊔ lOld, and pc ⊔ lp ⊔ lv ⋢ lf ⊔ lOld. In the footprint the base step is stuck and the buggy one steps (`fstep_of_writeGap`); everywhere else the steps are equal (`fstep_eq_of_not_writeGap`). Factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so ¬P ⊆ ¬r (`notP_inGap`, with FC). **b ⊆ ¬r** on valid inputs (`member_inGap`, via b ⊆ ¬P ⊆ ¬r). Also ¬r ⊄ b, and ¬r ∖ b contains both kinds of input. Predicate incompleteness: `gap_incomplete`, wInc = observer M2, PC @ M2, frame label M2, lOld = L, r1 = Vint 1 @ H vs Vint 0 @ H. Valid, b false (pc ⊔ lp = M2 ⋢ lOld = L), in the footprint, ¬P. This is OUTCOME's "allowed only through the frame label" class. Collateral change: `gap_collateral`, wFS is valid, b false, in the footprint, and P holds (both runs store the same value). |

effort: BS 127 lines (`BS.lean`, 96 code lines) plus the shared `Common.lean` (133 lines, 101 code
lines: the step pair Sb/Sf, the two `Write` rules, `fstep_write`, `store_exists`, two lookup
lemmas; `fstep_write_inv` and `run_tmr_Sf_write` there are used only by FS). FS + quantification:
196 lines (`FS.lean`, 150 code lines) plus the same `Common.lean`, plus about 30 lines in
`Claims.lean` (witnesses and wrappers). BS/FS use Lib correctness? No for BS and for the
exact footprint (`Sb_eq_Sf_iff`, `fs_footprint_eq/ne`). Those use only basic lemmas: the lattice
(`flows_trans`, `flows_join_left/right`), `indist_St_low`, `indist_atom_iff`, `indist_frame_iff`,
`MemIndist.frames`, `indist_list_nth_error_Z(_some)` and `nth_error_Z`/`update_list_Z` lemmas,
`get_memframe_eq`, `upd_memframe_some`, `load_some`, `mlab_some`. `Refine`, `Step.wf` and
`Steps/` are not used. Only the corollaries `notP_inGap` / `member_inGap` (¬P ⊆ ¬r, b ⊆ ¬r) use
`ssni_smart_correct`, through FC. FC itself is the Lib theorem.

axioms:
```
'IFC.Claims.OpWrite_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.notP_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.member_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_4.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- `simp` would not reduce the rule evaluation: `mk_eval_var` indexes the label vector with
  `vs[k]'(by omega)`, and `#v[..][k]` did not simplify. `run_tmr_Sb_write` / `run_tmr_Sf_write`
  state the rule as an `if` on the side condition, proved with `show` (definitional unfolding) and
  `cases` on the condition.
- Showing that the store succeeds: `store_exists` rebuilds `update_list_Z` / `upd_memframe` from
  the `load` lookup.
- Transporting `member`'s facts from st1 to st2 through indist: pointer register, frame and old
  atom (`indist_list_nth_some`, `memIndist_frame_some`).
- For FS, the exact iff needs inversion of a `Write` step (`fstep_write_inv`) in both directions.
  For every other opcode the step is equal under both tables by `rfl` once the instruction match
  is reduced (`fstep_nonwrite`).
- OUTCOME anticipated `get_blocks` / `indist_list` zip reasoning. `Lib.indist_St_low` and
  `MemIndist` (pointwise on observable blocks) remove it: the contradiction is the single slot
  after both stores.
