# IFC/OpWrite_6 claims

b: st1's instruction is an enabled `Write r1 r2`: r1 holds a pointer to an existing slot, and the
label lv of r2 flows to the slot's old label lOld. In addition, one of two cases holds:
(a) st1's PC is visible at the observer, st2's `Write` is enabled too, the two states write through
different pointers, and at least one of the two target slots is visible (block stamp, frame label
and old atom label all ⊑ lab) and holds a value different from the one being written; or
(b) st1's PC is secret, and its target slot is visible and holds a value different from the one
being written.

The mutation, checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_6.lean`: `Write`'s side
condition `LE (JOIN (JOIN LabPC Lab1) Lab3) (JOIN Lab2 Lab4)` (pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld) becomes
`LE Lab3 Lab4` (lv ⊑ lOld). Both tables give the stored atom the result label `Lab4` (lOld) and
leave the PC label unchanged. Neither side condition implies the other.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`: `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | In both cases the buggy step stores `v @ lOld` at the pointer (`step_Sb_write`). (b): the PC stays secret, so P compares `st1` with its own result. The visible slot changed from w to v ≠ w, so `MemIndist` fails (`slots_differ`). (a): the PC is visible, so P compares the two results. Indist of the inputs gives the visible slot the same old atom w @ lOld in the other state. The other run stores through a different pointer, so it leaves that slot alone (`store_other_slot`). The results then differ there (`other_run_conflict`; the o2 case is the same argument with `MemIndist.symm`). |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (the claim form) | from `IFC.Lib.ssni_smart_correct`, using `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself. The instruction is `[Write 0 1]` at PC 0 @ L, with r0 = Ptr (0,L) 0 @ L, r1 = Vint 0 @ H, memory {L ↦ [Fr H [Vint 0 @ L]]} and an empty stack. The base step stores, because H ⊑ H ⊔ L through the frame label. The buggy step is stuck (H ⋢ L). b is false because the write is not enabled for b (lv ⋢ lOld). |
| FS quantified | exact footprint, pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inGap x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | ¬r is `inGap x = writeGap st1 ∨ writeGap st2`. `writeGap st` holds when the instruction at the PC is `Write r1 r2`, r1 = Vptr p @ lp, r2 = _ @ lv, `load`/`mlab` at p give lOld / lf, and `flows lv lOld ≠ flows (pc ⊔ lp ⊔ lv) (lf ⊔ lOld)`. In the footprint one table steps and the other is stuck; this happens in both directions. Outside it, both are stuck or both store `v @ lOld` with the same PC (`fstep_eq_iff`). Factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so ¬P ⊆ ¬r (`notP_inGap`, with FC). **b ⊆ ¬r** on valid inputs (`member_inGap`, via b ⊆ ¬P ⊆ ¬r). ¬r ⊄ b, and ¬r ∖ b contains both kinds of input. Predicate incompleteness: `gap_incomplete`. wInc: observer L, one state against itself, PC 0 @ H. r0 points to the slot (0,M1) 0, which has frame label M1 and holds Vint 0 @ M1. r1 = Vptr (Ptr (0,H) 0) @ L. The stack is one frame returning to 0 @ M1 whose saved registers point to (0,M1) @ M1. The buggy write (L ⊑ M1) makes block (0,H) reachable at M1, so `well_formed` fails and P fails. The slot is invisible at L, so b is false. This is OUTCOME's predicted well-formedness miss. Collateral change: `gap_collateral`. wFS is valid, b is false, it is in the footprint, and P holds, because the buggy step is stuck and P discards the input (`none`). |

effort: BS 170 lines (`BS.lean`, about 130 code lines). It also uses the shared `Common.lean` (136
lines, about 100 code lines: Sb/Sf, the two `Write` rules, `fstep_write`, `store_exists`,
`store_other_slot`, two lookup lemmas; FS alone uses `fstep_write_stuck` there). FS +
quantification: 150 lines (`FS.lean`, about 105 code lines), plus the same `Common.lean` and about
40 lines in `Claims.lean` (witnesses and wrappers).

BS/FS use Lib correctness? No for BS and no for the exact footprint (`Sb_eq_Sf_iff`,
`fs_footprint_eq/ne`). These use only basic lemmas: `indist_St`, `indist_St_low`,
`indist_atom_iff`, `indist_frame_iff`, `MemIndist.frames`, `MemIndist.symm`,
`indist_list_nth_error_Z(_some)`, `nth_error_Z`/`update_list_Z` lemmas, `get_memframe_eq`,
`upd_memframe_some`, `store_some`, `load_some`, `mlab_some`. The lattice lemmas, `Refine`,
`Step.wf` and `Steps/` are not used. Only the corollaries `notP_inGap` / `member_inGap` (¬P ⊆ ¬r,
b ⊆ ¬r) use `ssni_smart_correct`, through FC. FC itself is the Lib theorem.

axioms:
```
'IFC.Claims.OpWrite_6.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.notP_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.member_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_6.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- BS case (a) needs the slot that one run writes to be unchanged in the other run, whose store goes
  through a different pointer. If the pointers are in the same frame, this needs `store_some` and
  `nth_error_Z_update` at a different address. `store_other_slot` covers both the same-frame and
  the different-frame case.
- Transporting the old atom from one state to the other through `MemIndist` uses
  `memIndist_frame_some` and `indist_list_nth_some`. One lemma (`other_run_conflict`) covers both
  disjuncts of (a), with the roles swapped via `MemIndist.symm`.
- For FS, the side conditions are incomparable, so the footprint is a disagreement (`!=`) of the
  two conditions, not a one-way gap. `fstep_write_if` turns a `Write` step with an existing slot
  into `if c then some … else none`, after which the exact iff is a four-way `cases`.
- Unfolding the rule (`#v[..][k]` indexing) is done as in OpWrite_4, by definitional `show` in
  `run_tmr_Sb_write` / `run_tmr_Sf_write`.
- OUTCOME anticipated `get_blocks` / `indist_list` zip reasoning. `Lib.indist_St(_low)` and
  `MemIndist` (pointwise on blocks with an observable stamp) remove it.
