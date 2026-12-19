# IFC/OpWrite_11 claims

b: st1's PC is not observable at the observer label (pc ⋢ lab). Both st1 and st2 are at an enabled
`Write r1 r2`: r1 holds a pointer atom (label lp) to a loadable cell (old label lv') in a frame
labelled lf, r2 holds an atom (label lv), and pc ⊔ lp ⊔ lv ⊑ lf ⊔ lv'. The two states also differ
in something `indist` only compares while a PC is observable: their instruction addresses differ,
or their registers are not `indist_list`-indistinguishable at lab, or their stacks are not
`indist_stack`-indistinguishable at lab.

The mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_11.lean`): `Write`'s
result PC label changes from `LabPC` to `BOT` (= `L`). The side condition and the stored label
`Lab4` are the same in both tables (`run_tmr_write`: the buggy rule is the base rule with its PC
component replaced by `L`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`: `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | Both buggy steps succeed: `writeEnabled` makes the base step succeed (`fstep_Sf_write_some`, with the store succeeding by `store_of_load`), and the buggy step is that step with its PC label set to `L` (`fstep_write_lower`). The step keeps imem, stack and registers, with PC `j+1 @ L` (`fstep_Sb_write_enabled`). st1 is high and both results are low, so SSNI_smart compares the results with the low case of `indist`: PC equality ∧ `indist_stack` ∧ `indist_list` on the registers. `hiddenPartsDiffer` falsifies one of these (`indist_lowered_false`; `j1 ≠ j2` gives `j1+1 ≠ j2+1`). No memory or well-formedness reasoning is needed. |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (the claim form) | from `IFC.Lib.ssni_smart_correct`, with `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself: `[Write 0 0]` at PC `0 @ H`, one register r0 = `Ptr (0,L) 0 @ L`, memory {L ↦ [Fr H [Vint 0 @ H]]}, empty stack. The write is enabled (H ⊑ H). The buggy step goes to PC `1 @ L`, the base one to `1 @ H`. b is false because the two states are equal (`hiddenPartsDiffer` fails). |
| FS quantified | exact footprint, a pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inFootprint x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | ¬r = `inFootprint x = lowersPc st1 ∨ lowersPc st2`, where `lowersPc st = writeEnabled st ∧ pc_lab ≠ L`. This reuses Pred's `writeEnabled`: the instruction at the PC, the operand registers, the slot lookups, and the shared side condition. In the footprint both steps succeed and differ only in the PC label. Elsewhere they are equal (`fstep_eq_iff`). **b ⊆ ¬r** (`member_inFootprint`) holds directly, with no correctness theorem: st1 is at an enabled `Write` and its PC is hidden, so the PC label is not L. Factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so ¬P ⊆ ¬r (`notP_inFootprint`, using FC). ¬r ⊄ b, and ¬r ∖ b contains both kinds of input. Predicate incompleteness: `gap_incomplete`. Its witness wInc is wFS with a second register `Ptr (0,H) 0 @ L`. Lowering the PC to L makes the registers roots at L, so the block stamped H is reachable at L and `well_formed st1'` fails. wInc is valid, b is false, it is in the footprint, and ¬P holds. This is the well-formedness gap that OUTCOME.md predicted for stamps other than L. Collateral change: `gap_collateral`. wFS is valid, b is false, it is in the footprint, and P holds (`some true`). |

effort: BS 70 lines (`BS.lean`, 47 code lines) plus the shared `Step.lean` (166 lines, 126 code
lines). Of `Step.lean`, BS uses everything except `fstep_nonwrite`: `run_tmr_write`,
`run_tmr_Sf_write`, `fstep_write_lower`, `store_of_load`, `fstep_Sf_write_some`,
`fstep_Sf_write_inv`. FS + quantification: 94 lines (`FS.lean`, 57 code lines) plus the same
`Step.lean`, plus about 50 lines in `Claims.lean` (witnesses and wrappers). Do BS/FS use Lib
correctness? No for BS, for the exact footprint (`Sb_eq_Sf_iff`, `fs_footprint_eq/ne`) and for
`member_inFootprint`. They use only basic lemmas: `flows_L` (lattice), `load_some`,
`get_memframe_eq`, `nth_error_Z_some_iff` and `update_list_Z_eq` (`Lib/Mem.lean`,
`Lib/Lists.lean`). `Refine`, `Step.wf`, `Steps/` and `well_formed_iff` are not used. Only the
corollary `notP_inFootprint` (¬P ⊆ ¬r) uses `ssni_smart_correct`, through FC. FC itself is the Lib
theorem.

axioms:
```
'IFC.Claims.OpWrite_11.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.member_inFootprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.notP_inFootprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_11.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Very little, because the mutation changes only the result PC label. `run_tmr_write` relates
  the two rules for an arbitrary label vector: unfold `apply_rule` and split on the shared side
  condition. `fstep_write_lower` then shows that a buggy `Write` step is
  `Option.map lowerPc` of the base step. This avoids reducing `#v[..][k]` at all, apart from one
  `show` for the base rule (`run_tmr_Sf_write`).
- The one real obligation was OUTCOME's point (1): the step is `some` when `writeEnabled`
  holds. A store into a slot that `load` finds succeeds (`store_of_load`). This needs the
  `update_list_Z` / `upd_memframe` reconstruction from the `get_memframe` lookup.
- `simp [..., eq_comm]` loops (max recursion) when it closes the PC-label comparison. It was
  replaced by `cases LPC <;> decide`.
