# IFC/OpStore_5 claims

Bug: the base rule for `Store` is `≪ LE (JOIN Lab1 LabPC) Lab2 , Lab3 , LabPC ≫`. The mutant gives
the new PC the label `BOT` (`L`) instead of `LabPC`. The side condition and the result label are
unchanged.

b: both states are about to run an enabled `Store`. That means `r1` holds a pointer `Vptr p @ lp`
to an existing slot of a frame labelled `lf`, `r2` holds an atom, and `lp ⊔ pc ⊑ lf`. In addition,
at least one of these holds:
- (A) st1's PC is hidden from the observer, and the two states differ in PC address, stack or
  registers (at `lab`);
- (B) in st1 or in st2, at some label `l` that the state's PC hides, a register holds an
  `l`-observable pointer into a block whose stamp does not flow to `l`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (BS.lean) | `∀ x, Valid x → member x = true → ¬ P x`. Both enabled stores step under the buggy table to PCs labelled `L` (`fstep_Sb_of_storeEnabled`). Those PCs are observable at every level, so both branches of `propSSNI_smart` answer `indist st1' st2' && wf st1' && wf st2'` (`propSSNI_low_results`). (A) makes `indist` false: it now compares the PC addresses, stacks and registers, and those are unchanged from the inputs (`indist_results_false`). (B) makes `well_formed` false: the register is now a root at `l`, so its block is reachable at `l` and has a stamp that does not flow to `l` (`well_formed_false_of_regsPointAboveStamp`, via `Reach.root` and `well_formed_iff`). The "PC hides `l`" part of (B) is not needed for BS. |
| FC | PROVED | `fix_correctness` (Claims.lean), via `Pf_holds` | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `Sf.rules = default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` (FS.lean) | Witness `fsWitness`, checked by `decide`. Observer `L`, one state paired with itself, PC `H`, `Store 0 0` of the one register `Ptr (0,L) 0 @ L` into its own one-slot frame (stamp `L`, label `H`). It is valid and b is false: the states are equal and no block is stamped above `L`. The buggy step's PC is `PAtm 1 L` and the base step's is `PAtm 1 H`. P holds on it (`fsWitness_P`: `some true`), so this is collateral change. |
| FS quantified | PROVED (exact footprint) | `fix_soundness_footprint`: `Valid x → (storeFootprint x = true ↔ stepSb x = stepSf x)`. Its two halves, `stepSb_eq_of_footprint` and `stepSb_ne_of_not_footprint`, need no `Valid`. | r = `storeFootprint x`: neither state is `storeChangesPc`, where `storeChangesPc st` = `storeEnabled st && pc_lab ≠ L`. An enabled store steps under both tables to the same state except for the PC label (`L` vs pc). A store that is not enabled gives the same answer under both tables (`fstep_eq_of_storeEnabled_false`). This is a clean, pure input condition on the instruction at the PC and the labels its rule reads (b's own `storeEnabled` plus `pc ≠ L`), not a control-flow footprint. **b ⊆ ¬r** on every input (`member_not_footprint`). It is proved directly: each disjunct of b forces st1's or st2's PC label to differ from `L`. It does not go through BS or FC. The factoring lemma `P_iff_Pf_of_step_eq` (P reads x only through S's outputs, `propSSNI_smart_congr`) is also proved. **¬r ∖ b** has both kinds of input. Collateral change: `fsWitness`, where P holds. Predicate incompleteness: `member_incomplete` with `incompleteWitness`, which is also outside the footprint (`incompleteWitness_not_footprint`). That witness is OUTCOME.md's gap: observer `H`, PC `M2`, a `Store` through `Ptr (0,M2) 0 @ M2`, and a register `Ptr (0,L) 0 @ M1` into an `M1` frame that holds `Ptr (0,M2) 0 @ L`. After the step the PC is `L`, and `(0,M2)` becomes reachable at `M1` through memory, so P is `some false` while b is false. Completeness of b is not claimed (it is refuted). |

effort: BS 100 lines (BS.lean). FS + quantification 172 lines (FS.lean, of which about 50 are
the two witnesses with their docs, plus the factoring/congruence lemma). Step.lean has 141 lines:
about 75 shared (`store_of_load`, the two `run_tmr` equations, `storeEnabled_some`,
`fstep_Sb_of_storeEnabled`) and about 55 FS-only (`store_eq_none_of_load`,
`fstep_eq_of_storeEnabled_false`). Claims.lean is 31 lines.

Lib correctness: BS no; FS no. BS uses only `well_formed_iff`, `Reach.root`/`RootAtom` (Lib/Reach),
`flows_L` (lattice), and the list/memory lemmas `load_some`, `store_some`, `get_memframe_eq`,
`nth_error_Z_some_iff`, `update_list_Z_eq`/`_some`. FS uses only the list/memory lemmas and
`flows_L`. Neither uses `ssni_smart_correct`, `Steps/`, `Step`, `Step.wf`, `MemIndist` or `Refine`.
Only FC (`Pf_holds`) uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpStore_5.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.stepSb_eq_of_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.stepSb_ne_of_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.member_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.P_iff_Pf_of_step_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.fsWitness_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.member_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_5.incompleteWitness_not_footprint' depends on axioms: [propext]
```

what was hard:
- Little was hard. The step reasoning follows OpStore_1's pattern: `run_tmr` equations for the
  Store rule of each table, proved by `cases` on the three labels and `rfl`, because `simp` does
  not reduce `#v[..][i]` at type `Vector Label (labelCount OpStore)`.
- **(B) needed no fuel argument of its own.** OUTCOME.md expected a fuel-sufficiency lemma for
  `reachable_from_root_set`. The Lib's `well_formed_iff` (fuel-free `WF` over `Reach`) already
  provides it, so a root register pointer is reachable by `Reach.root` in one line.
- **The (A) branch split.** `propSSNI_low_results` folds both branches of `propSSNI_smart` into
  one answer once both results have observable PCs, so (A) and (B) share the same final goal.
  The only arithmetic is `j1 ≠ j2 → PAtm (j1+1) L ≠ PAtm (j2+1) L` (`omega`).
