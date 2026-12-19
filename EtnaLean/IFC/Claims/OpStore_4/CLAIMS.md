# IFC/OpStore_4 claims

Bug: the base rule for `Store` is `≪ LE (JOIN Lab1 LabPC) Lab2 , Lab3 , LabPC ≫`, so the stored
atom keeps the label `lv` of the value it stores. The mutant's result label is `BOT`: under the
same side condition `lp ⊔ pc ⊑ lf`, it stores `Atm v bot` (`bot = L`).

b: st1's current instruction is `Store r1 r2`. r1 holds a pointer p (label lp) into an existing
cell (the load succeeds). The cell's frame label lf flows to the observer `lab`, and so does its
block stamp, so the observer can see the cell. The store is enabled (`lp ⊔ pc ⊑ lf`). The value in
r2 differs between st1 and st2.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (BS.lean), via `bs_propSSNI` | `∀ x, Valid x → member x = true → ¬ P x`. Because `lp ⊔ pc ⊑ lf ⊑ lab`, the PC and the pointer are observable. `indist_St_low` then gives st2 the same code, PC and r1 pointer. `load_mlab_of_indist` shows that st2's memory has the slot too, in a frame with the same label. So both buggy steps succeed (`fstep_store`). They write `Atm v1 bot` and `Atm v2 bot` into the same observable slot, and `indist_after_stores` makes the results distinguishable because `v1 ≠ v2`. The answer is `some false`, in the low-PC branch. |
| FC | PROVED | `fix_correctness` (Claims.lean), via `Pf_holds` | From `IFC.Lib.ssni_smart_correct`, unconditional: `Pf x` holds for every x, because `Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted` (FS.lean) | Witness `fsWitness`, checked by `decide`: observer `L`, PC `L`, one state paired with itself. It runs `Store 0 1` of `Vint 0 @ H` through `Ptr (0,L) 0 @ L` into a one-slot frame (stamp `L`, label `L`, holding `Vint 0 @ L`), with an empty stack and two registers. The input is valid and b is false (the stored values are equal). The base table stores `Vint 0 @ H` and the buggy one stores `Vint 0 @ L`, so the outputs differ. P holds on the witness (`fsWitness_P`: `some true`), so this is collateral change. |
| FS quantified | PROVED (exact footprint) | `fix_soundness_footprint`: `Valid x → (storeFootprint x = true ↔ stepSb x = stepSf x)`. Its two halves, `stepSb_eq_of_footprint` and `stepSb_ne_of_not_footprint`, need no `Valid`. | r = `storeFootprint x`: neither state is `storeRelabels`. A state is `storeRelabels` when (1) its instruction is `Store r1 r2`, (2) r1 holds `Vptr p @ lp` and r2 holds `Atm v lv`, (3) `mlab p = some lf` and the slot exists (`load p` is some), (4) `flows (lp ⊔ pc) lf` holds, and (5) `lv ≠ bot`. Then both tables step, to memories that differ at the slot (`fstep_ne_of_storeRelabels`). Otherwise the two steps are equal (`fstep_eq_of_storeRelabels_false`). This is a clean, pure input condition on the instruction at the PC and the labels its rule reads; it is not a control-flow footprint. **b ⊆ ¬r** on valid inputs (`member_not_footprint`). This follows from BS, FC and `P_iff_Pf_of_step_eq`: P reads x only through S's outputs (`propSSNI_smart_congr`, the factoring lemma). **¬r ∖ b** contains both kinds of input. Collateral change: `fsWitness`, where P holds. Predicate incompleteness: `member_incomplete` with `incompleteWitness`, which is also outside r (`incompleteWitness_not_footprint`). That witness is `fsWitness` except that r1 holds `Vptr (Ptr (0,H) 0) @ H`. The values are equal, so b is false. The buggy table stores the pointer with label `L` into a frame that the `L`-labelled pointer in r0 reaches. The `H`-stamped block then becomes reachable at `L`, so `well_formed st1'` fails and P is `some false`. This is the well-formedness gap that OUTCOME.md predicted for stamps other than `L`. Completeness of b is not claimed, and it is refuted. |

effort:
- **BS:** 144 lines (BS.lean), plus about 55 BS-only lines of Store.lean (`mlab_store`, `load_indist`, `load_mlab_of_indist`).
- **FS + quantification:** 209 lines (FS.lean). About 55 of these are the two witnesses and the congruence/factoring lemma. FS also uses about 19 FS-only lines of Store.lean (`load_of_store`, `store_eq_none_of_load`, `run_tmr_Sf_store`).
- **Shared:** about 60 lines of Store.lean (`store_of_load`, `load_store_same`, `run_tmr_Sb_store`, and `fstep_store`, a `Store` step lemma generic in the table's result label). Claims.lean is 41 lines.

BS/FS uses Lib correctness? No, neither does. Both use only basic Lib lemmas:
- lattice: `flows_trans`, `flows_of_join_left/right`, `flows_bot`
- memory: `load_some`, `mlab_some`, `store_some`, `get_memframe_eq`
- lists: `nth_error_Z_*`, `update_list_Z_*`, `indist_list_length`, `indist_list_nth_error_Z(_some)`
- indistinguishability: `indist_St`, `indist_St_low`, `indist_atom_iff`, `indist_frame_iff`, `indist_option_some_some`, `MemIndist.frames`

Neither uses `Refine`, `Step`, `Step.wf`, `Steps/` or `ssni_smart_correct`. Only FC and the corollary `member_not_footprint` use `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpStore_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.stepSb_eq_of_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.stepSb_ne_of_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.P_iff_Pf_of_step_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.member_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.member_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.fsWitness_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_4.incompleteWitness_not_footprint' depends on axioms: [propext]
```

what was hard:
- **Showing that st2 steps (BS).** This needs `load_mlab_of_indist`. From `MemIndist` at the observable stamp, st2's memory has a frame at the same block. `indist_frame_iff` with the observable `lf` gives the same label and related data lists, `indist_list_length` makes the lengths equal, and so the slot exists in st2 as well. The r1 pointer is equal in st2 because its label `lp ⊑ lf ⊑ lab` is observable (`indist_atom_iff`).
- **Reducing the rule table.** As in OpStore_1, the `Store` rule of each table is stated as its own `run_tmr` equation, proved by `cases` on the labels and `rfl`. Here a single `fstep_store` lemma, parameterised by that equation, gives the `Store` step of both tables.
- **Heartbeats.** The per-instruction case split of `fstep_eq_of_storeRelabels_false`, done in one declaration, ran out of heartbeats. Moving the `Store` case into its own lemma (`fstep_store_eq_of_storeRelabels_false`) fixed this without raising `maxHeartbeats`.
