# IFC/OpStore_1 claims

Bug: the base rule for `Store` is `≪ LE (JOIN Lab1 LabPC) Lab2 , Lab3 , LabPC ≫`, i.e. the side condition is
`lp ⊔ pc ⊑ lf` (pointer label joined with the PC label must flow to the frame label). The mutant
drops it (`TRUE`). The result labels are the same.

b: the instruction is `Store r1 r2`, r1 holds a pointer p and r2 an atom a, and either (high PC) st1's PC
is not observable, p's block stamp and frame label are observable, and the slot now holds an atom
observably different from a; or (low PC) both states store through existing slots p1 ≠ p2, and for
one of them the slot is observable in its own state, and the atom that state stores there is
observably different from what the other state holds at that slot.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (BS.lean) | `∀ x, Valid x → member x = true → ¬ P x`. Each disjunct makes the buggy Store step (`store_step`) and puts an atom observably different from the other side's atom into an observable slot (`store_breaks_MemIndist`). So `indist` of the compared states is false: st1 vs st1' in the high branch, st1' vs st2' in the low branch. The low disjunct only needs the precondition, and does not use indistinguishability of the inputs. |
| FC | PROVED | `fix_correctness` (Claims.lean), via `Pf_holds` | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `Sf.rules = default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` (FS.lean) | witness `fsWitness`, checked by `decide`: observer `L`, one state paired with itself, PC `H`, `Store 0 1` of `Vint 0 @ L` through `Ptr (0,L) 0 @ L` into a one-slot frame (stamp `L`, label `L`) that already holds `Vint 0 @ L`. It is valid and b is false. The base table is stuck (`L ⊔ H ⋢ L`); the buggy table steps. P holds on it (`fsWitness_P`: `some true`), so it is collateral change. |
| FS quantified | PROVED (exact footprint) | `fix_soundness_footprint`: `Valid x → (storeFootprint x = true ↔ stepSb x = stepSf x)`; the parts `stepSb_eq_of_footprint`, `stepSb_ne_of_not_footprint` need no `Valid` | r = `storeFootprint x`: neither state is `storeBlocked`. A state is `storeBlocked` when its instruction is `Store r1 r2`, r1 holds `Vptr p @ lp`, r2 exists, `mlab p = some lf`, the slot exists (`load p` is some), and `flows (lp ⊔ pc) lf = false`. Then the base table is stuck and the buggy one steps (`fstep_ne_of_storeBlocked`); otherwise the two steps are equal (`fstep_eq_of_storeBlocked_false`). This is a clean, pure input condition on the instruction at the PC and the labels its rule reads (the slot-exists test is a lookup, not a replay), not a control-flow footprint. **b ⊆ ¬r** on valid inputs: `member_not_footprint`, from BS + FC + `P_iff_Pf_of_step_eq` (P reads x only through S's outputs, `propSSNI_smart_congr`). **¬r ∖ b** contains both kinds. Collateral change: `fsWitness`, where P holds. Predicate incompleteness: `member_incomplete` with `incompleteWitness` (also `¬r`, `incompleteWitness_not_footprint`). There, observer `L`, PC `M2`, and a `Store` of `Vptr (Ptr (0,H) 0) @ M1` into the slot (stamp and label `L`, holding `Vint 0 @ M1`) of a frame that an `M1`-observable stack frame points to. At `L` the new atom is indistinguishable from the old one, so b is false. But the stored pointer becomes reachable at `M1` with stamp `H ⋢ M1`, so `well_formed st1'` fails and P is `some false`. This is the gap that OUTCOME.md predicted for stamps other than `L`. Completeness of b is not claimed (it is refuted). |

effort: BS 128 lines (BS.lean), plus the BS-only part of Store.lean (about 105 lines: load and mlab after store, `load_indist`, `store_breaks_MemIndist`, `storeOperands_some`, `store_step`). FS + quantification 184 lines (FS.lean, of which about 45 are the two witnesses and the congruence lemma), plus about 32 FS-only lines of Store.lean (`load_of_store`, `store_eq_none_of_load`, `run_tmr_Sf_store`, `fstep_Sf_store_blocked`). About 43 shared lines (`store_of_load`, `mlab_of_load`, `run_tmr_Sb_store`, `fstep_Sb_store`). Claims.lean is 41 lines. Lib correctness: BS no; FS no. Both use only the basic Lib lemmas: `load_some`, `mlab_some`, `store_some`, `nth_error_Z_*`, `update_list_Z_*`, `get_memframe_eq`, `indist_mem_iff`, `MemIndist.frames`/`.symm`, `indist_frame_iff`, `indist_list_nth_error_Z_some`. They do not use `Refine`, `Step`, `Step.wf`, `Steps/` or `ssni_smart_correct`. Only FC and the corollary `member_not_footprint` use `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpStore_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.stepSb_eq_of_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.stepSb_ne_of_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.P_iff_Pf_of_step_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.member_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.member_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.fsWitness_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_1.incompleteWitness_not_footprint' depends on axioms: [propext]
```

what was hard:
- **Reducing the rule table.** `simp` would not reduce `#v[lp, lf, lv][i]` at type
  `Vector Label (labelCount OpStore)`, and `rw` with a `Vector Label 3` version of it gave an
  ill-typed motive. The fix was two `run_tmr` equations for the Store rule, one for each table:
  the buggy one by `rfl`, the base one by `cases` on the three labels and `rfl`.
- **The BS argument.** It reduces to a single lemma, `store_breaks_MemIndist`, used three times.
  It compares the *updated* memory against the other memory, so the stored atom always comes
  first, as `slotDiffers` has it, and the symmetry of `indist_atom` is never needed.
- **The low-PC case** also needs `load_store_other`: the other state's store, through a
  different pointer, leaves the slot unchanged.
