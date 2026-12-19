# IFC/OpStore_2 claims

Bug: the base rule for `Store` is `≪ LE (JOIN Lab1 LabPC) Lab2 , Lab3 , LabPC ≫`. Its side condition is
`lp ⊔ pc ⊑ lf`: the pointer label joined with the PC label must flow to the frame label. The mutant has
`≪ LE Lab1 Lab2 , Lab3 , LabPC ≫`, which checks only `lp ⊑ lf` and drops the PC taint (`pc ⊑ lf`). The
result labels are the same.

b: in the first state the PC is not observable at `lab` (`pc ⋢ lab`), and the instruction is
`Store r1 r2`. `r1` holds a pointer `p` with label `lp` into an existing cell. The cell's frame has a
stamp ⊑ `lab` and a frame label `lf` ⊑ `lab`, and `lp ⊑ lf`. The atom in `r2` can be told apart at `lab`
(`¬ indist_atom lab old a`) from the atom `old` now in cell `p`. `st2` plays no part.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (BS.lean) | `∀ x, Valid x → member x = true → ¬ P x`. `member_step`: the buggy Store steps because `lp ⊑ lf` holds, the slot exists, and the PC label does not matter. The new PC label is the old one, so it is still high and SSNI's third branch applies. The stored atom is `a` itself (result label `Lab3 = lv`). So `load_indist` on `MemIndist lab μ μ'`, at the observable slot, would give `indist_atom lab old a`. That contradicts `cellDiffers`, so `indist lab st1 st1' = false` and P is `some false`. Only `Valid`'s `indist ∧ wf` guard is used, to enter the branch. |
| FC | PROVED | `fix_correctness` (Claims.lean), via `Pf_holds` | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `Sf.rules = default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` (FS.lean) | Witness `fsWitness`, checked by `decide`. Observer `L`, one state paired with itself, PC `H`. It runs `Store 0 1` of `Vint 0 @ L` through `Ptr (0,L) 0 @ L` into a one-slot frame (stamp `L`, label `L`) that already holds `Vint 0 @ L`. The input is valid and b is false (the cell does not differ). The base table is stuck (`L ⊔ H ⋢ L`). The buggy table steps (`L ⊑ L`). P holds on it (`fsWitness_P`: `some true`), so this is collateral change. |
| FS quantified | PROVED (exact footprint) | `fix_soundness_footprint`: `Valid x → (storeFootprint x = true ↔ stepSb x = stepSf x)`. Its parts `stepSb_eq_of_footprint` and `stepSb_ne_of_not_footprint` do not need `Valid`. | r = `storeFootprint x`: neither state is `storeBlocked`. A state is `storeBlocked` when all of these hold: its instruction is `Store r1 r2`, r1 holds `Vptr p @ lp`, r2 exists, `mlab p = some lf`, the slot exists (`load p` is some), `flows lp lf` (the buggy side condition holds), and `flows pc lf = false` (the dropped PC taint fails). Then the base table is stuck and the buggy one steps (`fstep_ne_of_storeBlocked`). Otherwise the two steps are equal (`fstep_eq_of_storeBlocked_false`). This is a **clean, pure input condition** on the instruction at the PC and the labels its rule reads (the slot-exists test is a lookup, not a replay). It is not a control-flow footprint. **b ⊆ ¬r** on valid inputs: `member_not_footprint`, from BS + FC + `P_iff_Pf_of_step_eq`. P reads x only through S's outputs (`propSSNI_smart_congr`). **¬r ∖ b** contains both kinds. Collateral change: `fsWitness`, where P holds. Predicate incompleteness: `member_incomplete` with `incompleteWitness`, which is also in `¬r` (`incompleteWitness_not_footprint`). There the observer is `L` and the PC is `M2`. A `Store` writes `Vptr (Ptr (0,H) 0) @ M1`, through an `L` pointer, into the slot (stamp and label `L`, holding `Vint 0 @ M1`) of a frame that an `M1`-observable stack frame points to. At `L` the new atom cannot be told apart from the old one, so b is false. But the stored pointer becomes reachable at `M1` with stamp `H ⋢ M1`, so `well_formed st1'` fails and P is `some false`. OUTCOME.md predicted this gap for larger inputs. Completeness of b is not claimed (it is refuted). |

effort:
- BS: 66 lines (BS.lean). It also uses about 30 BS-only lines of Store.lean (`load_store_same`, `load_indist`, `indist_mem_of_indist`).
- FS + quantification: 190 lines (FS.lean). About 50 of them are the two witnesses and the congruence lemma. FS also uses about 30 FS-only lines of Store.lean (`load_of_store`, `store_eq_none_of_load`, `run_tmr_Sf_store`, `fstep_Sf_store_blocked`).
- Shared: about 40 lines of Store.lean (`store_of_load`, `run_tmr_Sb_store`, `fstep_Sb_store`). Claims.lean is 41 lines.
- Lib correctness: BS no; FS no. Both use only the basic Lib lemmas:
  - memory and lists: `load_some`, `mlab_some`, `store_some`, `nth_error_Z_*`, `update_list_Z_*`, `get_memframe_eq`
  - indistinguishability: `indist_mem_iff`, `MemIndist.frames`, `indist_frame_iff`, `indist_list_nth_error_Z_some`
  - lattice (FS only): `flows_join`
- Neither uses `Refine`, `Step`, `Step.wf`, `Steps/` or `ssni_smart_correct`. Only FC and the corollary `member_not_footprint` use `ssni_smart_correct`.
- The proofs are adapted from the sibling OpStore_1, whose mutant drops the whole side condition. The changes: the buggy rule now has the side condition `lp ⊑ lf`, `storeBlocked` gains the `flows lp lf` conjunct, and b differs (one high-PC disjunct, with the old atom first in `indist_atom`). The witnesses are the same states.

axioms:
```
'IFC.Claims.OpStore_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.stepSb_eq_of_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.stepSb_ne_of_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.P_iff_Pf_of_step_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.member_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.member_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.fsWitness_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_2.incompleteWitness_not_footprint' depends on axioms: [propext]
```

what was hard:
- **Reducing the rule table.** Both `run_tmr` equations for the Store rule (buggy: `if flows lp lf`; base:
  `if flows (lp ⊔ pc) lf`) are proved by `cases` on the three labels and `rfl`. This avoids simp's trouble with
  `#v[lp, lf, lv][i]` at type `Vector Label (labelCount OpStore)`.
- **b's nested matches.** `split` on `observableTarget`'s `match p, mlab m p` split on the frame label's
  constructors. `cases hl : mlab μ (Ptr fp addr)` followed by `simp [observableTarget, hl]` is the robust way.
- **The order inside `indist_atom`.** b compares `indist_atom lab old a` (old atom first), and SSNI's third
  branch compares `st1` with `st1'` (old memory first). So `load_indist` applies directly, without the
  symmetry of `MemIndist` or `indist_atom`.
- **The footprint's case split.** The base condition `lp ⊔ pc ⊑ lf` is rewritten by `flows_join` into
  `lp ⊑ lf ∧ pc ⊑ lf`. Then the cases on the two flows show that the steps differ only when `lp ⊑ lf` holds,
  `pc ⋢ lf`, and the slot exists.
