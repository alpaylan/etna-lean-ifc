# IFC/OpStore_3 claims

Bug: the base rule for `Store` is `≪ LE (JOIN Lab1 LabPC) Lab2 , Lab3 , LabPC ≫`, i.e. the side
condition is `lp ⊔ pc ⊑ lf` (pointer label joined with the PC label must flow to the frame
label). The mutant weakens it to `≪ LE LabPC Lab2 , Lab3 , LabPC ≫` (`pc ⊑ lf`), dropping the
pointer label. The result labels are the same.

b: the instruction is `Store r1 r2` and the PC is observable at the observer label. Register r1
holds a pointer in both states, and its label is not observable. The two pointers differ
(p1 ≠ p2). Both stores are enabled (`pc ⊑ lf`) and in range. In at least one state, the target
cell (p1 for st1, p2 for st2) lies in a frame that is observable in the *other* state (stamp and
frame label flow to the observer). In that other state the cell holds an atom that is
observably different from this state's r2 atom.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (BS.lean) | `∀ x, Valid x → member x = true → ¬ P x`. The PC is low, so `indist_St_low` gives equal imem and PC, and st2 runs the same `Store r1 r2`. Both buggy stores step (`sb_store_step`, from `storeTargetOk`). Since p1 ≠ p2, each result holds its own atom at its own target and the other state's old atom at the other target (`load_store_other`, `mlab_store`). Either `observableCellDiffers` disjunct then breaks `MemIndist` of the two results (`split_store_breaks` → `store_breaks_MemIndist`). So the low-PC branch of `propSSNI_smart` returns `some false`. The proof does not use `isHigh lp`: it is implied by the rest of b, but the proof doesn't need it. Non-vacuity: `member_nonvacuous` and `bsWitness_propSSNI` (`decide`). |
| FC | PROVED | `fix_correctness` (Claims.lean), via `Pf_holds` | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `Sf.rules = default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` (FS.lean) | witness `fsWitness`, checked by `decide`. Observer `L`, one state paired with itself, PC `L`. `Store 0 1` stores `Vint 0 @ L` through `Ptr (0,L) 0 @ H` into a one-cell frame (stamp `L`, label `L`). It is valid, and b is false (the pointers are equal). The base table is stuck (`H ⊔ L ⋢ L`); the buggy table steps (`L ⊑ L`). P holds on it (`fsWitness_P`: `some true`), so this is collateral change. |
| FS quantified | PROVED (exact footprint) | `fix_soundness_footprint`: `Valid x → (storeFootprint x = true ↔ stepSb x = stepSf x)`; the parts `stepSb_eq_of_footprint` and `stepSb_ne_of_not_footprint` need no `Valid` | r = `storeFootprint x`: neither state is `storeBlocked`. A state is `storeBlocked` when its instruction is `Store r1 r2`, r1 holds `Vptr p @ lp`, r2 exists, `mlab p = some lf`, the cell exists (`load p` is some), `flows pc lf = true` and `flows (lp ⊔ pc) lf = false`. Then the base table is stuck and the buggy one steps (`fstep_ne_of_storeBlocked`). Otherwise the two steps are equal (`fstep_eq_of_storeBlocked_false`, using `flows_of_flows_join`: the base side condition implies the buggy one). This is a **clean, pure input condition** on the instruction at the PC and the labels its rule reads (the cell-exists test is a lookup, not a replay), **not** a control-flow footprint. **b ⊆ ¬r** on valid inputs: `member_not_footprint`, from BS + FC + `P_iff_Pf_of_step_eq` (P reads x only through S's outputs, `propSSNI_smart_congr`). Also **¬P ⊆ ¬r** (`not_footprint_of_not_P`), so any incompleteness of b would lie in ¬r ∖ b. **¬r ∖ b**: it contains collateral change (`fsWitness`, where P holds). I found no predicate-incompleteness witness (a valid input in ¬r ∖ b with ¬P). OUTCOME.md reports 0 misses out of 269 ¬P inputs on the checker population. Completeness of b is **not** claimed and not proved. |

effort: BS 142 lines (BS.lean), plus the BS-only part of Store.lean (about 65 lines:
`load_store_same`, `load_store_other`, `mlab_store`, `load_indist`, `store_breaks_MemIndist`).
FS + quantification 169 lines (FS.lean, including the witness and the congruence lemma), plus
the FS-only part of Store.lean (about 33 lines: `load_of_store`, `store_eq_none_of_load`,
`run_tmr_Sf_store`, `flows_of_flows_join`, `fstep_Sf_store_blocked`). About 36 lines of
Store.lean are shared (`store_of_load`, `run_tmr_Sb_store`, `fstep_Sb_store`). Claims.lean is
64 lines. Lib correctness: **BS no; FS no.** Both use only basic Lib lemmas: `load_some`,
`mlab_some`, `store_some`, `nth_error_Z_*`, `update_list_Z_*`, `get_memframe_eq`,
`MemIndist.frames`/`.symm`, `indist_frame_iff`, `indist_list_nth_error_Z_some`,
`indist_atom_symm`, `indist_St`, `indist_St_low`. They do not use `Refine`, `Step`, `Step.wf`,
`Steps/` or `ssni_smart_correct`. Only FC and the corollaries `member_not_footprint` and
`not_footprint_of_not_P` use `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpStore_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.stepSb_eq_of_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.stepSb_ne_of_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.P_iff_Pf_of_step_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.member_not_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.fsWitness_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.member_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.bsWitness_propSSNI' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpStore_3.not_footprint_of_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- **Reducing the rule table.** I followed the approach of the sibling OpStore_1. I wrote one
  `run_tmr` equation for each table's Store rule (an `if` on the side condition), each proved by
  `cases` on the three labels and `rfl`. This avoids simp on `#v[..][i]` at type
  `Vector Label (labelCount OpStore)`.
- **The cross-state cell.** b's `observableCellDiffers` reads the frame of the *other* state. So
  `store_breaks_MemIndist` takes the observable frame label from the compared memory `m2`, not
  from the stored one. It applies `load_indist` to `MemIndist m2 m'` and flips the result with
  `indist_atom_symm`. Then the frame label of the stored-into memory is never needed.
- **Unfolding b.** `member`'s match on `Var` and `observableCellDiffers`' `let ⟨fp, _⟩ := p`
  have to be reduced with `dsimp only` before `split` or `cases`. Otherwise `split` picks the
  wrong match.
- **st2 runs the same instruction.** b looks up only st1's instruction. `indist_St_low` (low PC)
  gives equal imem and PC, so st2's lookup is st1's lookup by definitional equality.
