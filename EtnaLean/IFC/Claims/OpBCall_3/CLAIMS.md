# IFC/OpBCall_3 claims

The mutation changes only the result label of `OpBCall`, which is the return label of the pushed
frame. Base: `≪ TRUE , JOIN Lab2 LabPC , JOIN Lab1 LabPC ≫`, so the frame returns at `K ⊔ LPC`,
where `K` is the label of the label register. Buggy: `≪ TRUE , LabPC , JOIN Lab1 LabPC ≫`, so
the frame returns at `LPC` and `K` is ignored. The side condition (`TRUE`) and the new PC label
(`Ll ⊔ LPC`) are the same in both tables. Both tables step on exactly the same inputs, and the
results differ only in the pushed frame's return label.

b: st1's PC is observable at the observer label and points at `BCall r1 r2 r3`. Register `r1`
holds an integer in both states. Register `r2` holds a label value in both states, and the two
label values differ, which under indist means `r2`'s own label is secret.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness` (`Claims.lean`) | Valid + member. `indist_St_low` (st1's PC is observable) gives st2 the same imem and PC, so st2 runs the same `BCall`. b's register shapes make both steps succeed (`fstep_Sb_BCall`). Each pushes `SF (PAtm (j+1) LPC) regs r3 Bi`. `propSSNI_smart` takes the "st1 low" branch, `some (indist st1' st2' && …)`. `indist_pushed_false`: when the top frames return to the same observable address and `B1 ≠ B2`, `indist` is false whatever the PCs are. If some PC is observable, the stacks are compared directly (`indist_list_cons`). If neither is, `cropTop_cons` keeps the observable top frame. Either way `indist_stackFrame_iff` needs `B1 = B2`. Neither well-formedness nor the registers are used. `bs_witness`: observer `L`, PC `L`, `r2 = Vlab L @ H` vs `Vlab H @ H`, giving `some false` (`decide`). |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: observer `L`, st1 = st2 = `St [BCall 0 1 0] ∅ (ST []) [Vint 0 @ L, Vlab L @ H] (PAtm 0 L)`. It is Valid, and outside b because the label values are equal. The buggy frame returns at `L` and the base frame at `H`. Checked by `decide`. |
| FS quantified | exact footprint, PROVED. It is a clean pure input condition, **not** a control-flow footprint | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x` for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `member_changed`, `member_changed_needs_valid`; witnesses `wCollateral_collateral`, `wHighPC_collateral` | `unchanged x = !bcallChanged st1 && !bcallChanged st2`. `bcallChanged st` holds when st is at a `BCall r1 r2 _`, `registerContent regs r1 = some (Atm (Vint _) _)`, `registerContent regs r2 = some (Atm (Vlab _) K)`, and `flows K LPC = false`. It reads the instruction at the PC, the two operand registers' shapes, `r2`'s label and the PC label. Per state: `fstep_eq_iff_not_bcallChanged` (`K ⊔ LPC = LPC ↔ K ⊑ LPC`, `join_eq_right_iff`). Footprint vs b: **b ⊆ ¬r under Valid** (`member_changed`): the registers are indist at the observable PC, different label values force `K ⋢ lab`, and `LPC ⊑ lab` then gives `K ⋢ LPC`. Valid is needed: `member_changed_needs_valid` is a non-Valid member with `K = L`, so it is unchanged. **¬r ∖ b ≠ ∅**, and every witness we found there is a **collateral change**: `wCollateral_collateral` (observable PC, `K = H`, equal label values, P holds) and `wHighPC_collateral` (observer `L`, PC `M1`, `K = M2`, label values `L`/`H`; both return labels are high, `cropTop` drops the frames, P holds). We found no predicate-incompleteness witness. OUTCOME's checker also found 0 misses. Completeness of b is **not** claimed. There is no base-only direction: both tables step on the same inputs. |

effort:
- Shared step lemmas (`Step.lean`): 68 non-blank lines (`Sb`/`Sf`, two `run_tmr` BCall facts by `rfl`, `bcallState`, `fstep_Sb_BCall`, `fstep_Sf_BCall`, `fstep_eq_of_not_BCall`, `join_eq_right_iff`).
- BS: 72 non-blank lines (`BS.lean`: `regIsInt_some`, `labValuesDiffer_some`, `indist_pushed_false`, `bug_soundness`; docs included), plus about 10 lines for `bs_witness` in `Claims.lean`.
- FS + quantification: 124 non-blank lines (`FS.lean`: footprint and its exactness 39, `member_changed` 27, witnesses 31, docs and header the rest).
- FC: about 10 lines in `Claims.lean`.

BS/FS use Lib correctness? **no**:
- BS uses only basic lemmas: `Lib/Indist.lean`'s `indist_St_low`, `indist_St`, `indist_stackFrame_iff`, `cropTop_cons`, `Lib/Lists.lean`'s simp lemma `indist_list_cons`, and the shared `Step.lean`.
- FS uses `indist_St_low`, `indist_atom_iff`, `indist_list_nth_error_Z_some`, the lattice (`flows_trans`) and `Step.lean`.
- Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC uses `ssni_smart_correct`.
- The witnesses are checked by `decide` on the actual `well_formed`/`indist`/`propSSNI_smart`.

axioms:
```
'IFC.Claims.OpBCall_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.member_changed_needs_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_3.wHighPC_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. OUTCOME.md expected two hard steps.
- (a) Showing that st2 runs the same `BCall` was one call to `indist_St_low`.
- (b) The `cropTop` case split was one `split` on `indist_St` plus `cropTop_cons`. The key
  lemma `indist_pushed_false` is stated for arbitrary result PCs, so the new PC label
  `Ll ⊔ LPC` never needs to be examined.

The proofs reuse the shape of the sibling `OpBCall_5`'s `Step.lean`. Every proof compiled on the
first build.
