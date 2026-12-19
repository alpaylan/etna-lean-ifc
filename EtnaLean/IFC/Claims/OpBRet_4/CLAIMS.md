# IFC/OpBRet_4 claims

The mutation changes only the side condition of `OpBRet`. Base: `R ⊔ LPC ⊑ B ⊔ LPC'`
(`LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3)`). Buggy: `R ⊑ B ⊔ LPC'` (`LE Lab1 (JOIN Lab2 Lab3)`): the
PC label `LPC` is dropped. The result label (`B`) and the PC label (`LPC'`) are the same in both.
The buggy condition is weaker, so the base table refines the buggy one (`sf_refines_sb`). The
mutation only adds `BRet` steps (`fstep_Sb_of_Sf`).

b: Both states are about to run `BRet`, and st1's PC is not observable at `lab`. Both top frames
have the same return address `PAtm j' LPC'`, result register `r` and result label `B`, with
`LPC' ⊑ lab` and `B ⊑ lab`, and `r` exists among each frame's saved registers. The current
register `r` holds different values in the two states, and in each state its label `R`
satisfies `R ⊑ B ⊔ LPC'`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | b fixes both top frames itself, so no `indist` reasoning on the inputs is needed. `Valid` is used only for the precondition of `propSSNI_smart`. Both buggy steps succeed because `R_i ⊑ B ⊔ LPC'`, and both land at the same observable PC `PAtm j' LPC'`. After the step, register `r` holds `v1 ≠ v2` at the observable label `B` (`regs_distinct`), so `indist` of the results is false and the high→low branch gives `some false`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: lab `L`, st1 = st2 = `St [BRet] ∅ [SF (PAtm 0 L) [0@L] 0 L] [0@L] (PAtm 0 H)`. It is outside b because the two values are equal. The buggy step succeeds and the base step is stuck (`L ⊔ H ⋢ L`). Checked by `decide`. |
| FS quantified | exact footprint, PROVED; plus a direction (refinement) lemma | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x`, for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `sf_refines_sb`, `fstep_Sb_of_Sf` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st` holds when st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r B`, `registerContent regs r = some (Atm _ R)`, `(registerContent saved r).isSome`, `R ⊑ B ⊔ LPC'`, and `LPC ⋢ B ⊔ LPC'`. On a changed state the buggy step succeeds and the base step is `none`. This is a **pure input condition**: it reads only the instruction at the PC, the top frame and the labels the rule reads. It is **not** a control-flow footprint. Footprint vs b: **b ⊆ ¬r** on every input (`member_changed`, no Valid needed): `LPC ⋢ lab` and `B ⊔ LPC' ⊑ lab` give `LPC ⋢ B ⊔ LPC'`. **¬r ∖ b ≠ ∅**, and it has both kinds of input: (i) a **collateral change**, `wCollateral_collateral` (the buggy step goes where the base step is stuck, the values are equal, and P holds); (ii) **predicate incompleteness**, `wIncomplete_incomplete` (Valid, not a member, ¬P). In (ii), the register holds `Vptr (Ptr (0,H) 0)` at `L` under PC `H`, so it is not a root at `L`. The buggy step returns it at `L` to PC `L`, where it reaches a block stamped `H`, so the result is not `well_formed`. This is the failure mode OUTCOME.md predicted. |

effort: shared step lemmas `Step.lean` 77 lines (the two `run_tmr` BRet lemmas, `fstep_BRet`,
`fstep_eq_of_not_BRet`, `registerUpdate_isSome`, `exists_registerUpdate`). BS 102 lines
(`BS.lean`: decoding b ≈ 43 (`member_true`, `returnedValuesDiffer_true`), `fstep_Sb_BRet` and
`regs_distinct` ≈ 25, the theorem ≈ 34). FS + quantification 145 lines (`FS.lean`: Sb/Sf and doc
30, refinement direction 15, footprint and exactness 55, `member_changed` 16, witnesses 29). FC
24 lines (`Claims.lean`). All counts are non-blank lines, docs included.
BS/FS uses Lib correctness? **no**. BS uses only the list lemmas of `Lib/Lists.lean`
(`nth_error_Z_update`, `update_list_Z_eq`, `indist_list_nth_error_Z_some`) and the `indist`
eliminators `indist_St_low` and `indist_atom_iff` (`Lib/Indist.lean`). FS uses the same, the
lattice (`flows_join`, `flows_trans`, `flows_join_of`, `flows_of_join_left`), and `Lib/Refine.lean`
(`TableRefines`, `RuleRefines.refl`, `fstep_refine`) for the direction lemma. No
`ssni_smart_correct`, no `Steps/`, no `Step.wf`, no `well_formed_iff`. The witnesses are checked
by `decide` on the actual `well_formed`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBRet_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.sf_refines_sb' depends on axioms: [propext]
'IFC.Claims.OpBRet_4.fstep_Sb_of_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_4.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Little, because OpBRet_6 (sibling, same opcode) had already solved the `run_tmr` reduction. The
  `#v[R, B, LPC'][i]` projections stay stuck under `simp`, so the `run_tmr` lemmas go through
  `show` with the reduced `match` and `cases … <;> rfl`. Here the base lemma is stated after
  `flows_join`, as `flows R X && flows LPC X`, so the footprint case split runs over the two
  atomic flows.
- Decoding b: `returnedValuesDiffer` matches on the frame first, so `split` must come after
  `simp only [returnedValuesDiffer]`. Otherwise it splits the trivial outer match.
- BS needs no `indist` on the inputs: b checks the two top frames and st2's instruction itself.
  The SSNI branch is high→low→low, and `indist_St_low` on the results exposes the register lists.
- The incompleteness is the well-formedness channel, not `indist`. It needs a pointer whose
  stamp does not flow to the new observable PC. Empty memory is enough for `decide`.
