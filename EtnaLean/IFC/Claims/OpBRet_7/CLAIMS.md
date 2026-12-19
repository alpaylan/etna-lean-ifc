# IFC/OpBRet_7 claims

The mutation changes only the side condition of `OpBRet`. Base: `R ⊔ LPC ⊑ B ⊔ LPC'`
(`LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3)`). Buggy: `LPC ⊑ B ⊔ LPC'` (`LE LabPC (JOIN Lab2 Lab3)`).
The label `R` of the returned register is dropped. The result label (`B`) and the PC label
(`LPC'`) are the same in both tables. The buggy condition is weaker, so the base table refines the
buggy one (`sf_refines_sb`), and the mutation only adds `BRet` steps (`fstep_Sb_of_Sf`).

b: st1 is at a `BRet` and its PC label `pc` is observable (`pc ⊑ lab`). st1's top frame is
`SF (PAtm _ LPC') saved r1 B` with `LPC' ⊑ lab` and `B ⊑ lab`, `r1` is an index into `saved`, and
the BRet side condition `pc ⊑ B ⊔ LPC'` holds. Register `r1` holds different values in st1 and
st2, which, given indistinguishability at a low PC, means its label `R` is secret. In short: a
`BRet` from an observable context into an observable caller, with a low result label `B`, that
returns a register holding a secret value that differs between the two states.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | b only reads st1's frame, so st2 comes from `indist` at the observable PC (`indist_St_low`). That gives the same imem and PC (so st2 is at `BRet`), a related stack whose top frame equals st1's (`indist_stackFrame_iff`, since `LPC' ⊑ lab`), and related registers, so `r1` has the same label `R` in both states. The buggy condition `pc ⊑ B ⊔ LPC'` does not read `R`, so both buggy steps succeed (`registerUpdate` in st2's saved registers succeeds by `indist_list_length`) and go to the same observable PC `PAtm jp LPC'`. Register `r1` then holds `v1 ≠ v2` at the observable label `B` (`regs_distinct`), so the low branch of `propSSNI_smart` answers `some false`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: lab `L`, st1 = st2 = `St [BRet] ∅ [SF (PAtm 0 L) [0@L] 0 L] [0@H] (PAtm 0 L)`. It is outside b because the two values are equal. The buggy step succeeds (`L ⊑ L`) and the base step is stuck (`H ⊔ L ⋢ L`). Checked by `decide`. |
| FS quantified | exact footprint, PROVED; plus a direction (refinement) lemma | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x`, for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `sf_refines_sb`, `fstep_Sb_of_Sf` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st` holds when st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r B`, `registerContent regs r = some (Atm _ R)`, `(registerContent saved r).isSome`, `LPC ⊑ B ⊔ LPC'`, and `R ⋢ B ⊔ LPC'`. On a changed state the buggy step succeeds and the base step is `none`. This is a **pure input condition**: it reads only the instruction at the PC, the top frame and the labels the rule reads. It is **not** a control-flow footprint. Footprint vs b: **b ⊆ ¬r** on valid inputs (`member_changed`; it needs `Valid` because b does not mention `R`: `indist` with `v1 ≠ v2` gives `R ⋢ lab`, and `B ⊔ LPC' ⊑ lab`, so `R ⋢ B ⊔ LPC'`). **¬r ∖ b ≠ ∅**, and it has both kinds of input: (i) a **collateral change**, `wCollateral_collateral` (the buggy step goes where the base step is stuck, the values are equal, and P holds); (ii) **predicate incompleteness**, `wIncomplete_incomplete` (Valid, not a member, ¬P). In (ii), st1 = st2 = `St [BRet] ∅ [SF (PAtm 0 L) [0@L] 0 L] [Vptr (Ptr (0,H) 0)@H] (PAtm 0 L)`, at `L`. Labelled `H`, the pointer is not a root at `L`. The buggy step returns it labelled `B = L`, and at `L` it then reaches a block stamped `H`, so the result is not `well_formed`. This is the failure mode OUTCOME.md predicted, shown here with empty memory. |

effort: shared step lemmas `Step.lean` 77 lines (the two `run_tmr` BRet lemmas, `fstep_BRet`,
`fstep_eq_of_not_BRet`, `registerUpdate_isSome`, `exists_registerUpdate`). BS 118 lines
(`BS.lean`: decoding b ≈ 33 (`regValue_some`, `member_true`), `fstep_Sb_BRet` and
`regs_distinct` ≈ 22, the theorem with `indist` reasoning on the inputs ≈ 50, docs ≈ 13). FS +
quantification 152 lines (`FS.lean`: Sb/Sf and doc 30, refinement direction 15, footprint and
exactness 55, `member_changed` 22, witnesses 30). FC 24 lines (`Claims.lean`). All counts are
non-blank lines, docs included.
BS/FS uses Lib correctness? **no**. BS uses only the list lemmas of `Lib/Lists.lean`
(`nth_error_Z_update`, `update_list_Z_eq`, `update_list_Z_some`, `indist_list_cons`,
`indist_list_length`, `indist_list_nth_error_Z_some`) and the `indist` eliminators
`indist_St_low`, `indist_stackFrame_iff`, `indist_atom_iff` (`Lib/Indist.lean`). FS uses the same,
the lattice (`flows_join`, `flows_trans`, `flows_join_of`, `flows_of_join_right`), and
`Lib/Refine.lean` (`TableRefines`, `RuleRefines.refl`, `fstep_refine`) for the direction lemma. No
`ssni_smart_correct`, no `Steps/`, no `Step.wf`, no `well_formed_iff`. The witnesses are checked
by `decide` on the actual `well_formed`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBRet_7.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.sf_refines_sb' depends on axioms: [propext]
'IFC.Claims.OpBRet_7.fstep_Sb_of_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_7.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Little. The siblings OpBRet_4 (same direction of weakening) and OpBRet_6 (b at an observable
  PC, reading only st1's frame) had already worked out the proof shapes, and they carried over
  with the side condition changed. The `#v[R, B, LPC'][i]` projections stay stuck under `simp`,
  so the `run_tmr` lemmas go through `show` with the reduced `match` and `cases … <;> rfl`.
- BS needs `indist` on the inputs, because b fixes only st1's frame: st2's instruction, top
  frame, register label and saved-register length all come from `indist_St_low` at the
  observable PC.
- `member_changed` needs `Valid`, unlike OpBRet_4's. b never states `R ⋢ lab`; it follows only
  from `indist` and `v1 ≠ v2`.
- Decoding b: after destructuring st1's stack, `exposingFrame` and the `topFrame` match reduce
  by `simp`. The `regValue` pair match needs `split`. The empty-stack case needs `unStack` in
  the simp set.
