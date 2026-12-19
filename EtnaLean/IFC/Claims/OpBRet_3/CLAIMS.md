# IFC/OpBRet_3 claims

The mutation changes only the side condition of `OpBRet`. Base: `R ⊔ LPC ⊑ B ⊔ LPC'`
(`LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3)`). Buggy: `R ⊑ LPC'` (`LE Lab1 Lab3`). The result label
(`B`) and the PC label (`LPC'`) are the same in both. Neither condition implies the other, so the
step can change in either direction.

b: both states are about to run `BRet`, and the first state's PC is not observable at `lab`. Both
top stack frames have the same return address `ret`, the same result register `r1` and the same
result label `B`. `ret`'s label and `B` are observable. Both saved register files have a register
`r1`. In both states the current register `r1` holds an atom whose label flows to `ret`'s label,
and the two values differ.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | b gives both stacks and both `BRet`s directly (`member_true`), so `Valid` is needed only for the outer guard of `propSSNI_smart`. Both buggy steps succeed (`R ⊑ LPC'`, saved `r1` exists) and reach the same observable PC `ret`. Register `r1` then holds `v1 ≠ v2` at the observable label `B`, so `indist` of the results is false. The second branch (st1 high, st1' and st2' low) gives `some false`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: lab `L`, st1 = st2 = `St [BRet] ∅ [SF (PAtm 0 L) [0@L] 0 L] [0@L] (PAtm 0 H)`. It is outside b because the values are equal. The buggy table steps (`L ⊑ L`). The base table is stuck (`L ⊔ H ⋢ L ⊔ L`). Checked by `decide`. |
| FS quantified | exact footprint, PROVED | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x`, for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st` holds when st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r1 B`, `registerContent regs r1 = some (Atm _ R)`, `(registerContent saved r1).isSome`, and `(R ⊑ LPC') ≠ (R ⊔ LPC ⊑ B ⊔ LPC')`. This is a **pure input condition**: it reads the instruction at the PC, the top frame and the labels the rule reads, and does not replay the machine. It is **not** a control-flow footprint. Footprint vs b: **b ⊆ ¬r** (`member_changed`; its `Valid` hypothesis is not used). On a member, the buggy condition holds by b, and the base condition would give `LPC ⊑ B ⊔ LPC' ⊑ lab`, which contradicts the high PC. **¬r ∖ b ≠ ∅**, and it splits into two kinds. (i) **Collateral change**: `wCollateral_collateral` (the buggy table steps where the base is stuck, the values are equal, P holds) and `wBaseOnly_collateral` (PC `L`, return to `L`, B = `M1`, register at `M1`: the base table steps (`M1 ⊑ M1`), the buggy one is stuck (`M1 ⋢ L`), so P is a discard). (ii) **Predicate incompleteness**: `wIncomplete_incomplete` (Valid, not a member, ¬P). There, at PC `H`, r1 holds a pointer to block `(0,H)` at label `L`. The buggy step returns it at `L` to PC `L`. At `L` the registers become a root that reaches a frame stamped `H`, so the result is not `well_formed`. This is the well-formedness gap that OUTCOME.md predicted. |

effort: the shared step lemmas in `Step.lean` take 69 lines (the two `run_tmr` BRet lemmas, `fstep_BRet`, `fstep_eq_of_not_BRet`, `registerUpdate_isSome`). BS takes 113 lines (`BS.lean`: b's eliminators `atBRet_true`, `returnedValuesDiffer_true`, `member_true` ≈ 45, then `fstep_Sb_BRet`, `exists_registerUpdate`, `regs_distinct` and `bug_soundness`). FS + quantification takes 142 lines (`FS.lean`: footprint and exactness ≈ 75, `member_changed` ≈ 20, witnesses ≈ 45). Line counts are non-blank lines, docs included. FC takes 24 lines (`Claims.lean`). Did BS/FS use Lib correctness? **no**. BS uses only basic lemmas: `Lib/Lists.lean` (`update_list_Z_eq`, `nth_error_Z_eq`, `nth_error_Z_update`, `indist_list_nth_error_Z_some`) and the `indist` eliminators of `Lib/Indist.lean` (`indist_St_low`, `indist_atom_iff`). FS uses the same, plus the lattice (`flows_trans`, `flows_of_join_right`, `flows_join_of`) in `member_changed`. No proof uses `ssni_smart_correct`, `Steps/`, `Step.wf` or `well_formed_iff`. The witnesses are checked by `decide` on the actual `well_formed`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBRet_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_3.wBaseOnly_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Little was hard. b states both top frames and both `BRet`s itself, so unlike an observable-PC
  mutant, BS needs no `indist` reasoning on the inputs to get st2's step. `Valid` is used only for
  the outer guard.
- Getting b's facts out: `member`'s two-discriminant `match` would not `split` with stable
  names. Destructuring the states and running `rcases` on both stacks (the nil cases close by
  `simp`) works. The 11-way `&&` then becomes one nested `obtain` with `rfl` for the three
  frame equalities.
- `atBRet` is a `==` on `Option Instr`, so `beq_iff_eq` closes it (the types derive
  `DecidableEq`).
- `run_tmr` on the concrete tables: after `simp`, the `#v[R, B, LPC'][i]` projections stay stuck.
  So the lemmas are stated through `show` with the reduced `match` and closed by `cases … <;> rfl`.
  This is the same technique as OpBRet_6.
- As in OpBRet_6, the mutation is not a weakening: `R ⊑ LPC'` and `R ⊔ LPC ⊑ B ⊔ LPC'` are
  incomparable. So the exact footprint uses `!=` of the two conditions, and the change also runs
  in the base-only direction (`wBaseOnly`).
