# IFC/OpBRet_6 claims

The mutation changes only the side condition of `OpBRet`. Base: `R ⊔ LPC ⊑ B ⊔ LPC'`
(`LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3)`). Buggy: `LPC ⊑ LPC'` (`LE LabPC Lab3`). The result label
(`B`) and the PC label (`LPC'`) are the same in both. Neither condition implies the other, so the
step can change in either direction.

b: st1 is about to run `BRet` and its PC is observable at `lab`. The top frame of st1 returns to an
address whose label `LPC'` is observable and satisfies `pc_lab ⊑ LPC'`. Its result register r1
exists among the saved registers, and its result label B is observable. The current registers of
st1 and st2 hold different values in r1, so under `indist` r1's label R is secret.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | Valid + member: `indist` at the observable PC gives the same imem, PC and top frame and related saved registers, so both buggy steps succeed (`LPC ⊑ LPC'`) and reach the same observable PC `LPC'`. r1 then holds `v1 ≠ v2` at the observable label B, so `indist` of the results is false and `propSSNI_smart` gives `some false`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: lab `L`, st1 = st2 = `St [BRet] ∅ [SF (PAtm 0 L) [0@L] 0 L] [0@H] (PAtm 0 L)`. Outside b because the values are equal. Buggy steps, base is stuck (`H ⋢ L`). Checked by `decide`. |
| FS quantified | exact footprint, PROVED | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x`, for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st`: st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r1 B`, `registerContent regs r1 = some (Atm _ R)`, `(registerContent saved r1).isSome`, and `(LPC ⊑ LPC') ≠ (R ⊔ LPC ⊑ B ⊔ LPC')`. This is a **pure input condition**: it reads the instruction at the PC, the top frame and the labels the rule reads, and does not replay the machine. It is **not** a control-flow footprint. Footprint vs b: **b ⊆ ¬r** on valid inputs (`member_changed`: a member's first step is changed, because the base condition must fail or R would be observable and the values equal). **¬r ∖ b ≠ ∅**, and it splits into (i) **collateral change**: `wCollateral_collateral` (buggy steps where base is stuck, values equal, P holds) and `wBaseOnly_collateral` (PC `M1`, return to `L`, B = `M1`: base steps, buggy is stuck, so P is a discard); and (ii) **predicate incompleteness**: `wIncomplete_incomplete` (Valid, not a member, ¬P). There, r1 holds a pointer to block `(0,H)` at label H. The buggy step returns it at `L` to PC `L`, so at `L` the result reaches a frame stamped H and is not `well_formed`. This is the failure mode OUTCOME.md predicted. |

effort: shared step lemmas `Step.lean` 69 lines (the two `run_tmr` BRet lemmas, `fstep_BRet`, `fstep_eq_of_not_BRet`, `registerUpdate_isSome`); BS 118 lines (`BS.lean`); FS + quantification 155 lines (`FS.lean`: footprint and exactness ≈ 85, `member_changed` 30, witnesses 40). Line counts are non-blank lines, docs included. FC 24 lines (`Claims.lean`). BS/FS use Lib correctness? **no**. BS uses only basic lemmas: `Lib/Lists.lean` (`update_list_Z_eq`, `update_list_Z_some`, `nth_error_Z_update`, `indist_list_length`, `indist_list_nth_error_Z_some`) and the `indist` eliminators of `Lib/Indist.lean` (`indist_St_low`, `indist_stackFrame_iff`, `indist_atom_iff`). FS uses the same, plus the lattice (`flows_trans`, `flows_of_join_left`, `flows_join_of`) in `member_changed`. No `ssni_smart_correct`, no `Steps/`, no `Step.wf`, no `well_formed_iff`. The witnesses are checked by `decide` on the actual `well_formed`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBRet_6.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_6.wBaseOnly_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Reducing `run_tmr` on the concrete tables. After `simp`, the `#v[R, B, LPC'][i]` projections stay stuck, so the two `run_tmr` lemmas are stated through `show` with the reduced `match` and closed by `cases … <;> rfl`.
- `fstep_BRet` needs `generalize` on the `run_tmr` result before the `Option.bind`/`Option.map` forms line up.
- In BS, getting st2's step from `Valid` takes several steps. `indist_St_low` gives the same imem and PC. `indist_stackFrame_iff` with the observable return label gives the same top frame and related saved registers. `indist_list_length` and `update_list_Z_eq` show that st2's `registerUpdate` succeeds too.
- The surprise is that the mutation is not a weakening. `LPC ⊑ LPC'` and `R ⊔ LPC ⊑ B ⊔ LPC'` are incomparable, so the exact footprint uses `!=` of the two conditions, and the change also runs in the base-only direction (`wBaseOnly`).
