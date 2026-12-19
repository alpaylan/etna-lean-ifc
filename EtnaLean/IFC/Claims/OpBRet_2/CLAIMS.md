# IFC/OpBRet_2 claims

The mutation changes only the side condition of `OpBRet`. Base: `R ⊔ LPC ⊑ B ⊔ LPC'`
(`LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3)`). Buggy: `R ⊑ B` (`LE Lab1 Lab2`). The result label (`B`)
and the PC label (`LPC'`) are the same in both. Neither condition implies the other (`R ⊑ LPC'`
can stand in for `R ⊑ B` in the base condition), so the step can change in either direction.

b: both states are at a `BRet` and st1's PC label is not observable at `lab`. Both states have the
same top-frame header `SF p r B` (same return address `p`, result register `r`, result label `B`),
and `p`'s label and `B` are observable. Register `r` exists among both frames' saved registers. In
each state the current register `r` holds an atom whose label flows to `B`, so the buggy side
condition `R ⊑ B` passes in both. The two returned values differ.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | Valid + member: both buggy steps succeed (`R_i ⊑ B`, saved slot exists) and reach the same observable PC `PAtm jp LPC'`, so the branch "st1 high, st1' low, st2' low" of `propSSNI_smart` is taken. Register `r` then holds `v1 ≠ v2` at the observable label `B`, so `indist` of the results is false and the answer is `some false`. Validity is used only for the `propSSNI_smart` precondition. b states every fact the steps need, so no `indist` reasoning on the input is needed. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: lab `L`, st1 = st2 = `St [BRet] ∅ [SF (PAtm 0 L) [0@L] 0 L] [0@L] (PAtm 0 H)`. It is outside b because the values are equal. The buggy step goes through (`L ⊑ L`). The base step is stuck (`L ⊔ H ⋢ L ⊔ L`). Checked by `decide`. |
| FS quantified | exact footprint, PROVED | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x`, for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st` holds when st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r1 B`, `registerContent regs r1 = some (Atm _ R)`, `(registerContent saved r1).isSome`, and `(R ⊑ B) ≠ (R ⊔ LPC ⊑ B ⊔ LPC')`. This is a **pure input condition**: it reads the instruction at the PC, the top frame and the labels the rule reads, and does not replay the machine. It is **not** a control-flow footprint. Footprint vs b: **b ⊆ ¬r** (`member_changed`, which does not even use Valid). On a member, the buggy condition holds and the base one fails: otherwise `LPC ⊑ B ⊔ LPC' ⊑ lab`, but the PC is high. **¬r ∖ b ≠ ∅**, and it splits into two kinds. (i) **Collateral change**: in `wCollateral_collateral` the buggy step succeeds, base is stuck, the values are equal and P holds. In `wBaseOnly_collateral` the PC is `L`, the return is to `PAtm 0 H`, B = `L` and the register is at `H`: base steps (`H ⊑ H`), buggy is stuck (`H ⋢ L`), so P is a discard. (ii) **Predicate incompleteness**: `wIncomplete_incomplete` is Valid, not a member, and ¬P. There the PC is `H` and register 0 holds a pointer to block `(0,H)` at label `L`. The buggy step returns it at `L` to PC `L`, so at `L` the result reaches a frame stamped `H` and is not `well_formed`. This is the failure mode OUTCOME.md predicted (it is a different symptom of the missing PC check). |

effort: the shared step lemmas in `Step.lean` take 73 lines: the two `run_tmr` BRet lemmas, `fstep_BRet`, `fstep_eq_of_not_BRet`, `registerUpdate_isSome` and `exists_registerUpdate` (adapted from OpBRet_6's `Step.lean`). BS takes 118 lines (`BS.lean`: decoding b ≈ 50, the buggy step and `regs_distinct` ≈ 22, the main proof ≈ 35). FS + quantification take 148 lines (`FS.lean`: `Sb`/`Sf` and the footprint with its exactness ≈ 70, `member_changed` ≈ 23, the witnesses ≈ 42). All line counts are non-blank lines, docs included. FC takes 24 lines (`Claims.lean`). Do BS/FS use Lib correctness? **No.**
- BS uses only basic lemmas: `Lib/Lists.lean` (`update_list_Z_eq`, `nth_error_Z_update`, `nth_error_Z_eq`, `indist_list_nth_error_Z_some`) and two `indist` eliminators of `Lib/Indist.lean` (`indist_St_low`, `indist_atom_iff`).
- FS uses the same lemmas, plus the lattice (`flows_trans`, `flows_of_join_right`, `flows_join_of`) in `member_changed`.
- No proof uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. The witnesses are checked by `decide` on the actual `well_formed`.
- Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBRet_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_2.wBaseOnly_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Little, once OpBRet_6's step lemmas were adapted (`run_tmr` through `show` with the reduced `match`, then `cases … <;> rfl`; `generalize` in `fstep_BRet`).
- Decoding b's nested `match` (`topFrame`, `returnedValue`) into hypotheses (`member_true`) is the longest part of BS.
- BS is easier than for OpBRet_6. b states both states' instruction, frame header, saved slot and side condition directly, so the proof needs no `indist` reasoning on the input. Only the output's `indist` has to be refuted, at register `r`.
- As in OpBRet_6, the mutation is not a weakening: `R ⊑ B` and `R ⊔ LPC ⊑ B ⊔ LPC'` are incomparable. So the footprint is the `!=` of the two conditions, and the change also runs in the base-only direction (`wBaseOnly`).
