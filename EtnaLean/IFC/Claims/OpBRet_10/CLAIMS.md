# IFC/OpBRet_10 claims

The mutation changes only the result label of `OpBRet`. Base: `Lab2` (the top frame's result
label `B`). Buggy: `BOT` (`bot = L`). The side condition `R ⊔ LPC ⊑ B ⊔ LPC'` and the PC label
`LPC'` are the same in both tables. So a step succeeds under one table exactly when it succeeds
under the other. Only the label of the atom written to the saved registers at `r1` changes, from
`B` to `L`.

b: both states are about to run `BRet` and each return is enabled: a top frame exists, the result
register r1 is in range of the current and the saved registers, and the side condition
`R ⊔ pc ⊑ B ⊔ LPC'` holds. In both states the top frame's return address is observable at `lab`.
The current registers of the two states hold different values in r1, so by `indist` those values
are secret.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | Valid + member. `top_frames_eq`: both top frames return to observable addresses, so `indist` gives the same return address and result register. If the PC is observable this comes directly from the stacks; otherwise it comes through `cropTop`, which keeps both top frames. Both buggy steps succeed and reach the same observable PC `LPC'`. Each writes its returned atom to r1 at label `bot`, with `v1 ≠ v2`, so the results are distinguishable. `propSSNI_smart` gives `some false` in the low-PC branch and in the high-PC-returns-low branch. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: lab `L`, st1 = st2 = `St [BRet] ∅ [SF (PAtm 0 L) [0@L] 0 H] [0@L] (PAtm 0 L)`. It is outside b because the values are equal. The buggy step returns `0@L` and the base step returns `0@H`. Checked by `decide`. |
| FS quantified | exact footprint, PROVED | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x`, for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st` holds when st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r1 B`, `registerContent regs r1 = some (Atm _ R)`, `(registerContent saved r1).isSome`, the side condition `R ⊔ LPC ⊑ B ⊔ LPC'` holds, and `B ≠ bot`. This is a **pure input condition**: it reads only the instruction at the PC, the top frame and the labels the rule reads, and does not replay the machine. It is **not** a control-flow footprint. Footprint vs b: **b ⊆ ¬r** on valid inputs (`member_changed`). If st1's `B` were `bot`, the side condition would give `R ⊔ pc ⊑ LPC' ⊑ lab`, so the PC and r1 would be observable and `indist` would make the values equal. **¬r ∖ b ≠ ∅**, and it splits into (i) **collateral change**, `wCollateral_collateral`: the label changes, the values are equal, and P holds; and (ii) **predicate incompleteness**, `wIncomplete_incomplete`: the input is valid, not a member, and ¬P. There r1 holds a pointer to block `(0,H)` at label H, and the frame has `B = H`. The buggy step relabels the pointer `L` at PC `L`, so at `L` the result reaches a frame stamped H and is not `well_formed`. This is the failure mode that OUTCOME.md predicted and left out of b. Because the side condition is unchanged, no step becomes stuck or unstuck: every change is a relabelling. |

effort: shared step lemmas `Step.lean` 80 non-blank lines (the two `run_tmr` BRet lemmas, `fstep_BRet`, `fstep_eq_of_not_BRet`, `registerUpdate_isSome`, `exists_registerUpdate`, `registerContent_update`). BS: 124 lines (`BS.lean`, including `top_frames_eq`, about 25 lines, which covers the low-PC and `cropTop` cases). FS + quantification: 182 lines (`FS.lean`: footprint and exactness about 95, `member_changed` about 40, witnesses about 35). FC: 24 lines (`Claims.lean`). All counts are non-blank lines, docs included.

BS/FS use Lib correctness? **No.** BS uses only basic lemmas:
- `Lib/Lists.lean`: `nth_error_Z_update`, `indist_list_nth_error_Z_some`, `indist_list_cons`.
- `Lib/Indist.lean`: `indist_St_low`, `indist_St_high`, `cropTop_cons`, `sfLow`, `indist_stackFrame_iff`, `indist_atom_iff`.
- `Lib/Lattice.lean`: `flows_bot`.

FS uses the same lemmas plus `join_bot_left`, `flows_trans`, `flows_of_join_left` and `flows_of_join_right` in `member_changed`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf` or `well_formed_iff`. The witnesses are checked by `decide` on the actual `well_formed`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBRet_10.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_10.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_10.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_10.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_10.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_10.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_10.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_10.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_10.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- The high-PC case of BS. When st1's PC is not observable, `indist` relates only the cropped stacks. Both top frames have observable return addresses (b's `returnsObservable` on both states), so `cropTop_cons` keeps them and `indist_stackFrame_iff` makes them equal. Without b's condition on st2 this step would fail.
- `propSSNI_smart` then takes either the low branch or the high-returns-low branch. Both give `some false` because the results share the observable PC `LPC'`, so a single `simp` closes both.
- `member_changed` needs a small lattice argument: `B = bot` would force the returned register to be observable.
- Exactness of the footprint needs injectivity of the register update in the written label (`registerUpdate_label_eq_iff`, read back through `nth_error_Z_update`).
- The `run_tmr` reduction on the concrete tables follows the OpBRet_6 pattern (`show` the reduced `match`, then `cases … <;> rfl`).
