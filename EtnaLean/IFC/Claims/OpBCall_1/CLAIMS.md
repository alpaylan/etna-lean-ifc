# IFC/OpBCall_1 claims

The mutation changes only the result label of `OpBCall`. That label is the label of the return
address in the pushed stack frame. Base: `≪ TRUE , JOIN Lab2 LabPC , JOIN Lab1 LabPC ≫`, so the
frame returns at `K ⊔ LPC`, where `K` is the atom label of the label register `r2`. Buggy:
`≪ TRUE , BOT , JOIN Lab1 LabPC ≫`, so the frame returns at `L`. The side condition (`TRUE`) and
the new PC label (`Ll ⊔ LPC`) are the same in both tables. Both tables step on exactly the same
inputs, and the results differ only in the pushed frame's return label.

b: st1's PC points at `BCall r1 r2 _`, `r1` holds an integer, and `r2` holds a label value, so
st1's call can run. Then one of two things holds:
- (a) st1's PC label does not flow to the observer `lab` (a call in a high context), or
- (b) st1's PC is observable, st2's `r1` holds an integer and st2's `r2` holds a label value
  too, and the label values in `r2` differ between st1 and st2.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness_high`, `bs_witness_low` (`Claims.lean`) | Hypotheses: Valid and member. Under the buggy table st1's call steps (`fstep_Sb_BCall`) and pushes a frame `SF (PAtm (j+1) L) …`, which every observer sees. **(a)** The new PC `Ll ⊔ LPC` is still high (`flows_join`), so `propSSNI_smart` answers `some (indist lab st1 st1' && …)`. With both PCs high, `indist` compares the `cropTop`s of the stacks. The pushed frame is low, so `cropTop` keeps the whole result stack (`cropTop_cons_L`), which has length \|σ\|+1, while the input's `cropTop` has length at most \|σ\| (`cropTop_length_le`). The lengths differ, so `indist` is false (`indist_bcall_high_false`). **(b)** Valid and the low PC give equal imem and equal PC (`indist_St_low`), so st2 runs the same `BCall`, and its operand shapes come from b. Both results have a top frame returning at `L`. Whichever way `indist` tests the PCs, it reaches the top-frame comparison, and `indist_stackFrame` needs equal result labels `B1 = B2`, which b rules out (`indist_bcall_frames_false`). Witnesses, checked by `decide`: (a) PC `H` with observer `L`, st1 = st2; (b) PC `L`, `r2 = Vlab L @ H` vs `Vlab H @ H`. Both give `some false`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: observer `L`, st1 = st2 = `St [BCall 0 1 0] ∅ (ST []) [Vint 0 @ L, Vlab L @ H] (PAtm 0 L)`. It is Valid, and outside b because the PC is low and the label values are equal. The buggy frame returns at `PAtm 1 L` and the base frame at `PAtm 1 H`. Checked by `decide`. |
| FS quantified | exact footprint, PROVED. It is a clean pure input condition, **not** a control-flow footprint. | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x` for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `member_changed`; witnesses `wCollateral_collateral`, `wIncomplete_incomplete` | `unchanged x = !bcallChanged st1 && !bcallChanged st2`. `bcallChanged st` holds when st is at a `BCall r1 r2 _`, `registerContent regs r1 = some (Atm (Vint _) _)`, `registerContent regs r2 = some (Atm (Vlab _) K)`, and `K ≠ L ∨ LPC ≠ L`. It reads the instruction at the PC, the operand shapes, `r2`'s atom label and the PC label. Per state: `fstep_eq_iff_not_bcallChanged`, using `K ⊔ LPC = L ↔ K = L ∧ LPC = L` (`join_eq_L_iff`). **Footprint vs b:** **b ⊆ ¬r** on Valid inputs (`member_changed`). In (a), a high PC label is not `L`. In (b), Valid relates st1's and st2's `r2` atoms (`indist_St_low`, `indist_list_nth_error_Z_some`, `indist_atom_iff`), so different values force `K ⋢ lab`, hence `K ≠ L`. Valid is needed in (b), because b reads st2's `r2` without relating it to st1's. **¬r ∖ b ≠ ∅**, and it splits into two parts. (i) **Collateral change**: `wCollateral_collateral` (the frame label changes from `H` to `L`, the states are identical, and P holds). (ii) **Predicate incompleteness**: `wIncomplete_incomplete`, which is OUTCOME.md's predicted miss. Observer `M1`, PC `M1`, `r2 = Vlab L @ L`, plus a register holding a pointer `@ L` to block `(0, M1)`. The input is well formed, because at `L` the registers are not roots under PC `M1`. After the buggy call, the frame returning at `L` makes the saved registers roots at `L`, and they reach a block stamped `M1`, so st1' is not `well_formed`. The input is Valid, outside b, and ¬P. There is no base-only direction: both tables step on the same inputs. |

effort: the shared step lemmas in `Step.lean` take 70 non-blank lines: `Sb`/`Sf`, the two
`run_tmr` BCall facts by `rfl`, `bcallState`, `fstep_Sb_BCall`, `fstep_Sf_BCall`,
`fstep_eq_of_not_BCall` and `join_eq_L_iff`.

BS takes 145 non-blank lines (`BS.lean`, docs included), plus about 20 lines for the two
`bs_witness_*` in `Claims.lean`:
- decoding b: `bcallReady_some` 22, `calleeLabelsDiffer_true` 27;
- `cropTop` lemmas: 7;
- `indist_bcall_high_false`: 17;
- `indist_bcall_frames_false`: 15;
- `bug_soundness`: 37.

FS plus quantification takes 129 non-blank lines (`FS.lean`, docs included):
- footprint and exactness: about 45;
- `member_changed`: about 33;
- witnesses: about 30.

BS/FS use Lib correctness? **no**:
- BS uses `Lib/Indist.lean`'s basic lemmas (`cropTop_cons`, `indist_St_low`), `Lib/Lists.lean`'s `indist_list_cons` and `indist_list_length`, and the lattice (`flows_join`, `flows_L`).
- FS uses `indist_St_low`, `indist_list_nth_error_Z_some`, `indist_atom_iff` and `flows_L`.
- Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf` or `well_formed_iff`. The witnesses are checked by `decide` on the actual `well_formed`/`indist`.
- Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBCall_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.bs_witness_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.bs_witness_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_1.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The OpBCall_5 structure carried over: `bcallState`, the `rfl` `run_tmr`
facts, and the `fstep_eq_of_not_BCall` case split. The points OUTCOME.md expected to be hard
went as follows:
- (a) The `cropTop` length mismatch is a short argument: `cropTop_cons` with the low frame,
  plus `List.length_drop`. "`Ll ⊔ LPC` is high" is just `flows_join`.
- (b) PC and imem equality come directly from `Lib/Indist.lean`'s `indist_St_low`. There is no
  need to split on whether the new PC is observable: after `cropTop_cons_L` and
  `indist_list_cons`, both branches of `indist` contain the same false top-frame comparison, and
  `split <;> simp` closes them.

The fiddly parts were decoding the nested `match`es of `bcallReady` / `calleeLabelsDiffer` into
existentials, and pinning implicit arguments before `simp` unfolds `bcallState` in the goal.
`member_changed` needed Valid, which the OpBCall_5 analogue did not.
