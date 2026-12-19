# IFC/OpBCall_2 claims

The mutation changes only the result label of `OpBCall`, which becomes the return label of the
pushed stack frame. Base: `≪ TRUE , JOIN Lab2 LabPC , JOIN Lab1 LabPC ≫`, so the frame returns at
`K ⊔ LPC`. Buggy: `≪ TRUE , Lab2 , JOIN Lab1 LabPC ≫`, so the frame returns at `K`, the label of
the label argument, and `LPC` is ignored. The side condition (`TRUE`) and the new PC label
(`Ll ⊔ LPC`) are the same in both tables. Both tables step on exactly the same inputs, and the
results differ only in the pushed frame's return label.

b: st1's PC is not observable at the observer label `lab`, and st1 is about to run a
`BCall r1 r2 r3` that will succeed: register r1 holds an integer (the target) and register r2
holds a label value. The label K of the r2 atom is observable at `lab` (K ⊑ lab). Nothing about
st2 is used.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness` (`Claims.lean`) | Valid + member. Under the buggy table st1's `BCall` steps (`fstep_Sb_BCall`) to a PC labelled `Ll ⊔ LPC`, which is still not observable (`flows_join_high`). So `propSSNI_smart` takes the "st1 high, st1' high" branch and answers `some (indist lab st1 st1' && well_formed st1')`. Both PCs are high, so `indist` compares `cropTop lab σ` with `cropTop lab (SF (j+1 @ K) … :: σ)`. Because `K ⊑ lab`, the second is the whole new stack (`cropTop_cons`). The first has length at most `|σ|` (`cropTop_length_le`). So `indist_list` fails its length check (`indist_list_of_length_ne`, from `indist_list_length`), and `indist_bcallState_false` follows. Valid is used only for the precondition `if` of `propSSNI_smart`. st2 is not used at all. `bs_witness`: observer `L`, PC `H`, argument label `L`, st1 = st2; the answer is `some false`, checked by `decide`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: observer `L`, st1 = st2 = `St [BCall 0 1 0] ∅ (ST []) [Vint 0 @ L, Vlab L @ M1] (PAtm 0 H)`. It is Valid. It is outside b because `M1 ⋢ L`. The buggy frame returns at `M1` and the base frame at `M1 ⊔ H = H`. Checked by `decide`. |
| FS quantified | exact footprint, PROVED. It is a clean pure input condition, **not** a control-flow footprint | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x` for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `member_changed`; witnesses `wCollateral_collateral`, `wLowPC_collateral`, `wIncomplete_incomplete`, `wIncompleteLow_incomplete` | `unchanged x = !bcallChanged st1 && !bcallChanged st2`. `bcallChanged st` holds when st is at a `BCall r1 r2 _`, `registerContent regs r1 = some (Atm (Vint _) _)`, `registerContent regs r2 = some (Atm (Vlab _) K)`, and `flows LPC K = false`. It reads the instruction at the PC, the two operand registers' shapes, K, and the PC label. It does not replay the machine. Per state: `fstep_eq_iff_not_bcallChanged` (`K ⊔ LPC = K ↔ LPC ⊑ K`, `join_eq_left_iff`). Footprint vs b: **b ⊆ ¬r**, without needing Valid (`member_changed`: `LPC ⋢ lab` and `K ⊑ lab` give `LPC ⋢ K`). **¬r ∖ b ≠ ∅**, and it splits into two kinds. (i) **Collateral change**, where P holds: `wCollateral_collateral` (high PC `H`, argument label `M1 ⋢ L`, so `cropTop` at `L` drops the new frame under both tables) and `wLowPC_collateral` (observer `M1`, observable PC `M1`, argument label `L`). (ii) **Predicate incompleteness**, where P fails: `wIncomplete_incomplete` and `wIncompleteLow_incomplete`. These are the two inputs from OUTCOME.md: memory = one frame stamped `H`, PC `M2`, argument label `M1`, and a third register holding a pointer `@ M1` to block `(0, H)`. The observer is `L` (high PC, `M1 ⋢ L`) or `M2` (observable PC). The buggy frame returns at `M1`, so at label `M1` its saved registers become roots and reach the `H`-stamped frame, and `well_formed st1'` fails. The input is Valid, outside b, and ¬P. This is the well-formedness failure that OUTCOME.md predicted b would miss. There is no base-only direction: both tables step on the same inputs. |

effort: shared step lemmas `Step.lean`, 69 non-blank lines (`Sb`/`Sf`, the two `run_tmr` BCall facts by `rfl`, `bcallState`, `fstep_Sb_BCall`, `fstep_Sf_BCall`, `fstep_eq_of_not_BCall`, `join_eq_left_iff`; docs included). BS: 84 non-blank lines (`BS.lean`: `bcallArgLabel_some`, `cropTop_length_le`, `flows_join_high`, `indist_list_of_length_ne`, `indist_bcallState_false`, `bug_soundness`; docs included), plus about 10 lines for `bs_witness` in `Claims.lean`. FS + quantification: 125 non-blank lines (`FS.lean`: footprint and exactness ≈ 55, `member_changed` ≈ 18, witnesses ≈ 50; docs included). FC: about 10 lines in `Claims.lean`. Do BS/FS use Lib correctness? **No.** BS uses only basic lemmas: `Lib/Lattice.lean` (`flows_of_join_right`), `Lib/Indist.lean`'s `cropTop_cons`/`sfLow`, `Lib/Lists.lean`'s `indist_list_length`, and the shared `Step.lean`. FS uses only the lattice (`flows_trans`), `Step.lean` and `bcallArgLabel_some`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. The witnesses are checked by `decide` on the actual `well_formed`/`indist`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBCall_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.member_changed' depends on axioms: [propext]
'IFC.Claims.OpBCall_2.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.wLowPC_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_2.wIncompleteLow_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. OUTCOME.md's sketch was accurate. Unfolding `fstep` on `BCall` is one
`simp only` once the two `run_tmr` facts are stated, and those are `rfl`. The `cropTop` step
uses Lib's `cropTop_cons`, and the length bound is `List.length_drop`. `well_formed st1'` never
has to be examined in BS, because `indist` is already false. The only fiddly part was a Lean
detail: `indist_bcallState_false`'s implicit PC index `j` had to be pinned before use. The
predicate-incompleteness witnesses are OUTCOME.md's own inputs, with the instruction memory cut
to one `BCall` and the `H` frame emptied. `decide` checks them quickly.
