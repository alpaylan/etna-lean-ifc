# IFC/OpBCall_5 claims

The mutation changes only the PC label of `OpBCall`. Base: `≪ TRUE , JOIN Lab2 LabPC , JOIN Lab1 LabPC ≫`
(the new PC label is `Ll ⊔ LPC`). Buggy: `≪ TRUE , JOIN Lab2 LabPC , Lab1 ≫` (the new PC label is
the target's label `Ll`, and `LPC` is ignored). The side condition (`TRUE`) and the pushed frame's
return label (`K ⊔ LPC`) are the same in both tables. Both tables step on exactly the same
inputs, and the results differ only in the new PC label.

b: st1's PC is not observable at the observer label `obs`. Both states are at a `BCall ra rl _`
(each at its own PC). In each state, `ra` holds an integer target whose atom label is observable
at `obs`, and `rl` holds a label value. The two states also differ in something an observer would
see once their PCs are observable: the (target, target label) pairs differ, or the register files
are not `indist_list indist_atom obs`, or the stacks are not `indist_stack obs`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness` (`Claims.lean`) | Valid + member. Under the buggy table both `BCall`s step (`fstep_Sb_BCall`) to a PC at the observable target label `Ll`. `propSSNI_smart` takes the "st1 high, st1' low, st2' low" branch and answers `some (indist obs st1' st2' && …)`. With observable PCs, `indist` needs equal PCs (the targets), related registers (unchanged by the call) and related stacks, which are the input stacks with one frame pushed on each. `indist_list_cons` reduces those to the input stacks. Any of b's three differences makes `indist` false (`indist_bcallState_false`). The pushed frames do not matter, and neither `indist obs st1 st2` nor "st2 is high" is used. Valid is used only for the precondition `if` of `propSSNI_smart`. `bs_witness`: targets `0` vs `1`, PC `H`, observer `L`; `some false`, checked by `decide`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: observer `L`, st1 = st2 = `St [BCall 0 1 0] ∅ (ST []) [Vint 0 @ L, Vlab L @ L] (PAtm 0 H)`. It is Valid, and outside b because nothing differs. The buggy PC becomes `PAtm 0 L` and the base PC `PAtm 0 H`. Checked by `decide`. |
| FS quantified | exact footprint, PROVED; a clean pure input condition, **not** a control-flow footprint | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x` for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `member_changed`; witnesses `wCollateral_collateral`, `wLowPC_collateral`, `wIncomplete_incomplete` | `unchanged x = !bcallChanged st1 && !bcallChanged st2`. `bcallChanged st` holds when st is at a `BCall r1 r2 _`, `registerContent regs r1 = some (Atm (Vint _) Ll)`, `registerContent regs r2 = some (Atm (Vlab _) _)`, and `flows LPC Ll = false`. It reads the instruction at the PC, the two operand registers' shapes and labels, and the PC label, and does not replay the machine. Per state: `fstep_eq_iff_not_bcallChanged` (`Ll ⊔ LPC = Ll ↔ LPC ⊑ Ll`, `join_eq_left_iff`). Footprint vs b: **b ⊆ ¬r**, without needing Valid (`member_changed`: st1's `LPC ⋢ obs` and `Ll ⊑ obs` give `LPC ⋢ Ll`). **¬r ∖ b ≠ ∅**, and it splits into: (i) **collateral change**: `wCollateral_collateral` (high PC `H` lowered to `L`, identical states, P holds) and `wLowPC_collateral` (observer `M1`, observable PC `M1` lowered to target label `L`, P holds); (ii) **predicate incompleteness**: `wIncomplete_incomplete`. In that witness, `wCollateral` gets a third register holding a pointer `@ L` to block `(0, H)`. Before the call the PC is `H`, so at `L` the registers are not roots and the state is well formed. After the buggy call the PC is `L`, the pointer is an `L`-root reaching a frame stamped `H`, so st1' is not `well_formed`. The input is Valid, outside b, and ¬P. This is the failure mode OUTCOME.md predicted ("b also misses inputs … where only well-formedness fails"). There is no base-only direction: both tables step on the same inputs. |

effort: shared step lemmas `Step.lean` 68 non-blank lines (`Sb`/`Sf`, the two `run_tmr` BCall facts by `rfl`, `bcallState`, `fstep_Sb_BCall`, `fstep_Sf_BCall`, `fstep_eq_of_not_BCall`, `join_eq_left_iff`). BS: 82 non-blank lines (`BS.lean`: `lowTargetBCall_some` 19, `indist_bcallState_false` 19, `bug_soundness` 30, docs included), plus about 10 lines for `bs_witness` in `Claims.lean`. FS + quantification: 115 non-blank lines (`FS.lean`: footprint and exactness ≈ 50, `member_changed` 18, witnesses ≈ 45, docs included). FC: 10 lines in `Claims.lean`. BS/FS use Lib correctness? **no**. BS uses only `Lib/Lists.lean`'s `indist_list_cons` and the shared `Step.lean`. FS uses only the lattice (`flows_trans`) and `Step.lean`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or the `Lib/Indist.lean` eliminators. The witnesses are checked by `decide` on the actual `well_formed`/`indist`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBCall_5.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.wLowPC_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_5.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The three steps OUTCOME.md expected to be hard were easier, or not
needed at all:
- (1) "indist with st1 high forces st2 high" is not needed. b already says both targets are low,
  so both results have observable PCs and the branch of `propSSNI_smart` is fixed.
- (2) Unfolding `fstep` on `BCall` is one `simp only` once the two `run_tmr` facts are stated.
  Those facts are `rfl`: the `#v[Ll, K][i]` projections reduce definitionally.
- (3) The pushed frames do not need to be shown high. `indist_list` on two conses is
  `frame-related && tails-related` (`indist_list_cons`), so unrelated input stacks already make
  the result stacks unrelated.

The only fiddly parts were Lean details. `indist_bcallState_false` needed its implicit
arguments pinned before use, and `(a1, Ll1) != (a2, Ll2)` had to be turned into
`PAtm a1 Ll1 ≠ PAtm a2 Ll2`.
