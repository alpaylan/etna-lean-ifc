# IFC/OpBCall_6 claims

The mutation changes only the PC label of `OpBCall`. Base: `≪ TRUE , JOIN Lab2 LabPC , JOIN Lab1 LabPC ≫`
(the new PC label is `Ll ⊔ LPC`, where `Ll` is the target's label). Buggy: `≪ TRUE , JOIN Lab2 LabPC , LabPC ≫`
(the new PC label is the old one, `LPC`, and `Ll` is ignored). The side condition (`TRUE`) and the pushed frame's
return label (`K ⊔ LPC`) are the same in both tables. Both tables step on exactly the same inputs, and the
results differ only in the new PC label.

b: x = Var lab st1 st2 is in b when st1's PC label flows to lab (the PC is observable). Both states' current
instruction must be `BCall r1 r2 _` with the same r1 and r2. Register r2 must hold a label value (`Vlab`) in
both states, and register r1 an integer (`Vint`, the call target) in both states. r1's label in st1 must not
flow to lab (the target is secret), and the two integer call targets must differ.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness` (`Claims.lean`) | Valid + member. `highCallTargetsDiffer_true` unpacks b: both states are at a `BCall r1 r2 _`, with `Vint a1 @ l1` / `Vint a2 @ _` in r1, `Vlab` in r2, and `a1 ≠ a2`. Under the buggy table both calls step (`fstep_Sb_BCall`) to PC `PAtm a_i LPC_i`. st1's PC is observable, so `propSSNI_smart` takes the "st1 low" branch and answers `some (indist lab st1' st2' && …)`. The PC label of st1' is still `LPC1`, which is observable, so `indist` needs `PAtm a1 LPC1 = PAtm a2 LPC2`. That fails because `a1 ≠ a2` (`indist_bcallState_false`, one `simp`). The proof does not use the high label of the target, `indist lab st1 st2`, or well-formedness. Valid is used only for the precondition `if` of `propSSNI_smart`. `bs_witness`: observer `L`, PC `L`, targets `0 @ H` vs `1 @ H`; `some false`, checked by `decide`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: observer `L`, st1 = st2 = `St [BCall 0 1 0] ∅ (ST []) [Vint 0 @ H, Vlab L @ L] (PAtm 0 L)`. It is Valid, and outside b because the targets are equal. The buggy PC is `PAtm 0 L`, the base PC `PAtm 0 H`. Checked by `decide`. |
| FS quantified | exact footprint, PROVED; a clean pure input condition, **not** a control-flow footprint | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x` for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `member_changed`; witnesses `wCollateral_collateral`, `wHighPC_collateral` | `unchanged x = !bcallChanged st1 && !bcallChanged st2`. `bcallChanged st` holds when st is at a `BCall r1 r2 _`, `registerContent regs r1 = some (Atm (Vint _) Ll)`, `registerContent regs r2 = some (Atm (Vlab _) _)`, and `flows Ll LPC = false`. It reads the instruction at the PC, the two operand registers' shapes, the target label and the PC label, and does not replay the machine. Per state: `fstep_eq_iff_not_bcallChanged` (`Ll ⊔ LPC = LPC ↔ Ll ⊑ LPC`, `join_eq_right_iff`). Footprint vs b: **b ⊆ ¬r** without needing Valid (`member_changed`: st1's `LPC ⊑ obs` and `Ll ⋢ obs` give `Ll ⋢ LPC`, by `flows_trans`). **¬r ∖ b ≠ ∅**. All witnesses found there are **collateral change**: `wCollateral_collateral` (observable PC `L`, equal secret targets, PC label `L` kept instead of `H`; P holds) and `wHighPC_collateral` (non-observable PC `M1`, target `H`, `M1` kept instead of `H`; P holds). No **predicate incompleteness** witness (Valid, ¬b, ¬P) was found. The blind checker also reports 0 misses. This is not a claim that b is complete. Informally: when st1's PC is high, the buggy PC stays high and cropTop drops the high pushed frame. When st1's PC is low, an observer at a label where the old PC is observable already saw the registers as roots, so the buggy step adds no new roots. There is no base-only direction: both tables step on the same inputs. |

effort: shared step lemmas `Step.lean` 68 non-blank lines (`Sb`/`Sf`, the two `run_tmr` BCall facts by `rfl`,
`bcallState`, `fstep_Sb_BCall`, `fstep_Sf_BCall`, `fstep_eq_of_not_BCall`, `join_eq_right_iff`). BS: 78 non-blank
lines (`BS.lean`: `regInt_some` / `regIsLab_true` 13, `highCallTargetsDiffer_true` 27, `indist_bcallState_false` 7,
`bug_soundness` 20, docs included), plus about 10 lines for `bs_witness` in `Claims.lean`. FS + quantification:
101 non-blank lines (`FS.lean`: footprint and exactness ≈ 50, `member_changed` 17, witnesses ≈ 25, docs included).
FC: 10 lines in `Claims.lean`. BS/FS use Lib correctness? **no**. BS uses only the shared `Step.lean`, with no
Lib lemma beyond what `Step.lean` imports. FS uses only the lattice (`flows_trans`) and `Step.lean`. Neither uses
`ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or the `Lib/Indist.lean` eliminators. The witnesses
are checked by `decide` on the actual `well_formed`/`indist`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpBCall_6.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_6.wHighPC_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. OUTCOME.md predicted that getting from `indist` to equal imem, PC and register labels would
be hard. That step is not needed. b states both instruction lookups and both operand shapes explicitly, and the
contradiction comes from st1''s own PC label (still `LPC1`, observable) together with `a1 ≠ a2`. That alone makes
`st_pc st1' == st_pc st2'` false, whatever `LPC2` is. Unfolding `fstep` on `BCall` is one `simp only` once the two
`run_tmr` facts (by `rfl`) are stated. The only fiddly part was the nesting of the `&&` conjunction when
destructuring `highCallTargetsDiffer`.
