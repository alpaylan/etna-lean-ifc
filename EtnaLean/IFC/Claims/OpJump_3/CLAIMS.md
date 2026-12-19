# IFC/OpJump_3 claims

b: st1's PC is hidden from the observer `lab`. Both states' instruction is `Jump r` (r may differ
between them), register r holds an integer address at a label `lab` can see, and the two states
differ in something an observable PC would expose: the jump registers' (address, label) pairs,
the stacks (`indist_stack`), or the register files (`indist_list indist_atom`).

Mutation: the `Jump` rule's new PC label is `Lab1` (buggy) instead of `JOIN LabPC Lab1` (base).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` | the buggy Jump lowers both PCs to the observable register labels; `propSSNI_smart` takes its high→low branch with both results low, and `indist` of the results is false because `lowViewDiffers` names a failing conjunct of its low-PC branch. Valid is used only to get past the precondition `if`; well-formedness of the results is never needed (`indist … && _ = false`). |
| FC | PROVED | `fix_correctness` (via `Pf_holds`) | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `IFC.Sf.rules` is `default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` | witness `fsWitness`: observer `L`, one state against itself, `St [Jump 0] ∅ (ST []) [0@L] (PAtm 0 M1)`. Not a member (states equal), but Sb gives PC `0@L`, Sf gives `0@M1`. Checked by `decide`. |
| FS quantified | exact footprint, clean (pure input condition) | `Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`, `member_changed`, `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`, `collateral_witness`, `incompleteness_witness` | ¬r = `changed x`: some state's instruction is `Jump r` with register r = `Vint _ @ l` and `pc_lab ⋢ l` (`jumpLowersPC`; buggy `l` vs base `pc_lab ⊔ l` differ iff `pc_lab ⋢ l`). `Sb x = Sf x ↔ ¬ changed x` for every x (Valid not even needed). Relation to b: **b ⊆ ¬r** (`member_changed`: a hidden PC label cannot flow to an observable register label). Factoring: P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so outside the footprint P holds (`P_of_not_changed`): every failure of P lies in ¬r. ¬r ∖ b contains both **collateral change** (`collateral_witness`: `fsWitness`, Valid, not a member, changed, P = `some true`) and **predicate incompleteness** (`incompleteness_witness`: observer `L`, `St [Jump 0] {H-stamped frame} (ST []) [0@L, ptr(0,H)@L] (PAtm 0 H)` against itself, Valid, not a member, P = `some false` because the lowered PC makes the registers roots at `L` and they reach an `H`-stamped frame: a well-formedness failure, the gap OUTCOME.md predicted). No projection or refinement was used: the base PC label `pc_lab ⊔ l` needs the input's PC label, which the buggy output does not keep. |

effort: BS 55 lines (`bug_soundness` 32 + step helpers `Sb`, `run_tmr_jump_Sb`,
`jumpRegister_eq_some`, `fstep_jump_Sb` 23); FS (+ quant) ≈ 135 lines (refutation witness 12;
step helpers `Sf`, `run_tmr_jump_Sf`, `fstep_jump_Sf`, `fstep_Sb_eq_Sf_of_jumpRegister_none` 28;
footprint, b ⊆ ¬r, factoring, collateral and incompleteness witnesses ≈ 95, doc comments included).
BS/FS uses Lib correctness? BS: no (only the definitions; no Lib lemma at all). FS: no for the
footprint and refutation (only `IFC.Lib.flows_trans` from `Lib/Lattice.lean`, in `member_changed`);
`P_of_not_changed` (an extra, not one of the three claims) uses `ssni_smart_correct` through
`Pf_holds`.

axioms:
```
'IFC.Claims.OpJump_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_3.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. Mostly Lean simp plumbing: `isLow` is an `abbrev`, so hypotheses
mentioning it need unfolding before simp can use them as rewrites. Unfolding `indist` in the same
`simp` call as the precondition hypothesis rewrote the hypothesis's pattern away, so the
precondition is discharged first and `indist` of the results is proved false separately. That
the tables agree off the `Jump` branch is `rfl` per instruction after unfolding `fstep`. The
witnesses (including `well_formed` with its fuelled reachability) all go through kernel `decide`.

Files: `Step.lean` (S, the Jump step under both tables, agreement off the Jump branch),
`Claims.lean` (the claims), `Axioms.lean`.
