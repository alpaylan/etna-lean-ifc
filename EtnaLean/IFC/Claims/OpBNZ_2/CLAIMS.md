# IFC/OpBNZ_2 claims

b: st1's PC is not observable at `lab`. Both states' current instruction is `BNZ n r`, and in
each state the condition register `r` holds an integer whose label (k1, k2) is observable at
`lab`. On top of that, something the observer cannot see while the PC is high differs between the
two states: the register files are not `indist_list indist_atom`, or the stacks are not
`indist_stack`, or k1 ≠ k2.

Mutation: the `BNZ` rule's new PC label is `Lab1` (buggy) instead of `JOIN Lab1 LabPC` (base).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` | the buggy BNZ lowers both PCs to the observable condition labels k1, k2 (`fstep_bnz_Sb`: only the PC changes, to `(if m == 0 then j+1 else j+n)@k`). `propSSNI_smart` takes its high→low branch with both results low, and `indist` of the results is false because `hiddenPartsDiffer` names a failing conjunct of its low-PC branch (registers, stacks, or the PC atoms `PAtm _ k1 ≠ PAtm _ k2`), whatever the new PC indices. Valid is used only to get past the precondition `if`; well-formedness of the results is never needed (`indist … && _ = false`). |
| FC | PROVED | `fix_correctness` (via `Pf_holds`) | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `IFC.Sf.rules` is `default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` | witness `fsWitness`: observer `L`, one state against itself, `St [BNZ 1 0] ∅ (ST []) [0@L] (PAtm 0 H)`. Not a member (states equal), but Sb gives PC `1@L`, Sf gives `1@H`. Checked by `decide`. |
| FS quantified | exact footprint, clean (pure input condition) | `Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`, `member_changed`, `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`, `collateral_witness`, `incompleteness_pc_witness`, `incompleteness_wf_witness` | ¬r = `changed x`: some state's instruction is `BNZ n r` with register r = `Vint _ @ k` and `pc_lab ⋢ k` (`bnzLowersPC`, using Pred's `bnzCondLabel`; buggy `k` vs base `k ⊔ pc_lab` differ iff `pc_lab ⋢ k`). `Sb x = Sf x ↔ ¬ changed x` for every x (Valid not even needed). Relation to b: **b ⊆ ¬r** (`member_changed`: a hidden PC label cannot flow to an observable condition label). Factoring: P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so outside the footprint P holds (`P_of_not_changed`): every failure of P lies in ¬r. ¬r ∖ b contains both **collateral change** (`collateral_witness`: `fsWitness`, Valid, not a member, changed, P = `some true`) and **predicate incompleteness**, of both kinds OUTCOME.md predicted: (1) `incompleteness_pc_witness`: observer `L`, imem `[BNZ 1 0, BNZ 1 0]`, regs `[0@L]`, empty memory and stack, PCs `0@H` vs `1@H`; Valid, not a member (registers, stacks and condition labels agree), P = `some false` because the new PCs are `1@L` vs `2@L`; (2) `incompleteness_wf_witness`: `St [BNZ 1 0] {H-stamped frame} (ST []) [0@L, ptr(0,H)@L] (PAtm 0 H)` against itself; Valid, not a member, P = `some false` because the lowered PC makes the registers roots at `L` and they reach an `H`-stamped frame (a well-formedness failure). No projection or refinement was used: the base PC label `k ⊔ pc_lab` needs the input's PC label, which the buggy output does not keep. |

effort: BS ≈ 72 lines (`lowBnzConds_eq_some` 15 + `bug_soundness` 33 in `Claims.lean`; step
helpers `Sb`, `run_tmr_bnz_Sb`, `bnzCondLabel_eq_some`, `fstep_bnz_Sb` ≈ 24 in `Step.lean`);
FS (+ quant) ≈ 160 lines (refutation witness 12; step helpers `Sf`, `run_tmr_bnz_Sf`,
`fstep_bnz_Sf`, `fstep_Sb_eq_Sf_of_bnzCondLabel_none` ≈ 30; footprint, b ⊆ ¬r, factoring,
collateral and two incompleteness witnesses ≈ 115, doc comments included).
BS/FS uses Lib correctness? BS: no (only the definitions; no Lib lemma at all). FS: no for the
refutation and footprint (only `IFC.Lib.flows_trans` from `Lib/Lattice.lean`, in
`member_changed`); `P_of_not_changed` (an extra, not one of the three claims) uses
`ssni_smart_correct` through `Pf_holds`.

axioms:
```
'IFC.Claims.OpBNZ_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.incompleteness_pc_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.incompleteness_pc_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.incompleteness_wf_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_2.incompleteness_wf_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little; the structure is the same as OpJump_3 (a PC-label rule that drops
`LabPC`). The only BNZ-specific point is that the new PC index depends on the branch outcome; BS
sidesteps it by proving `indist` false for all new indices `p1 p2` (b's disjuncts never mention
the index), and FS's footprint does not need it because both tables compute the same index.
Unfolding `member` goes through two helper matches (`lowBnzConds`, `bnzCondLabel`), handled by
two small inversion lemmas. Witnesses (including `well_formed` with its fuelled reachability) go
through kernel `decide`.

Files: `Step.lean` (S, the BNZ step under both tables, agreement off the BNZ branch),
`Claims.lean` (the claims), `Axioms.lean`.
