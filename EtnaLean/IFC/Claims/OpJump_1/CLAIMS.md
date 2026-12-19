# IFC/OpJump_1 claims

b: both states are about to run a `Jump` through a register that holds an integer, and either
(a) the two jump targets differ, or (b) the observer at `lab` can tell apart the two states'
registers or their full stacks (the parts `indist` compares only when the PC is observable).

Mutation: the `Jump` rule's new PC label is `BOT` (buggy) instead of `JOIN LabPC Lab1` (base).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` | The buggy Jump sets both new PC labels to `bot`, which is observable at every label (`isLow_bot`). So `propSSNI_smart` reaches `some (indist lab st1' st2' && …)` from both a low first PC and (through the high→low branch, with st2' low as well) a high one. `indist` of the results takes its low-PC branch, which compares `PAtm a1 bot == PAtm a2 bot`, `indist_stack` and `indist_list indist_atom` on the unchanged stacks and registers. b's disjunction falsifies exactly one of those conjuncts. Valid is used only to get past the precondition `if`, and well-formedness of the results is never needed. |
| FC | PROVED | `fix_correctness` (via `Pf_holds`) | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` holds for every x; `IFC.Sf.rules` is `default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` | Witness `fsWitness`: observer `L`, one state against itself, `St [Jump 0] ∅ (ST []) [0@H] (PAtm 0 L)`. It is not a member (the two states are equal), but Sb gives the PC `0@L` and Sf gives `0@H`. Checked by `decide`. |
| FS quantified | exact footprint, clean (pure input condition) | `Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`, `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`, `member_changed`, `collateral_witness`, `incompleteness_wf_witness`, `incompleteness_bret_witness`, `incompleteness_not_P` | **Footprint.** ¬r = `changed x`: some state's instruction is `Jump r`, register r holds `Vint _ @ l`, and `pc_lab ⊔ l ≠ bot` (`jumpRaisesPC`). The buggy label `bot` and the base label `pc_lab ⊔ l` differ exactly then. `Sb x = Sf x ↔ ¬ changed x` holds for every x; Valid is not even needed. **Factoring.** P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so P holds outside the footprint (`P_of_not_changed`). **Relation to b.** **b ⊆ ¬r** on valid inputs (`member_changed`), derived from BS + `P_of_not_changed`, so it uses FC. **¬r ∖ b** contains both kinds: (1) **collateral change**: `collateral_witness` (`fsWitness`) is Valid, not a member and changed, with P = `some true`. (2) **predicate incompleteness**, in the two shapes OUTCOME.md predicted. (2a) `incompleteness_wf_witness`: observer `L`, `St [Jump 0] {H-stamped frame} (ST []) [0@L, ptr(0,H)@L] (PAtm 0 H)` against itself, with P = `some false`. The lowered PC makes the registers roots at `L`, and they reach an `H`-stamped frame, so this is a well-formedness failure. (2b) `incompleteness_bret_witness`: high PCs over `[Jump 0, BRet]` with the same one-frame stack returning to `5@L`. st1 is at the Jump and st2 at the BRet, so b does not apply. Both steps lower the PC, the results differ in PC and stack, and P = `some false`. No projection or refinement was used: the base PC label `pc_lab ⊔ l` needs the input's PC and register labels, and the buggy output keeps neither. |

effort: BS ≈ 80 lines (`bug_soundness` 30 + `isLow_bot` 1; step helpers `Sb`, `jumpAtom`,
`run_tmr_jump_Sb`, `jumpAtom_eq_some`, `jumpTarget_eq_some`, `fstep_jump_Sb` ≈ 50, doc comments
included). FS (+ quant) ≈ 150 lines: refutation witness 13; step helpers `Sf`,
`run_tmr_jump_Sf`, `fstep_jump_Sf`, `fstep_Sb_eq_Sf_of_jumpAtom_none` ≈ 30; footprint,
factoring, b ⊆ ¬r, collateral witness and the two incompleteness witnesses ≈ 105, doc comments
included.
BS/FS uses Lib correctness? BS: no. It uses only the definitions, with no Lib lemma at all. FS
and its footprint: no. They use only the definitions plus `rfl` per instruction off the Jump
branch. The extras `P_of_not_changed` and `member_changed` use `ssni_smart_correct` through
`Pf_holds`.

axioms:
```
'IFC.Claims.OpJump_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.incompleteness_wf_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.incompleteness_bret_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_1.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little; it went as OUTCOME.md predicted. The structure follows the sibling
OpJump_3, which has the same shape with a different buggy PC label.
- BS case-splits on the first PC's observability. Both branches end in the same
  `indist … = false`, because the buggy PC `bot` is low at every observer.
- b's `jumpTarget` drops the register label, so a labelled variant `jumpAtom` and the bridge
  `jumpTarget_eq_some` were needed.
- A first attempt at a `map` equation between the two helpers failed: `split` only splits one
  side's match.
- The witnesses, including `well_formed` with its fuelled reachability and the BRet step, all go
  through kernel `decide`.

Files: `Step.lean` (S, the Jump step under both tables, agreement off the Jump branch),
`Claims.lean` (the claims, footprint, witnesses), `Axioms.lean`.
