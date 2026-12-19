# IFC/OpBNZ_1 claims

b: both states are about to run a `BNZ n r` whose condition register holds an integer, and
either (A) st1's PC is observable at `lab`, the condition label K is not (`isHigh K lab`), the
two conditions disagree on being zero, and `n ≠ 1`; or (B) st1's PC is not observable and the
two states' registers or full stacks are distinguishable at `lab`.

Mutation: the `BNZ` rule's new PC label is `BOT` = `L` (buggy) instead of `JOIN Lab1 LabPC`
= `K ⊔ LPC` (base).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | both buggy steps give PC label `L`, which flows to every label. (A) `indist` with an observable st1 PC gives equal instruction memories and PCs (`indist_low_imem_pc`), so both run the same `BNZ n` at the same index; differing zero tests and `n ≠ 1` give different targets (`bnzTarget_ne`), and `indist` of the results fails on the PC. (B) `propSSNI_smart` takes the high→low branch with both results low; `BNZ` keeps registers and stack, so `indist` of the results fails on the conjunct b names. Valid is used for the precondition `if` and (in A) for `indist`; well-formedness of the results is never needed. The hypothesis `isHigh K lab` of case (A) is not used. |
| FC | PROVED | `fix_correctness` (via `Pf_holds`) | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `IFC.Sf.rules` is `default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` | witness `fsWitness`: observer `L`, one state against itself, `St [BNZ 1 0] ∅ (ST []) [0@L] (PAtm 0 M1)`. Not a member (states equal), but Sb gives PC `1@L`, Sf gives `1@M1`. Checked by `decide`. |
| FS quantified | exact footprint, clean (pure input condition) | `Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`, `member_changed`, `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`, `collateral_witness`, `incompleteness_wf_witness`, `incompleteness_target_witness`, `incompleteness_not_P` | ¬r = `changed x`: some state's instruction is `BNZ n r` with register r = `Vint _ @ K` and `K ≠ L ∨ pc_lab ≠ L` (`bnzPCLabelChanges`; buggy `L` vs base `K ⊔ LPC` differ iff not both are `L`). `Sb x = Sf x ↔ ¬ changed x` for every x (Valid not needed). Relation to b: **b ⊆ ¬r** (`member_changed`: in (A) `isHigh K lab` forces `K ≠ L`, in (B) a hidden PC label is not `L`). Factoring: P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so outside the footprint P holds (`P_of_not_changed`): every failure of P is in ¬r. ¬r ∖ b contains **collateral change** (`collateral_witness`: `fsWitness`, Valid, not a member, changed, P = `some true`) and **predicate incompleteness**, both gaps OUTCOME.md predicted: (1) `incompleteness_wf_witness`: observer `L`, `St [BNZ 1 0] {H-stamped frame} (ST []) [0@L, ptr(0,H)@L] (PAtm 0 H)` against itself; after the lowered PC the registers are roots at `L` and reach the `H` frame, so `well_formed` fails, P = `some false`; (2) `incompleteness_target_witness`: observer `L`, `St [BNZ 2 0] ∅ (ST []) [0@H] (PAtm 0 H)` vs the same with `[1@H]`; registers and stacks agree at `L` (b's case B is false), but the targets `1` and `2` differ under the lowered PC, P = `some false`. No projection or refinement: the base PC label `K ⊔ LPC` needs input labels the buggy output does not keep. |

effort: BS ≈ 138 lines (`BS.lean` 108: `bug_soundness` 48 non-blank, helpers `indist_of_low`,
`indist_low_imem_pc`, `bnzTarget_ne`, `flows_L_any`, `is_low_pc_L`, `indist_of_pc_L` with doc
comments; plus the shared step helpers of `Step.lean` it uses, `run_tmr_bnz_Sb`,
`bnzOnInt_eq_some`, `bnzTarget`, `fstep_bnz_Sb`, ≈ 30). FS (+ quant) ≈ 180 lines (`FS.lean` 149
minus `Pf_holds`: refutation witness ≈ 12; footprint, b ⊆ ¬r, factoring, collateral and two
incompleteness witnesses, doc comments included; plus `Sb`/`Sf`, `run_tmr_bnz_Sf`, `fstep_bnz_Sf`,
`fstep_Sb_eq_Sf_of_bnzOnInt_none` from `Step.lean` ≈ 35).
BS/FS uses Lib correctness? BS: no (no Lib lemma at all; only the definitions). FS: no for the
refutation, footprint and b ⊆ ¬r (only definitions, `decide` on labels); `P_of_not_changed` (an
extra, not one of the three claims) uses `ssni_smart_correct` through `Pf_holds`.

axioms:
```
'IFC.Claims.OpBNZ_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.incompleteness_wf_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.incompleteness_target_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_1.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. Lean plumbing only: `indist_of_low` with an implicit state could not be
unified against `isLow L lab` (the PC label is behind `pc_lab (st_pc _)`), so a version for a
concrete `PAtm j L` PC (`indist_of_pc_L`) was needed; the instruction lookups of the two states
had to be unfolded to `instr_lookup im pc` before the equal PCs from `indist` could identify the
two `BNZ`s; and the zero-test case split was done on the Booleans `m == 0` before `omega`. That
the tables agree off the `BNZ` branch is `rfl` per instruction after unfolding `fstep`. The
witnesses (including `well_formed`) all go through kernel `decide`.

Files: `Step.lean` (S, the `BNZ` step under both tables, agreement off the `BNZ` branch),
`BS.lean`, `FS.lean` (FS refutation, footprint, factoring, witnesses, `Pf_holds`), `Claims.lean`
(entry point, FC), `Axioms.lean`.
