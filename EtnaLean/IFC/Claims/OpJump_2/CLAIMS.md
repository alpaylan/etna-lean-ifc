# IFC/OpJump_2 claims

b: the observer can see st1's PC (`isLow (pc_lab pc1) lab`), the instruction at that PC is
`Jump r`, register r holds an integer in both states, its label in st1 is not observable at
`lab`, and the two integers (the jump targets) differ. In short: a jump from a public PC to a
secret target address on which the two states disagree.

Mutation: the `Jump` rule's new PC label is `LabPC` = `LPC` (buggy) instead of
`JOIN LabPC Lab1` = `LPC ⊔ l` (base; `l` the target register's label).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | `indist` with an observable st1 PC gives equal instruction memories and PCs (`indist_low_imem_pc`), so st2 runs the same `Jump r` from the same PC `j@LPC`; both buggy steps succeed (both registers hold integers) and give `PAtm a1 LPC` and `PAtm a2 LPC` (`fstep_jump_Sb`). `propSSNI_smart` takes the observable-PC branch, and `indist` of the results is false on the PCs since `a1 ≠ a2`. Valid is used for the precondition `if` and for `indist`; well-formedness of the results is never needed. The conjunct `isHigh l1 lab` is not used. |
| FC | PROVED | `fix_correctness` (via `Pf_holds`) | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `IFC.Sf.rules` is `default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` | witness `fsWitness`: observer `L`, one state against itself, `St [Jump 0] ∅ (ST []) [0@H] (PAtm 0 L)`. Not a member (equal targets), but Sb gives PC `0@L`, Sf gives `0@H`. Checked by `decide`. |
| FS quantified | exact footprint, clean (pure input condition) | `Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`, `member_changed`, `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`, `collateral_witness` | ¬r = `changed x`: some state's instruction is `Jump r` with register r = `Vint _ @ l` and `l` does not flow to that state's PC label (`jumpPCLabelChanges`; buggy `LPC` vs base `LPC ⊔ l` differ iff `¬ l ⊑ LPC`, `eq_join_iff_flows`). `Sb x = Sf x ↔ changed x = false` for every x (Valid not needed). Relation to b: **b ⊆ ¬r** (`member_changed`: `l1 ⊑ LPC ⊑ lab` would contradict `isHigh l1 lab`, by `flows_trans`). Factoring: P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so outside the footprint P holds (`P_of_not_changed`): every failure of P is in ¬r. ¬r ∖ b contains **collateral change** (`collateral_witness`: `fsWitness`, Valid, not a member, changed, P = `some true`). No predicate-incompleteness witness was found in ¬r ∖ b (OUTCOME.md argues there is none: a high PC stays high under the buggy rule, and a low PC with equal targets gives identical results), but completeness of b is not claimed or proved. No projection or refinement: the base PC label `LPC ⊔ l` needs the register label, which the buggy output keeps only in the register file (a refinement r reading the register at the old instruction is not available from the output, whose PC has moved). |

effort: BS ≈ 90 lines (`BS.lean` 68: `bug_soundness` 36 non-blank, helpers `indist_of_low`,
`indist_low_imem_pc` with doc comments; plus the step helpers of `Step.lean` it uses,
`run_tmr_jump_Sb`, `jumpReg_eq_some`, `intReg_eq_some`, `fstep_jump_Sb`, ≈ 25). FS (+ quant)
≈ 170 lines (`FS.lean` 119 minus `Pf_holds`: refutation witness ≈ 10; footprint, b ⊆ ¬r,
factoring and collateral witness, doc comments included; plus `Sb`/`Sf`, `jumpAtom`,
`run_tmr_jump_Sf`, `jumpAtom_eq_some`, `fstep_jump_Sf`, `fstep_Sb_eq_Sf_of_jumpAtom_none` from
`Step.lean` ≈ 55).
BS/FS uses Lib correctness? BS: no (no Lib lemma at all; only the definitions). FS: no for the
refutation, footprint and b ⊆ ¬r (only definitions, `decide` on labels, and the lattice lemma
`IFC.Lib.flows_trans`); `P_of_not_changed` (an extra, not one of the three claims) uses
`ssni_smart_correct` through `Pf_holds`.

axioms:
```
'IFC.Claims.OpJump_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_2.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_2.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_2.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_2.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_2.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpJump_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The proof shape follows the sibling `BNZ`/`Jump` claims: unfolding
`fstep` on the `Jump` case is one `simp only` once the instruction lookup and register contents
are given as hypotheses, and `run_tmr` on the two `Jump` rules is `rfl`. The only plumbing was
destructuring the states only after extracting `indist`'s equal PCs and instruction memories, so
that st2's instruction lookup could be rewritten to st1's, and keeping b's helpers `jumpReg` /
`intReg` as the step's hypotheses (`jumpReg_eq_some`, `intReg_eq_some`). The tables agree off the
`Jump` branch by `rfl` per instruction after unfolding `fstep`. The witnesses (including
`well_formed`) go through kernel `decide`.

Files: `Step.lean` (S, the `Jump` step under both tables, agreement off the `Jump` branch),
`BS.lean`, `FS.lean` (FS refutation, footprint, factoring, collateral witness, `Pf_holds`),
`Claims.lean` (entry point, FC), `Axioms.lean`.
