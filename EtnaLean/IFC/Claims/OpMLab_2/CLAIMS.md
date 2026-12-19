# IFC/OpMLab_2 claims

b: st1's PC label is not observable at the observer label `lab`; both states are about to run
the same `MLab r1 r2` with its operands present in both (r1 holds a pointer into an existing
frame, r2 is a register index in range); and the two states differ at `lab` in something the high
PC was hiding: different PC addresses, distinguishable full stacks (`indist_stack`), or a
distinguishable register (`indist_atom`, or register files of different lengths) at an index
other than the destination r2.

Mutation: the `MLab` rule's new PC label is `BOT` = `L` (buggy) instead of `LabPC` (base). The
result label (`Lab1`, the pointer's label) and the side condition (`TRUE`) are the same.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | `mlabOperandsPresent` gives the pointer, the frame label and a successful register update in both states (`mlabOperandsPresent_some`), so both buggy steps succeed with PC label `L` (`fstep_mlab_Sb`). `propSSNI_smart` takes the high→low branch with both results low, and the low-PC `indist` of the results fails on what b names: `j1 + 1 ≠ j2 + 1`, the unchanged stacks, or a register other than r2 (`regsDifferOutside_update`: a difference outside the written index survives `update_list_Z`, by induction alongside `regsDifferOutside`'s running index). Valid is used only for the precondition `if`; well-formedness of the results is never needed. |
| FC | PROVED | `fix_correctness` (via `Pf_holds`) | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `IFC.Sf.rules` is `default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` | witness `fsWitness`: observer `L`, one state against itself, `St [MLab 0 0] ⟨[(L, [Fr L []])]⟩ (ST []) [ptr((0,L),0)@L] (PAtm 0 M1)`. Not a member (states equal), but Sb gives PC `1@L`, Sf gives `1@M1`. Checked by `decide`. |
| FS quantified | exact footprint, clean (pure input condition) | `Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`, `member_changed`, `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`, `collateral_witness`, `incompleteness_result_witness`, `incompleteness_wf_witness`, `incompleteness_instr_witness`, `incompleteness_not_P` | ¬r = `changed x`: some state's instruction is `MLab ra rd` with `mlabOperandsPresent st ra rd` (b's own operand condition, which is exactly "the step is not stuck": `mlabOperandsPresent_of_fstep`, `fstep_mlab_stuck`) and `pc_lab ≠ L` (`mlabPCLabelChanges`). `Sb x = Sf x ↔ ¬ changed x` for every x (Valid not needed). Relation to b: **b ⊆ ¬r** (`member_changed`: b's st1 runs an enabled `MLab` from a hidden PC, and a hidden PC label is not `L`). Factoring: P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so P holds outside the footprint (`P_of_not_changed`): every failure of P is in ¬r. ¬r ∖ b contains **collateral change** (`collateral_witness`: `fsWitness`, Valid, not a member, changed, P = `some true`) and **predicate incompleteness**, the three gaps OUTCOME.md predicted, each Valid, not a member, changed, P = `some false`: (1) `incompleteness_result_witness`: observer `L`, PC `H`, `MLab 0 0`, register 0 = `ptr@L` vs `ptr@M1`; nothing outside r2 differs, but the results `Vlab L @ L` and `Vlab L @ M1` differ under the lowered PC; (2) `incompleteness_wf_witness`: observer `L`, PC `H`, `MLab 0 1`, register 0 a pointer at `L` to an `H`-stamped frame, against itself; after the lowered PC the registers are roots at `L` and `well_formed` fails; (3) `incompleteness_instr_witness`: imem `[MLab 0 0, MLab 0 1]`, PCs `0@H` and `1@H` (different instructions, which b excludes); the results' PCs `1@L` and `2@L` differ. No projection or refinement: the base PC label `LabPC` is the input PC label, which the buggy output does not keep. |

effort: BS ≈ 145 lines (`BS.lean` 105: `bug_soundness` 34 non-blank, helpers
`regsDifferOutside_indist_false`, `regsDifferOutside_set`, `regsDifferOutside_update`,
`flows_L_any`, `indist_of_pc_L`, doc comments included; plus the step helpers of `Step.lean` it
uses, `run_tmr_mlab_Sb`, `registerUpdate_isSome_iff`, `registerUpdate_some`, `fstep_mlab_Sb`,
`mlabOperandsPresent_some`, ≈ 40). FS (+ quant) ≈ 215 lines (`FS.lean` 176 minus `Pf_holds`:
refutation witness ≈ 15; footprint, b ⊆ ¬r, factoring, collateral and three incompleteness
witnesses, doc comments included; plus `Sb`/`Sf`, `run_tmr_mlab_Sf`, `fstep_mlab_Sf`,
`mlabOperandsPresent_of_fstep`, `fstep_mlab_stuck` from `Step.lean` ≈ 45).
BS/FS uses Lib correctness? BS: no (only the basic list lemmas `Lib.update_list_Z_eq`,
`Lib.update_list_Z_some`, `Lib.indist_list_cons` of `Lib/Lists.lean`). FS: no for the
refutation, footprint and b ⊆ ¬r (definitions, `Lib/Lists.lean`, `decide`); `P_of_not_changed`
(an extra, not one of the three claims) uses `ssni_smart_correct` through `Pf_holds`.

axioms:
```
'IFC.Claims.OpMLab_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.incompleteness_result_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.incompleteness_wf_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.incompleteness_instr_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_2.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The only real lemma is that `regsDifferOutside lab r2 0` survives the
`MLab` register update: it is stated over `List.set` (from `Lib.update_list_Z_some`) with the
running `Int` index `i` and the written `Nat` offset `n` tied by `skip = i + n`, and its `n = 0`
case falls back to "a difference outside `skip` is a difference" for the tails. Lean plumbing:
`omega` did not use hypotheses about a `regId` (an `abbrev` for `Int`) until the lemma was stated
over `Int`; unfolding `fstep` on the `MLab` branch inside an `↔` with `simp` either looped
(`eq_comm`) or timed out, so the footprint proof instead splits on `mlabOperandsPresent` and uses
the closed-form step lemmas (`fstep_mlab_Sb`/`Sf`) or the stuck lemma (`fstep_mlab_stuck`, any
table). That the tables agree off the `MLab` branch is `rfl` per instruction after unfolding
`fstep`. The witnesses (including `well_formed`) all go through kernel `decide`.

Files: `Step.lean` (S, the `MLab` step under both tables, stuck without operands), `BS.lean`,
`FS.lean` (FS refutation, footprint, factoring, witnesses, `Pf_holds`), `Claims.lean` (entry
point, FC), `Axioms.lean`.
