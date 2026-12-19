# IFC/OpBinOp_2 claims

Mutation: the `BinOp` rule is `≪ TRUE , Lab1 , LabPC ≫` (buggy) instead of
`≪ TRUE , JOIN Lab1 Lab2 , LabPC ≫` (base). The result gets the first operand's label `L1`
only, not `L1 ⊔ L2`. The new PC label is `LPC` in both tables. Files: `Step.lean` (S under both
tables, through one generic `fstep_binOp`), `Member.lean` (b unpacked, operator lemma), `BS.lean`,
`FS.lean`, `Claims.lean` (FC, `P_of_not_changed`, top-level import), `Axioms.lean`.

b: st1's PC is observable at `lab`. The instruction there is `BinOp o r1 r2 r3` with r3 an
existing register. r1 holds an observable atom `v1@l1` and r2 an unobservable atom `a@l2` in st1
(`b@_` in st2). The second operands `a` and `b` have the type `o` needs and differ in a way `o`
does not absorb (`operandsDiffer`): BAdd with a ≠ b; BMult with v1 ≠ 0 and a ≠ b; BEq with
exactly one of a, b equal to v1; BFlowsTo with exactly one of a, b above v1; BJoin with v1 = l,
where l = L and a ≠ b, or l ∈ {M1, M2} and exactly one of a, b flows to l.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | Since st1's PC is observable, `Lib.indist_St_low` gives the same imem and PC and `indist_list` registers. So st2 is at the same `BinOp`, r1 holds the same `v1@l1` in st2 (`registerContent_low`), and r3 exists in st2 (`registerContent_exists`). `eval_binop_differ` turns `operandsDiffer o v1 a b` into `o v1 a = some c`, `o v1 b = some d` and `c ≠ d`. Both buggy steps run (`fstep_Sb_binOp`) and write `c@l1` and `d@l1` into r3. `l1` is observable, so the results' r3 atoms are distinguishable, `indist` of the results is `false`, and `propSSNI_smart` returns `some false`. Well-formedness of the results is never needed, because `indist` is the first conjunct. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` holds by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [BinOp BAdd 0 1 0] ∅ (ST []) [0@L, 0@H] (PAtm 0 L)`. It is not a member: the second operands are equal. Sb writes `0@L` into register 0, Sf writes `0@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness` | ¬r = `changed x`: some state is at `BinOp o r1 r2 r3` with `r1 = v1@L1` and `r2 = v2@L2`, `operandsFit o v1 v2` (the operator is defined), r3 existing, and `flows L2 L1 = false` (`binOpChanges`). The buggy label `L1` and the base label `L1 ⊔ L2` differ exactly then (`join_eq_left_iff`). The condition reads only the instruction at the PC and the three registers, and replays no recursion of S. **b ⊆ ¬r** (`member_changed`): a high `l2` cannot flow to a low `l1` (`Lib.flows_trans`). Factoring: P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so P holds outside the footprint (`P_of_not_changed`), and every failure of P lies in ¬r. ¬r ∖ b: **collateral change** is shown (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness**: I found no witness, and the blind report predicts none. I do not claim that b is complete. |

effort: BS 89 lines (`BS.lean`: `registerContent_low`, `registerContent_exists`, `fstep_Sb_binOp`,
`bug_soundness`, with doc comments). BS also uses `Member.lean` (80 lines: `val_eq_iff`,
`eval_binop_differ`, `member_spec`) and `Step.lean` (93 lines: `Sb`/`Sf`, `run_tmr_binOp_Sb`/`_Sf`,
`binOpRegs`, `fstep_binOp`, `registerUpdate_some`/`_none`, `registerContent_update`). FS (+ quant)
162 lines (`FS.lean`: the witness and its refutation, `operandsFit`, `binOpChanges`/`changed`,
`fstep_eq_iff`, `Sb_eq_Sf_iff`, the footprint theorems, `member_changed`, factoring, collateral
witness). FS also shares `Step.lean`, and `member_changed` uses `member_spec` and
`eval_binop_differ` from `Member.lean`. FC + `P_of_not_changed` take ≈ 20 lines (`Claims.lean`).

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_atom_iff`, `Lib.indist_option_some_some`, `Lib.indist_list_nth_error_Z`,
`Lib.indist_list_nth_error_Z_some`, `Lib.indist_list_length`, `Lib.nth_error_Z_some_iff`, and
(through `Step.lean`) `Lib.update_list_Z_eq` and `Lib.nth_error_Z_update`. FS uses only
`Lib.flows_trans` (in `member_changed`) and the same list lemmas through `Step.lean`. Neither uses
`ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC and the extra
`P_of_not_changed` (through `Pf_holds`) use `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpBinOp_2/Axioms.lean`):
```
'IFC.Claims.OpBinOp_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The sibling OpBinOp_4/OpLoad_4 patterns carried over.
- `fstep` on `BinOp`: one generic `fstep_binOp`, parametrised by the result label function `rl`
  (the buggy `buggyLabel L1 L2 = L1`, the base `join`). Both `run_tmr` facts hold by `rfl`. Explicit
  `cases` on the register contents, `eval_binop` and `registerUpdate` close the `do` chain.
- The per-operator lemma `eval_binop_differ`. BMult needs `Int.eq_of_mul_eq_mul_left`. BEq needs
  `val_eq v w = (v == w)` (`val_eq_iff`, with a case split on `Pointer`). The 64 BJoin label cases
  go through `cases … <;> decide`. In BEq and BFlowsTo, `cases` on a `Bool` term had to come
  after `revert h`, so that the hypothesis was rewritten too.
- In `fstep_eq_iff`, "the two updated register lists are equal ⇒ the labels are equal" is read
  off r3 after the update (`registerContent_update`), with no `List.set` injectivity lemma.
- No well-formedness reasoning was needed. Kernel `decide` checks the witnesses, including
  `well_formed`.
