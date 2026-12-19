# IFC/OpBinOp_1 claims

Mutant: the `BinOp` rule is `≪ TRUE , BOT , LabPC ≫` (base: `≪ TRUE , JOIN Lab1 Lab2 , LabPC ≫`).
The step labels the result `L`, whatever the operand labels, and changes nothing else.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: st1's PC is observable at `lab` and points to `BinOp o r1 r2 r3`, and r3 exists. At least one
operand register has a label `lab` cannot see. The operands have the types `o` needs in both
states, and they differ between the states in a way the operation cannot hide:
- BAdd: exactly one operand differs, or r1 = r2 and its value differs.
- BMult: exactly one operand differs and the other is nonzero, or r1 = r2 with values that differ
  in absolute value.
- BEq (r1 ≠ r2): one operand is fixed, the other differs, and it equals the fixed one in exactly
  one state.
- BJoin (r1 ≠ r2): one operand is `L` in both states and the other differs.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | `indist` at the low PC gives the same imem and PC and register lists of equal length (`Lib.indist_St_low`, `Lib.indist_list_length`), so both states run the same `BinOp`. `operandsSeparate_results`: `eval_binop` succeeds in both states and the results differ. This uses x+x injective, `Nat.mul_self_inj` on `natAbs`, `Int.eq_of_mul_eq_mul_left/right`, `join_bot_left/right`, and `val_eq_iff`. The buggy step writes both results labelled `L`, so `regs_not_indist` makes `indist` of the two results false at r3, and `propSSNI_smart` returns `some false`. The `regHidden` conjunct is not used. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s`, with `s = St [BinOp BAdd 0 0 0] ∅ (ST []) [Vint 0 @ H] (PAtm 0 L)`. Nothing varies, so it is not a member. The buggy result in r0 is `Vint 0 @ L`, the base result is `Vint 0 @ H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `BinOp o r1 r2 r3` that runs (`eval_binop` is defined on the operands and r3 exists) and whose operand labels join to something other than `L` (`binOpChanges`). This is a **clean pure input condition**: it reads the instruction at the PC, the operand registers and the existence of r3, and replays no recursion (`fstep_eq_iff` is the per-state iff). **b ⊆ ¬r** (`member_stepChanged`); ¬r ⊄ b. ¬r ∖ b has both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`: the outputs differ but P holds. This kind covers equal operands, results that happen to be equal, and high PCs. **Predicate incompleteness**: `miss_witness : Valid missWitness ∧ member missWitness = false ∧ stepChanged missWitness = true ∧ ¬ P missWitness`. There, `missWitness` runs `BinOp BAdd 0 1 0` at PC `L` with r0 = r1 = `1 @ H` in st1 and `0 @ H` in st2. Both operands vary (OUTCOME.md's gap), and the results 2 and 0 are both labelled `L`. b is not complete. |

effort: BS 212 lines (`BS.lean`: `val_eq_iff`, `mul_self_ne`, `operandsSeparate_results` (61
lines, the per-operation arithmetic), `registerContent_of_regValue`, `registerUpdate_some`,
`regs_not_indist`, `member_spec`, `member_steps`, `bug_soundness`) plus 96 shared lines in
`Step.lean` (`Sb`/`Sf`, `binOpRegs`/`binOpStep` parametrised by the result label,
`fstep_binOp{,_Sb,_Sf}`, `fstep_eq_of_not_binOp`). FS + quantification 124 lines (`FS.lean`:
`binOpChanges`, `stepChanged`, `registerUpdate_eq_iff`, `fstep_eq_iff`, `footprint_eq/ne`,
`fix_soundness_footprint`, `join_ne_bot_of_hidden`, `member_stepChanged`) plus about 30 lines of
witnesses in `Claims.lean`, all checked by `decide`. `member_stepChanged` reuses `member_spec`,
`operandsSeparate_results` and `registerContent_of_regValue` from BS. FC is 10 lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`, `Lib.nth_error_Z_update`,
`Lib.nth_error_Z_some_iff`, `Lib.update_list_Z_eq`, `Lib.flows_L`, `Lib.join_bot_left/right`.
FS uses `Lib.update_list_Z_eq` and `Lib.nth_error_Z_eq`. Neither uses `ssni_smart_correct`,
`Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpBinOp_1/Axioms.lean`):
```
'IFC.Claims.OpBinOp_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_1.miss_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- The `operandsSeparate` case split: one `split at h` on its five-way match, then per-operation
  arithmetic. The `same` flag (r1 == r2) has to be turned into equal operand values for the
  `x+x` and `x*x` cases (`hs`). `x*x ≠ y*y` from `|x| ≠ |y|` goes through
  `Int.natAbs_mul` and `Nat.mul_self_inj`.
- BEq: `val_eq` against `=` on `Value` (`val_eq_iff`, cases on pointers). After `rcases … rfl`
  some `if`s were already reduced, so the closing tactic is `(repeat' split at heq) <;> simp_all`.
- The unfolding of `fstep` on `BinOp` is shared by both tables. One lemma, `fstep_binOp`, takes
  the rule's value `run_tmr t .OpBinOp #v[L1, L2] LPC = some (some (resLab L1 L2), LPC)` (by
  `rfl` for each table).
- `fstep_eq_iff` on `BinOp`: in Lean 4.36 `cases eval_binop …` did not rewrite inside the match;
  `cases he : …` plus `simp [he]` was needed. `registerUpdate_eq_iff` compares two writes to the
  same register through `getElem?` of `List.set`.
- No well-formedness reasoning: `indist` is the first conjunct of `propSSNI_smart`'s answer.
