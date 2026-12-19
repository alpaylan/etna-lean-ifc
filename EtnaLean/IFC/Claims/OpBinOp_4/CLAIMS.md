# IFC/OpBinOp_4 claims

Mutant: the `BinOp` rule is `≪ TRUE , JOIN Lab1 Lab2 , BOT ≫` (base: `LabPC`). The step sets the
new PC label to `L` and changes nothing else. Proofs: `Claims.lean`; axioms: `Axioms.lean`.

b: both states are about to run the same `BinOp o r1 r2 r3`. The step runs in both states: in
each, r1 and r2 exist and hold values of the type `o` takes, and r3 is a valid register index.
st1's PC label is not observable at `lab`. The two states also differ, in a way `lab` can see,
in something the BinOp leaves alone: the PC index, the full stack (`indist_stack`), or a register
other than r3 (or the register lists have different lengths).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | On a member, both buggy steps run (`fstep_Sb_enabled`) and set the PC to `L`, which every observer sees. So `propSSNI_smart` takes the "high → low, both low" branch and returns `some (indist lab st1' st2' && …)`. `indist` fails because the PCs are now observable and the states differ in the PC index, the stack, or a register outside r3 (`regs_not_indist`). |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, with no hypothesis. `IFC.Sf.rules` is `default_table` by definitional unfolding. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); also `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [BinOp BAdd 0 0 0] ∅ (ST []) [Vint 0 @ L] (PAtm 0 H)`. It is not a member: the two states are equal, so nothing differs outside r3. The buggy step gives PC label `L`, the base step gives `H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`); restricted FS `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`; `member_stepChanged : member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `BinOp` that runs (`binOpEnabled`: operands fit, destination in range) and whose PC label is not `L`. This is a **clean pure input condition**: it reads the instruction at the PC, the operand registers' values, the register count and the PC label, and replays no recursion. **b ⊆ ¬r** (`member_stepChanged`); ¬r ⊄ b. ¬r ∖ b contains both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness` (the outputs differ but P holds). **Predicate incompleteness**: `miss_witness : Valid missWitness ∧ member missWitness = false ∧ stepChanged missWitness = true ∧ ¬ P missWitness`, with `missWitness = Var L (s with Vint 0) (s with Vint 1)`. Only the destination register differs after the step (OUTCOME.md gap 1), and P fails. b is not complete. |

effort: BS 128 lines (`regsDifferOutside_above`, `regsDifferOutside_update`, `regs_not_indist`,
`member_spec`, `fstep_Sb_enabled`, `bug_soundness`). FS + quantification 95 lines
(`binOpChanges`, `stepChanged`, `fstep_eq_iff`, `footprint_eq`, `footprint_ne`,
`fix_soundness_footprint`, `member_stepChanged`, and the witnesses with their `decide` checks).
BS and FS share 97 lines: `Sb`/`Sf`, `binOpRegs`/`binOpStep`, `fstep_binOp_Sb`/`fstep_binOp_Sf`
(the `BinOp` step under either table), `eval_binop_isSome`, `update_list_Z_isSome`,
`binOpRegs_isSome` and `binOpRegs_update`. FC is 8 lines.

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St`
(the equation for `indist` on states), `Lib.indist_stack_iff`, `Lib.indist_list_cons`,
`Lib.flows_L` and `Lib.update_list_Z_eq`. FS uses only `Lib.update_list_Z_eq` (through
`update_list_Z_isSome`) and `member_spec`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`,
`well_formed_iff` or `Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpBinOp_4/Axioms.lean`):
```
'IFC.Claims.OpBinOp_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_4.miss_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Unfolding `fstep` on `BinOp` down to a table-independent form. Plain `split`/`rfl` failed on
  the `do`/`Option.bind` chain. What worked: a `binOpStep` that is `Option.map` of `binOpRegs`,
  the rule result `run_tmr … #v[L1, L2] LPC = some (some (join L1 L2), pcl)` by `rfl`, and
  explicit `cases` on the register contents, `eval_binop` and `registerUpdate`.
- The register lemma: `regsDifferOutside` indexes from `n` with an `Int` skip index, while
  `update_list` uses a `Nat` index. The induction carries the invariant `skip = n + m`, plus a
  side lemma for the part after the skip index (`skip < n`).
- For the non-`BinOp` instructions in `fstep_eq_iff`, `rfl` after unfolding `fstep` suffices: the
  two tables agree definitionally on every other opcode.
- No well-formedness reasoning was needed. In BS, `indist` is the first conjunct of the result, so
  `well_formed` of the results never matters. The witnesses are checked by plain `decide`, which
  also evaluates `well_formed`.
