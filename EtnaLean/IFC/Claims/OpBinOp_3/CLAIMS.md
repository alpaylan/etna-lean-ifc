# IFC/OpBinOp_3 claims

Mutant: the `BinOp` rule is `≪ TRUE , Lab2 , LabPC ≫` (base: `JOIN Lab1 Lab2`). The result
label is the second operand's label alone. The PC label and everything else are unchanged.
Proofs: `Step.lean` (S, the `BinOp` step under either table), `BS.lean`, `FS.lean`, `Claims.lean`
(FC, BS witness); axioms: `Axioms.lean`.

b: the first state's PC is observable at `lab`, and its current instruction is
`BinOp o r1 r2 r3` with an existing destination `r3`. The first operand `r1` is secret at `lab`
and the second operand `r2` is public. The operator gives two different, defined results when it
combines the two states' first operands with the shared public second operand. Per operator:
BAdd needs ints and different first operands. BMult needs the same and a nonzero second operand.
BFlowsTo needs labels with `flows a1 b ≠ flows a2 b`. BJoin needs labels with
`join a1 b ≠ join a2 b`. BEq needs `(a1 = b) ≠ (a2 = b)`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | At the observable PC, `indist` gives equal code and PCs, related registers (`Lib.indist_St_low`), and an equal `r2` atom, since `r2` is public. `separates_spec` gives defined results `v1 ≠ v2`. Both buggy steps run and write `Atm v1 L2` and `Atm v2 L2` at `r3`. `L2` is observable, so the low-PC branch of `propSSNI_smart` returns `some (indist … && …) = some false` (`regs_not_indist`). Non-vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`). |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules` is `default_table` by unfolding. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [BinOp BAdd 0 1 0] ∅ (ST []) [Vint 0 @ H, Vint 0 @ L] (PAtm 0 L)`. It is not a member because the secret operands are equal, so BAdd does not separate them. The buggy step writes `Vint 0 @ L` and the base step writes `Vint 0 @ H`. Two registers is the minimum, because with `r1 = r2` the labels are equal and `join L1 L1 = L1`. |
| FS quantified | exact footprint (PROVED), clean pure input condition | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`); restricted FS `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`; `member_stepChanged : member x = true → stepChanged x = true`; `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `BinOp o r1 r2 r3` that runs (`r1` and `r2` exist, `eval_binop` is defined, `r3` exists) and whose first operand's label does not flow to the second's (`!flows L1 L2`, i.e. `join L1 L2 ≠ L2`, `eq_join_iff`). It reads only the instruction at the PC and the operand and destination registers, and replays no recursion. **b ⊆ ¬r** (`member_stepChanged`: `L1` is secret, `L2` is public, so `flows L1 L2` would make `L1` public). ¬r ⊄ b. ¬r ∖ b contains **collateral changes**: in `fsWitness` the outputs differ only in the result label, and P holds. **Predicate incompleteness**: no miss was found (OUTCOME.md reports misses 0 on the checker population). Completeness of b is not claimed or proved. |

effort: BS 140 lines (`BS.lean`: `val_eq_beq`, `separates_spec`, `member_spec`, `regs_not_indist`,
`bug_soundness`; doc comments included), plus `bs_witness` (11 lines, in `Claims.lean`). FS and
its quantification take 143 lines (`FS.lean`: `binOpChanges`, `stepChanged`, `eq_join_iff`,
`map_registerUpdate_eq_iff`, `fstep_eq_iff`, `footprint_eq`, `footprint_ne`,
`fix_soundness_footprint`, `member_stepChanged`, and the witnesses with their `decide` checks).
BS and FS share `Step.lean` (83 lines): `Sb`/`Sf`, `binOpRegs`/`binOpStep` (parameterised by the
result label), `fstep_binOp` and its instances `fstep_binOp_Sb`/`fstep_binOp_Sf`, and
`registerUpdate_isSome`. FS also reuses `member_spec` and `separates_spec` from BS for
`member_stepChanged`. FC is 6 lines.

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_atom_iff`, `Lib.indist_list_nth_error_Z_some`, `Lib.indist_list_length`,
`Lib.nth_error_Z_update`, and `Lib.update_list_Z_eq` (in `Step.lean`). FS uses only
`Lib.update_list_Z_eq` and `Lib.flows_trans`. Neither uses `ssni_smart_correct`, `Steps/`,
`Step.wf`, `well_formed_iff` or `Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpBinOp_3/Axioms.lean`):
```
'IFC.Claims.OpBinOp_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBinOp_3.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Unfolding `fstep` on `BinOp`. As in OpBinOp_4, the step is written as an `Option.map` of
  `binOpRegs`, here parameterised by the result label. One lemma `fstep_binOp` covers any table
  whose rule gives `(some (resLab L1 L2), LPC)`, with the rule result proved by `rfl`. Both tables
  are instances of it.
- `separates_spec` for BEq: `val_eq` is a hand-written equality test on values, and pointers
  need their own case split. `val_eq_beq : val_eq v w = (v == w)` reduces it to the derived `==`.
  BMult uses `Int.eq_of_mul_eq_mul_right`.
- For the footprint, `fstep_eq_iff` needs two updates of the same register to be equal exactly
  when the register is missing or the atoms are equal (`map_registerUpdate_eq_iff`). The proof
  reads the updated lists at the index (`List.getElem?_set_self`).
- No well-formedness reasoning was needed. In BS, `indist` of the results is the first conjunct,
  so it decides the result. The distinguishing position is `r3` itself, read with
  `nth_error_Z_update` and `indist_list_nth_error_Z_some`. No list induction was needed.
