# IFC/OpNop_1 claims

Mutant: the `Nop` rule is `≪ TRUE , __ , BOT ≫` (base: `≪ TRUE , __ , LabPC ≫`). A `Nop` labels
the new PC `L` instead of keeping the old PC label, and changes nothing else.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: both states are at a `Nop`, and `lab` cannot see the first state's PC label. The two states
also differ in something an observer sees only under an observable PC: the PC indices differ, the
stacks are not `indist_stack`, or the register files are not `indist_list indist_atom` at `lab`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | Both states step to `nopStep bot` (`fstep_nop_Sb`). The new PC `L` is low at every label (`is_low_nopStep_bot`), so `propSSNI_smart` takes the high-to-low branch and returns `some (indist lab st1' st2' && …)`. `indist_nopStep_bot`: `indist` goes through its low branch, and each disjunct of `lowViewDiffers` falsifies one conjunct (PC equality, since `j1+1 ≠ j2+1`; `indist_stack`; the register `indist_list`). `Valid` is used only to pass `propSSNI_smart`'s precondition. b's `pcHigh` is used only to select the branch. `atNop st2` gives st2's step. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [Nop] ∅ (ST []) [] (PAtm 0 H)`. Nothing differs, so it is not a member. The buggy step gives `PAtm 1 L`, the base step `PAtm 1 H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `Nop` and its PC label is not `L` (`nopChanges`). This is a **clean pure input condition**: it reads only the instruction at the PC and the PC label, and replays no recursion (`fstep_eq_iff` is the per-state iff). **b ⊆ ¬r** (`member_stepChanged`: an unobservable PC label is not `L`). ¬r ⊄ b, and ¬r ∖ b has both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`, where the outputs differ but P holds. This covers equal visible parts, a high second state's PC, and so on. **Predicate incompleteness** (OUTCOME.md's well-formedness gap): `miss_witness_lowPc` and `miss_witness_highPc`, each `Valid w ∧ member w = false ∧ stepChanged w = true ∧ ¬ P w` (`decide`). Both use equal states with memory `[(M1, [Fr M1 []])]` and the single register `Vptr (Ptr (0,M1) 0) @ L`. With PC `M1` and observer `H` (not a member: the PC is observable), and with PC `H` and observer `L` (not a member: nothing differs), the state is well formed. After the buggy step the PC is `L`, the register becomes a root at label `L` (resp. `M2`), and the frame's stamp `M1` does not flow there. So `well_formed st1'` is false and P fails. b is not complete. |

effort: BS 54 lines (`BS.lean`: `is_low_nopStep_bot`, `indist_nopStep_bot`, `bug_soundness`)
plus 60 shared lines in `Step.lean` (`Sb`/`Sf`, `nopStep`, `fstep_nop{,_Sb,_Sf}`,
`fstep_eq_of_not_nop`). FS + quantification 63 lines (`FS.lean`: `nopChanges`, `stepChanged`,
`nopStep_eq_iff`, `fstep_eq_iff`, `footprint_eq/ne`, `fix_soundness_footprint`,
`member_stepChanged`) plus about 50 lines of witnesses in `Claims.lean`, all checked by `decide`.
FC is 10 lines.
BS/FS uses Lib correctness? **No.** BS and FS use only `Lib.flows_bot` (lattice). Neither uses
`ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff`, `Refine` or the indist lemmas
(`indist` is unfolded directly). Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpNop_1/Axioms.lean`):
```
'IFC.Claims.OpNop_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.miss_witness_lowPc' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpNop_1.miss_witness_highPc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The `Nop` case of `fstep` unfolds with one `simp only` once the
instruction lookup is rewritten. The rule's value (`run_tmr … OpNop #v[] LPC`) is `rfl` for a
variable `LPC` under both tables. In `indist_nopStep_bot` the PC-index disjunct needs
`j1 ≠ j2 → j1+1 ≠ j2+1` (`omega`) before `simp` closes `PAtm (j1+1) L == PAtm (j2+1) L` as false.
The miss witnesses follow OUTCOME.md's gap: the result can fail `well_formed` while the visible
parts agree. They need a memory with a frame stamped above `L`.
