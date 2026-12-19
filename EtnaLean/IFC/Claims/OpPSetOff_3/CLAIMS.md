# IFC/OpPSetOff_3 claims

Mutant: the `PSetOff` rule is `≪ TRUE , Lab2 , LabPC ≫` (base: `≪ TRUE , JOIN Lab1 Lab2 , LabPC ≫`).
The new pointer `Ptr fp n` is labelled with the offset's label `K2` only. It drops the label `K1`
of the pointer in `r1`, even though it keeps that pointer's frame `fp`. Nothing else changes.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: st1 (and st2, when st2's step is read) runs `PSetOff r1 r2 r3` with a pointer `Ptr fp _ @ K1`
in r1, an integer `@ K2` in r2 and an existing r3. b also requires that the frame be more secret
than the offset's label, in one of two ways:
(a) the PC is observable at `lab`, `K2 ⊑ lab`, and the two states' r1 frames differ; or
(b) some level `l` with `pc ⊑ l` and `K2 ⊑ l` does not see the stamp of `fp`. Under a hidden PC
this is checked for st1 only; under an observable PC it is checked for st1 or for st2.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`. Not vacuous in either disjunct: `bs_witness_frames` (case a) and `bs_witness_stamp` (case b), each `Valid w ∧ member w = true ∧ ¬ P w` by `decide` | The buggy step writes `Ptr fp n @ K2` to r3 and keeps the PC label (`step_Sb`). **(a)** Under a low PC, `indist` gives the same imem and PC (`Lib.indist_St_low`), so both states run the same `PSetOff` and write the same r3. Their r3 atoms are `Ptr fp1 _ @ K2` and `Ptr fp2 _ @ K2'`. `indist_atom` needs `K2 = K2'` and then, since `K2 ⊑ lab`, `fp1 = fp2`, which contradicts `fp1 ≠ fp2`. So `indist st1' st2'` is false. **(b)** The new pointer is an `l`-root of the result. That is one `Reach.root` and `well_formed_iff`, with no fuel reasoning (`not_wf_of_reg`). Its stamp is hidden from `l`, so `well_formed st'` is false. Under a hidden PC the result's PC stays hidden, so `propSSNI_smart` answers `some (indist st1 st1' && well_formed st1')`. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` holds by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s`. Here `s` is `PSetOff 0 1 2` at PC `0 @ L`, with r0 = `Ptr (0,L) 0 @ H`, r1 = r2 = `Vint 0 @ L`, empty memory and stack. The frames are equal and the stamp is `L`, so `s` is not a member. The buggy r2 is `Ptr (0,L) 0 @ L`; the base r2 is `@ H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x` and `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : Valid x → member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `PSetOff r1 r2 r3` that runs (pointer `@ K1` in r1, integer `@ K2` in r2, existing r3) with `K1 ⋢ K2` (`pSetOffChanges`). In that case `join K1 K2 ≠ K2` (`resLab_bne`). `fstep_eq_iff` is the per-state iff. This is a **clean pure input condition**: it reads the instruction at the PC and the labels and shapes of the registers the rule reads, and replays no recursion. **b ⊆ ¬r** on valid inputs (`member_stepChanged`). In case (a), `indist` at the low PC makes r1's labels equal, and the different frames make `K1 ⋢ lab`; with `K2 ⊑ lab` this gives `K1 ⋢ K2`. In case (b), if `K1 ⊑ K2` then the input's own r1 pointer would already be an `l`-root with a hidden stamp, which contradicts `well_formed` of the input (`not_flows_of_hidden`). ¬r ⊄ b, and **¬r ∖ b** splits into two kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`. The label changes, but the frame is visible and equal in both states. **Predicate incompleteness**: `incompleteness_witness : Valid w ∧ member w = false ∧ stepChanged w = true ∧ ¬ P w` (`decide`). This is the input OUTCOME.md predicts: `wState` over the memory where frame `(0,L)` = `Fr L [Ptr (0,H) 0 @ L]`. The new `@ L` pointer exposes `(0,L)`, whose observable pointer exposes `(0,H)`, which is stamped `H`. b only looks at `fp`'s own stamp. I do not claim that b is complete otherwise. |

effort: BS 153 lines (`BS.lean`: `registerUpdate_some_of_content`, `psetoffOperands_some`,
`stampHidden_spec`, `step_Sb`, `not_wf_of_reg`, `bug_soundness`). It also uses 103 shared lines in
`Step.lean`: `Sb`/`Sf`, `pSetOffRegs`/`pSetOffStep` parametrised by the result label,
`fstep_pSetOff{,_Sb,_Sf}`, and `fstep_eq_of_not_pSetOff`. FS + quantification is 185 lines
(`FS.lean`: `pSetOffChanges`, `stepChanged`, `registerUpdate_eq_iff`, `resLab_bne`,
`fstep_eq_iff`, `footprint_eq/ne`, `fix_soundness_footprint`, `changes_of_operands`,
`not_flows_of_hidden`, `member_stepChanged`); about 80 of those lines are the b ⊆ ¬r part. On top
of that come about 60 lines of witnesses in `Claims.lean`, all checked by `decide`. FC is 12 lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_atom_iff`, `Lib.indist_list_nth_error_Z_some`, `Lib.nth_error_Z_some_iff`,
`Lib.update_list_Z_eq`, `Lib.nth_error_Z_update`, `Lib.mem_of_nth_error_Z`, `Lib.Reach.root` and
`Lib.well_formed_iff` (`Lib/Reach.lean`, which BS uses only in the direction
`well_formed → WF`). FS uses the same pieces plus `Lib.nth_error_Z_eq` and `Lib.flows_trans`.
Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `step_of_fstep` or `Refine`. Only FC uses
`IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPSetOff_3/Axioms.lean`):
```
'IFC.Claims.OpPSetOff_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.bs_witness_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.bs_witness_stamp' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_3.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Less than OUTCOME.md predicted. Its worry, that the roots end up in `visited` under the fuel,
  disappears: `Lib.well_formed_iff` turns `well_formed` into the fuel-free `WF`, and a register
  root is one `Reach.root`. So case (b) is the 15-line `not_wf_of_reg`.
- Case (a) needs no relation between the two states' `K2`. `indist_atom_iff` on r3 gives
  `K2 = K2'` or a mismatch. The only cross-state fact needed is that both states run the same
  instruction (same imem and PC under a low PC), so that they write the same r3.
- Unfolding `fstep` on `PSetOff` means splitting on two operand atoms. `fstep_pSetOff` takes the
  rule's value as a hypothesis, which is `rfl` for each table, and is shared by both tables.
- `member`'s nested `match` on the two `psetoffOperands` results: `cases h : …` on each, then
  `simpa [member, ho1, ho2, hlow, st_pc, pc_lab]`. The hidden-PC case has to go through both
  st2 branches, which both reduce to st1's stamp test.
- b ⊆ ¬r for case (b) needs `Valid`. Without the input's own well-formedness, `K1 ⊑ K2` is
  possible, and then the buggy and base labels coincide.
