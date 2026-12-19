# IFC/OpLoad_3 claims

Mutation: the `Load` rule is `≪ TRUE , Lab3 , LabPC ≫` (buggy) instead of
`≪ TRUE , Lab3 , JOIN LabPC (JOIN Lab1 Lab2) ≫` (base). The new PC label of a `Load` is the
current PC label `LPC`, and the pointer label `K` and the frame label `C` are dropped. The result
label (the loaded atom's label) is the same in both tables. Files: `Step.lean` (S under both
tables, b's operand conditions), `BS.lean`, `FS.lean`, `Claims.lean` (FC, and the top-level
import), `Axioms.lean`.

b: st1's PC is observable at the observer label `lab`. The current instruction is `Load r1 r2`,
with `r2` an existing register in both states. In both states `r1` holds a pointer that
`load`/`mlab` resolve. The pointer label K or the label C of the pointed-to frame is not
observable (`join K C` is not below `lab`). The two atoms read through `r1`'s pointers are
observably different: their labels differ, or the label is observable and the values differ.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | st1's PC is observable, so `Lib.indist_St_low` gives equal instruction memories and equal PCs. st2 therefore runs the same `Load r1 r2`. b's operand conditions make both states enabled Loads (`loadOperands_of_loadSource`). Both buggy steps run, keep the observable PC label `LPC` and write the loaded atoms into `r2` (`fstep_load_of_loadOperands`). `propSSNI_smart` takes its "st1 low" branch and returns `some (indist st1' st2' && …)`. The results have observable PCs, and their registers at `r2` are not `indist_atom` (`indist_atom_of_observablyDiffer`), so `indist_list` on the registers fails (`regs_set_not_indist_at`). `Valid` is used for the precondition `if` and for `indist` at the low PC. The `join K C` high conjunct is never used, and well-formedness of the results never matters. |
| FC | PROVED | `fix_correctness` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [Load 0 0] ⟨[(L, [Fr L [0@L]])]⟩ (ST []) [ptr((0,L),0)@H] (PAtm 0 L)`. It is not a member because the two states are equal, so the loaded atoms do not differ. Sb gives PC `1@L`; Sf gives `1@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness`, `incompleteness_witness`, `incompleteness_not_P` | ¬r = `changed x`: some state has `loadOperands st = some (_, K, C, _)` and `K ⊔ C ⋢ pc_lab` (`loadChanges`). That is, the state is at an enabled `Load`: the pointer register holds `Vptr p @ K`, `load`/`mlab` succeed with frame label C, and the destination exists. Its `K ⊔ C` does not flow to its PC label. The buggy label `LPC` and the base label `LPC ⊔ (K ⊔ C)` differ exactly then (`join_eq_left_iff`). The condition reads only the instruction at the PC, the operand registers and the frame they point to. It replays no recursion of S. **b ⊆ ¬r** (`member_changed`): a hidden `K ⊔ C` cannot flow to an observable LPC (`Lib.flows_trans`). Factoring: P reads the table only through S, so outside the footprint P holds (`P_of_not_changed`). Every failure of P therefore lies in ¬r. ¬r ∖ b contains both kinds. **Collateral change** (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness** (`incompleteness_witness`): `Var L s' s'` with `s' = St [Load 0 0] ⟨[(L, [Fr H [ptr((0,H),0)@L]]), (H, [Fr H [0@L]])]⟩ (ST []) [ptr((0,L),0)@L] (PAtm 0 L)`. It is Valid, not a member and changed, and P = `some false`. The register reads, through the H-labelled frame, a pointer labelled L to an H-stamped frame. The PC stays L, so the register is a root at L and `well_formed st1'` fails. This is the well-formedness gap that OUTCOME.md predicted. No projection or refinement was used: the base label needs the input's K and C, which the buggy output does not keep. |

effort: BS 79 lines (`BS.lean`: `indist_atom_of_observablyDiffer`, `regs_set_not_indist_at`,
`bug_soundness`, with doc comments). It also uses ≈ 137 shared lines of `Step.lean`:
`Sb`/`Sf`, `loadOperands`, `run_tmr_load_Sb`/`_Sf`, `fstep_load`, `registerUpdate_some`,
`loadOperands_some`, `fstep_load_of_loadOperands`, and b's operand lemmas
`regInRange_registerContent`, `loadSource_some`, `loadOperands_of_loadSource`. FS (+ quant) 147
lines (`FS.lean`: witness, footprint, `Sb_eq_Sf_iff`, `member_changed`, factoring, collateral and
incompleteness witnesses). It also uses ≈ 52 FS-only lines of `Step.lean` (`registerUpdate_none`,
`fstep_Sb_eq_Sf_of_loadOperands_none`) plus the shared lines. FC + `P_of_not_changed` take 20
lines (`Claims.lean`). `Step.lean` was adapted from the OpLoad_4 sibling's (same `Load`
plumbing, different PC label).

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_list_nth_error_Z_some`, `Lib.nth_error_Z_update`, and (through `Step.lean`)
`Lib.update_list_Z_eq` and `Lib.nth_error_Z_some_iff`. FS uses only `Lib.flows_trans` (in
`member_changed`) and the same list lemmas through `Step.lean`. Neither uses
`ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC, and the extra
`P_of_not_changed` (through `Pf_holds`), use `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpLoad_3/Axioms.lean`):
```
'IFC.Claims.OpLoad_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.member_changed' depends on axioms: [propext, Quot.sound]
'IFC.Claims.OpLoad_3.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_3.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The `Load` plumbing (`fstep_load`, `registerUpdate_some`/`_none`,
`loadOperands`) carried over from OpLoad_4 with only the PC label changed.
- b names the instruction only for st1. st2 gets the same `Load` from `indist` at st1's low PC
  (`Lib.indist_St_low`: equal imem and equal PC). After `cases` on the PC equality, st2's
  instruction lookup is `hi` by defeq. It still has to be restated at st2's own state, because
  elaboration had fixed the state from `hi`.
- b's operand conditions (`regInRange`, `loadSource`) needed a bridge to `loadOperands`
  (`loadOperands_of_loadSource`). The bridge serves both BS and `member_changed`.
- `atomsObservablyDiffer → indist_atom = false` closes by case analysis on `l1 == l2` and
  `v1 == v2` with `simp_all`.
- All witnesses, including `well_formed` with its fuelled reachability, are checked by kernel
  `decide`.
