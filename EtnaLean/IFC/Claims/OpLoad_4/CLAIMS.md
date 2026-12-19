# IFC/OpLoad_4 claims

Mutation: the `Load` rule is `≪ TRUE , Lab3 , JOIN Lab1 Lab2 ≫` (buggy) instead of
`≪ TRUE , Lab3 , JOIN LabPC (JOIN Lab1 Lab2) ≫` (base). The new PC label of a `Load` is `K ⊔ C`
(pointer label ⊔ frame label) and drops the current PC label `LPC`. The result label (the loaded
atom's label) is the same in both tables. Files: `Step.lean` (S under both tables), `BS.lean`,
`FS.lean`, `Claims.lean` (FC, and the top-level import), `Axioms.lean`.

b: st1's PC is not observable at `obs`. Both states execute `Load r1 r2` through a pointer
register whose label K and target-frame label C both flow to `obs` (in each state the pointer
points into an existing cell, and the destination r2 is an existing register). The two states
also differ observably in something a low PC exposes: their PC addresses, their K ⊔ C, their full
stacks (`indist_stack`), their registers at an index other than the common destination r2 (or the
register lists' lengths), or the atoms the two loads read.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | On a member, both buggy steps run (`fstep_load_of_loadOperands`) and write the loaded atom into the destination. Both set the PC to `(j+1) @ K ⊔ C`, which is observable. So `propSSNI_smart` takes its "st1 high, st1' low, st2' low" branch and returns `some (indist st1' st2' && …)`. `indist` fails on each disjunct of `exposedDifference`. The PC index or the PC label differs (`PAtm` injectivity). Or the stack is unchanged and not `indist_stack`. Or a register outside d differs and survives the update (`regs_set_not_indist`, through `regsDifferExcept_spec`). Or the destination holds the two loaded atoms, which are distinguishable (`regs_set_not_indist_at`). `Valid` is used only to get past the precondition `if`. Well-formedness of the results never matters. |
| FC | PROVED | `fix_correctness` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [Load 0 0] ⟨[(L, [Fr L [0@L]])]⟩ (ST []) [ptr((0,L),0)@L] (PAtm 0 H)`. It is not a member because the two states are equal. Sb gives PC `1@L`; Sf gives `1@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness`, `incompleteness_witness`, `incompleteness_not_P` | ¬r = `changed x`: some state has `loadOperands st = some (_, K, C, _)` and `pc_lab ⋢ K ⊔ C` (`loadChanges`). That is, the state is at an enabled `Load`: the pointer register holds `Vptr p @ K`, `load`/`mlab` succeed with frame label C, and the destination exists. Its PC label does not flow to `K ⊔ C`. The buggy label `K ⊔ C` and the base label `LPC ⊔ K ⊔ C` differ exactly then (`join_eq_right_iff`). The condition reads only the instruction at the PC, the operand registers and the frame they point to. It replays no recursion of S. **b ⊆ ¬r** (`member_changed`: a hidden LPC cannot flow to an observable `K ⊔ C`). Factoring: P reads the table only through S, so outside the footprint P holds (`P_of_not_changed`). Every failure of P therefore lies in ¬r. ¬r ∖ b contains both kinds. **Collateral change** (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness** (`incompleteness_witness`): `Var L s' s'` with `s' = St [Load 1 0] ⟨[(H, [Fr L [0@L]])]⟩ (ST []) [0@L, ptr((0,H),0)@L] (PAtm 0 H)`. It is Valid, not a member and changed, and P = `some false`. The lowered PC makes the registers roots at `L`, and register 1 reaches the H-stamped frame. This is a well-formedness failure, the gap OUTCOME.md predicted. No projection or refinement was used: the base label needs the input's LPC, which the buggy output does not keep. |

effort: BS 101 lines (`BS.lean`: `regsDifferExcept_spec`, `regs_set_not_indist`,
`regs_set_not_indist_at`, `bug_soundness`, with doc comments). It also uses ≈ 75 lines of
`Step.lean`: `Sb`/`Sf`, `run_tmr_load_Sb`/`_Sf`, `fstep_load`, `registerUpdate_some`,
`loadOperands_some`, `fstep_load_of_loadOperands`. FS (+ quant) 141 lines (`FS.lean`: witness,
footprint, `Sb_eq_Sf_iff`, `member_changed`, factoring, collateral and incompleteness witnesses).
It also uses ≈ 53 FS-only lines of `Step.lean` (`registerUpdate_none`,
`fstep_Sb_eq_Sf_of_loadOperands_none`) plus the shared ≈ 75. FC + `P_of_not_changed` take 20 lines
(`Claims.lean`).

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_list_length`, `Lib.indist_list_getElem?`,
`Lib.indist_list_nth_error_Z_some`, `Lib.update_list_Z_some`, `Lib.nth_error_Z_update`, and
(through `Step.lean`) `Lib.update_list_Z_eq` and `Lib.nth_error_Z_some_iff`. FS uses only
`Lib.flows_trans` (in `member_changed`) and the same list lemmas through `Step.lean`. Neither uses
`ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC, and the extra
`P_of_not_changed` (through `Pf_holds`), use `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpLoad_4/Axioms.lean`):
```
'IFC.Claims.OpLoad_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_4.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little; most of it was plumbing.
- `fstep` on `Load` went through with one generic lemma (`fstep_load`). It is parametrised by any
  table whose `Load` rule gives `(some Ll, pcl)`, which both tables do by `rfl` on `run_tmr`.
  After rewriting the operand hypotheses, `simp only [fstep, …]` reduces the `Option` binds and
  the `let ⟨v, Ll⟩` match.
- `loadOperands`' last check (`registerContent r r2 = some _`) has to become "`registerUpdate`
  succeeds" (`registerUpdate_some`), and its failure "`registerUpdate` fails"
  (`registerUpdate_none`). Both go via `nth_error_Z_some_iff` and `update_list_Z_eq`.
- `regsDifferExcept` (Int index from `i`, skip `d`) is related to `indist_list` on `List.set` by
  a pointwise lemma (`regsDifferExcept_spec`: different lengths, or an index `k` with
  `i + k ≠ d` and distinguishable atoms) and `List.getElem?_set_ne`.
- `split at hm` on `member` split the outer `&&` rather than the `match`. The `!is_low_SState`
  conjunct had to be peeled off first with `Bool.and_eq_true`.
- The memory and imem are unchanged by `Load`, so their `indist` conjuncts never had to be
  discharged. BS only needs `indist st1' st2' = true → False`, read through `Lib.indist_St_low`.
- All witnesses, including `well_formed` with its fuelled reachability, are checked by kernel
  `decide`.
