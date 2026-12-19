# IFC/OpMov_2 claims

Mutation: the `Mov` rule is `≪ TRUE , Lab1 , BOT ≫` (buggy) instead of `≪ TRUE , Lab1 , LabPC ≫`
(base). A `Mov` sets the new PC label to `L` and drops the current PC label `LPC`. The result
label (the source atom's label `K`) is the same in both tables. Files: `Step.lean` (S under both
tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, `P_of_not_changed`, top-level import),
`Axioms.lean`.

b: st1's PC is not observable at `lab`, and both st1 and st2 are about to run the same
`Mov r1 r2` (st1's instruction), with r1 and r2 present in both register sets. The two states
also differ in something that indistinguishability lets a high-PC state hide but not a low-PC
one: their PC addresses, their whole stacks (`indist_stack`), or their register files. For the
register files that means different lengths, or distinguishable atoms at the source r1 (copied
into r2) or at any register other than the destination r2.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | `member_spec` unpacks b. On a member, both buggy steps run (`fstep_mov_of_movAt`): each copies its source atom into r2 and sets the PC to `(j+1)@L`. `L` is observable at every `lab` (`Lib.flows_L`), so `propSSNI_smart` takes its "st1 high, st1' low, st2' low" branch and returns `some (indist st1' st2' && …)`. `indist` fails on each disjunct of `hiddenPartsDiffer` (read through `Lib.indist_St_low`). (a) The PC indices differ, so `j1+1 ≠ j2+1`. (b) The stacks are unchanged and not `indist_stack`. (c) The register files (`regs_mov_not_indist`): the lengths are kept by `update_list_Z`; a difference at r1 is now at r2 in both results; a difference at `k ≠ r2` survives the update (`Lib.nth_error_Z_update`, `Lib.indist_list_nth_error_Z_some`). `Valid` is used only to get past the precondition `if`. Well-formedness of the results never matters. |
| FC | PROVED | `fix_correctness` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [Mov 0 0] ⟨[]⟩ (ST []) [0@L] (PAtm 0 H)`. It is not a member because the two states are equal. Sb gives PC `1@L`; Sf gives `1@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness`, `incompleteness_witness`, `incompleteness_not_P`, `incompleteness_other_mov_witness` | ¬r = `changed x`: some state is at `Mov r1 r2` with r1 and r2 present (`movAt`), and its PC label is not `L` (`movChanges`, `fstep_Sb_eq_Sf_iff`). The buggy PC label `L` and the base one `LPC` differ exactly then. Off that branch both tables step the same: other instructions read the same rules, and a `Mov` with a missing register is stuck under both. The condition reads only the instruction at the PC, the presence of its two registers, and the PC label. It replays no recursion of S. **b ⊆ ¬r** (`member_changed`: a hidden PC label is not `L`). Factoring: P reads the table only through S, so outside the footprint P holds (`P_of_not_changed`). Every failure of P therefore lies in ¬r. ¬r ∖ b contains both kinds. **Collateral change** (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness**, both gaps OUTCOME.md predicted. (1) `incompleteness_witness`: `Var L s' s'` with `s' = St [Mov 0 0] ⟨[(H, [Fr L [0@L]])]⟩ (ST []) [ptr((0,H),0)@L] (PAtm 0 H)`. It is Valid, not a member and changed, and P = `some false`. The lowered PC makes the registers roots at `L`, and register 0 reaches the H-stamped frame, so well-formedness fails. (2) `incompleteness_other_mov_witness`: code `[Mov 0 0, Mov 1 1]`, registers `[0@L, 0@L]`, st1 at `0@H`, st2 at `1@H`. It is Valid and changed, and P = `some false` (the lowered PCs `1@L` and `2@L` differ). It is not a member because st2 runs a different `Mov`. No projection or refinement was used: the base label needs the input's LPC, which the buggy output does not keep. |

effort: BS 102 lines (`BS.lean`: `regDiffersAt_spec`, `not_indist_of_nth_error`,
`regs_mov_not_indist`, `member_spec`, `bug_soundness`, with doc comments and header). It also uses
≈ 49 lines of `Step.lean`: `Sb`/`Sf`, `run_tmr_mov_Sb`/`_Sf`, `fstep_mov`, `registerUpdate_some`,
`fstep_mov_of_movAt`. FS (+ quant) 130 lines (`FS.lean`: witness, footprint, `Sb_eq_Sf_iff`,
`member_changed`, factoring, collateral and two incompleteness witnesses). It also uses ≈ 53
FS-only lines of `Step.lean` (`registerUpdate_none`, `movChanges`, `fstep_Sb_eq_Sf_iff`) plus the
shared ≈ 49. FC + `P_of_not_changed` take 41 lines (`Claims.lean`, with the header).

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`,
`Lib.update_list_Z_length`, `Lib.nth_error_Z_update`, `Lib.flows_L`, and (through `Step.lean`)
`Lib.update_list_Z_eq` and `Lib.nth_error_Z_some_iff`. FS uses only `Lib.flows_L` (in
`member_changed`) and the same list lemmas through `Step.lean`. Neither uses
`ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC, and the extra
`P_of_not_changed` (through `Pf_holds`), use `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpMov_2/Axioms.lean`):
```
'IFC.Claims.OpMov_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_2.incompleteness_other_mov_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little; most of it was plumbing, and the shape followed OpLoad_4's proofs.
- `split at hm` on `member` with the states already destructured split the outer `Variation`
  match, not the `match SState_instr_lookup st1`. Unpacking b in a separate lemma over abstract
  states (`member_spec`) fixed it.
- `regsDifferKeptByMov` quantifies over `List.range` with `Int` casts. It reduces through
  `List.any_eq_true` to an index `k` with `(k : Int) ≠ r2` and `regDiffersAt`, and then to
  `nth_error_Z` on the updated lists via `Lib.nth_error_Z_update`. The source disjunct uses
  the same lemma at r2, because `Mov` writes the source atom itself (label `Lab1 = K`).
- `movAt`'s `isSome` facts on `registerContent` become "`registerUpdate` succeeds/fails"
  (`registerUpdate_some`/`_none`, via `nth_error_Z_some_iff` and `update_list_Z_eq`).
- All witnesses, including `well_formed` with its fuelled reachability, are checked by kernel
  `decide`.
