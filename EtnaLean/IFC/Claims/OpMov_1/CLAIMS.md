# IFC/OpMov_1 claims

Mutation: the `Mov` rule is `≪ TRUE , BOT , LabPC ≫` (buggy) instead of `≪ TRUE , Lab1 , LabPC ≫`
(base). A `Mov` writes the copied value with label `L` and drops the source atom's label `K`. The
new PC label (`LPC`) is the same in both tables. Files: `Step.lean` (S under both tables, b
unpacked), `BS.lean`, `FS.lean`, `Claims.lean` (FC, `P_of_not_changed`, top-level import),
`Axioms.lean`.

b: the PC points at `Mov r1 r2` with both registers in range (in st1), and one of these holds:
(a) the PC is observable at `lab`, and `r1` holds a secret whose label does not flow to `lab` and
whose value differs between the two states; (b) `r1` holds a pointer to frame `fp` with label
`k`, and for some label `l` with pc ⊑ l but k ⋢ l, some frame reachable at `l` from `fp` alone (the
reference `reachable_from_root_set`, roots `[fp]`) has a stamp that does not flow to `l`. (b) is
checked on st1, and also on st2 when the PC is observable.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | `member_spec` unpacks b. On a member, the buggy step of st1 runs (`fstep_Sb_mov`): it writes `v@L` into `r2`, keeps the PC label, and leaves memory and stack alone. **Hidden PC**: only (b) on st1 can hold (the (a) and st2 disjuncts need an observable PC). st1' stays hidden, so P answers `indist st1 st1' && well_formed st1'`, and `wf_Sb_mov_false` makes that false. **Observable PC**: `movRegs_of_indist_low` uses `Lib.indist_St_low`: same imem and PC, and register lists of the same length. So st2 is at the same `Mov` and steps too, and P answers `indist st1' st2' && wf st1' && wf st2'`. In case (a) the results hold `v1@L` and `v2@L` at `r2` with `v1 ≠ v2`, so `indist_list` fails there (`not_indist_of_nth_error`). In case (b) on st1 or on st2, that result is not well formed. `wf_Sb_mov_false`: the new `ptr(fp)@L` in `r2` is a root at `l` because pc ⊑ l (`Lib.Reach.root`). `framesReachableFrom l st fp` depends only on memory (`reachable_from_root_set_congr`), so it equals the same walk in st'. `Lib.reachable_from_root_set_sound` with worklist `[fp]` then shows every listed frame is `Lib.Reach l st'`, and one of them has a stamp ⋢ l, which contradicts `Lib.well_formed_iff`. |
| FC | PROVED | `fix_correctness` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [Mov 0 0] ⟨[]⟩ (ST []) [0@H] (PAtm 0 L)`. It is not a member because the two states are equal (the secret values agree). Sb writes `0@L` to register 0, Sf writes `0@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness` | ¬r = `changed x`: some state is at an enabled `Mov r1 r2` (`movRegs`) whose source atom's label is not `L` (`movChanges`, `fstep_Sb_eq_Sf_iff`). Exactly then the buggy result `v@L` and the base result `v@K` differ. Equal updated register lists give equal atoms at `r2` (`Lib.nth_error_Z_update`). Off that branch both tables step the same: other opcodes read identical rules, and a `Mov` with a missing register is stuck under both. The condition reads only the instruction at the PC, the presence of its registers, and the source label. It replays no recursion of S. **b ⊆ ¬r on valid inputs** (`member_changed`): the member's source label does not flow to `lab` (a) or to `l` (b), so it is not `L`. For (b) on st2, `movRegs_of_indist_low` (from `Valid`) puts st2 at the same `Mov`. Factoring: P reads the table only through S, so P holds outside the footprint (`P_of_not_changed`) and every failure of P lies in ¬r. ¬r ∖ b contains **collateral change** (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness: no witness found.** I did not prove that b is complete and do not claim it. OUTCOME.md reports b as exact (0 misses on the checker population and on 400k random Mov variations), and the case analysis in BS (results differ only at `r2`, and the only new root is `fp` at labels ⊒ pc with k ⋢ l) does not suggest a gap. No projection or refinement was used, because the base label `K` is overwritten in the buggy output. |

effort: BS 139 lines (`BS.lean`: `reachable_from_root_set_congr`,
`reach_of_framesReachableFrom`, `wf_Sb_mov_false`, `not_indist_of_nth_error`, `bug_soundness`,
with doc comments and header). BS also uses ≈ 61 lines of `Step.lean` (`Sb`/`Sf`, `run_tmr_mov_Sb`,
`fstep_mov`, `registerUpdate_some`, `movRegs_spec`, `fstep_Sb_mov`). It also uses the 59-line
"b unpacked" section of `Step.lean` (`member_spec`, `secretSourceDiffers_spec`,
`hiddenPointerToHighStamp_spec`, `movRegs_of_indist_low`), which FS shares. FS (+ quant) takes
106 lines (`FS.lean`: witness, footprint, `Sb_eq_Sf_iff`, `member_changed`, factoring, collateral
witness). It also uses ≈ 62 FS-only lines of `Step.lean` (`run_tmr_mov_Sf`, `registerUpdate_none`,
`movChanges`, `fstep_Sb_eq_Sf_iff`), plus the shared lines. FC and `P_of_not_changed` take 42
lines (`Claims.lean`, with the header).

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas. For reachability it uses
`Lib.Reach`, `Lib.reachable_from_root_set_sound` and `Lib.well_formed_iff` from `Lib/Reach.lean`.
For indistinguishability it uses `Lib.indist_St_low`, `Lib.indist_list_length` and
`Lib.indist_list_nth_error_Z_some`. For lists it uses `Lib.nth_error_Z_update`,
`Lib.mem_of_nth_error_Z`, `Lib.nth_error_Z_some_iff` and `Lib.update_list_Z_eq`. For the lattice
it uses `Lib.flows_L`. FS uses `Lib.flows_L`, `Lib.indist_St_low` (through
`movRegs_of_indist_low`) and the same list lemmas. Neither uses `ssni_smart_correct`, `Steps/`,
`Step.wf` or `Refine`. Only FC, and the extra `P_of_not_changed` (through `Pf_holds`), use
`IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpMov_1/Axioms.lean`):
```
'IFC.Claims.OpMov_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMov_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: less than OUTCOME.md predicted. Its disjunct (b) needed none of the expected
monotonicity or fuel-sufficiency lemmas, because BS only needs soundness of the walk: a frame
listed by `reachable_from_root_set … [] [fp]` is `Reach`-able in any state where `fp` is.
`Lib.reachable_from_root_set_sound` already gives that for an arbitrary worklist. It had to be
applied in the result state st', so one small congruence lemma was needed: the walk reads its
state only through `st_mem` (`reachable_from_root_set_congr`, induction on fuel). After that the
argument was one `Reach.root` (the new `ptr(fp)@L` is in st''s registers because pc ⊑ l) and
`well_formed_iff`. Elaboration issues:
- With `rfl` as the memory-equality argument, Lean unified the source state with st'. Passing
  the source state explicitly (`(st := …)`) fixed it.
- `omega` failed on `nth_error_Z_some_iff` facts until `registerContent` was unfolded.

The second state's step at an observable PC (`movRegs_of_indist_low`: same imem and PC, and
equal register-list lengths) was plumbing. All witnesses are checked by kernel `decide`.
