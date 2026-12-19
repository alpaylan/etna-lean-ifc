# IFC/OpPSetOff_1 claims

Mutant: the `PSetOff` rule is `≪ TRUE , BOT , LabPC ≫` (base: `≪ TRUE , JOIN Lab1 Lab2 , LabPC ≫`).
The pointer `Ptr fp n` built from r1's frame and r2's integer is labelled `L`, whatever the
operand labels `K1`, `K2` are. Nothing else changes: memory, stack, PC label and the other
registers are the same.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: st1's current instruction is `PSetOff r1 r2 r3`, with r1 holding a pointer to frame fp, r2
an integer n, and r3 an existing register. Then one of two cases holds.
(a) st1's PC is observable at `lab`. st2 has PSetOff operands `(fp2, n2)` too, and either
`(fp, n) ≠ (fp2, n2)`, or in either state the pointer's frame "reaches a high stamp".
(b) st1's PC is not observable, and in st1 fp reaches a high stamp.
"fp reaches a high stamp" means: for some label `l` at which the PC is observable, a frame
reachable at `l` from fp alone (by `reachable_from_root_set` with fuel `2 + mem_atoms`) has a
stamp that does not flow to `l`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`. Not vacuous: `bs_witness` (the differing-operand disjunct) and `bs_witness_wf` (the well-formedness disjunct, at a non-observable PC), both `Valid w ∧ member w = true ∧ ¬ P w` by `decide` | `buggy_step`: the operands make the buggy step run (`registerUpdate_of_registerContent`) and write `Ptr fp n @ L` into r3, with the PC label unchanged. **High PC**: st1' stays high, so `propSSNI_smart` answers `indist st1 st1' && well_formed st1'`. `not_wf_of_frameReachesHighStamp` shows `well_formed st1' = false`: the new `L` pointer is a root at every `l ⊒ LPC`, so `fp` is `Reach`able in st1'. `reach_of_mem_reachableFromFrame` turns membership in `reachableFromFrame l st fp` into `Lib.Reach l st'` for any st' with the same memory in which fp is reachable. It uses `reachable_from_root_set_congr` (the worklist reads only the memory) and `Lib.reachable_from_root_set_sound`, which is fuel-independent, so the fuel mismatch never comes up. Then `Lib.well_formed_iff` applies. **Low PC**: `Lib.indist_St_low` gives the same imem and PC, so both states run the same `PSetOff r1 r2 r3`. Differing `(fp, n)`: `regs_not_indist` (two `L`-labelled atoms with different values at r3), so `indist st1' st2' = false`. Otherwise `well_formed st1'` or `well_formed st2'` is false, by the same lemma. `bsWitness`: `PSetOff 0 1 0`, PC `0 @ L`, r0 = `Ptr (0,L) 0 @ L`, r1 = `Vint 0 @ H` vs `Vint 1 @ H`. `bsWitnessWF`: PC `0 @ M1`, lab `L`, r0 = `Ptr (0,H) 0 @ H`, r1 = `Vint 0 @ L`, both states equal, empty memory. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s`, where `s` is `PSetOff 0 1 0` at PC `0 @ L` with r0 = `Ptr (0,L) 0 @ H`, r1 = `Vint 0 @ L`, empty memory. The operands are equal and nothing is stamped high, so it is not a member. The buggy r0 is `Ptr (0,L) 0 @ L`, the base r0 is `Ptr (0,L) 0 @ H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x` and `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : Valid x → member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `PSetOff r1 r2 r3` where r1 holds a pointer labelled `K1`, r2 an integer labelled `K2`, r3 exists, and `join K1 K2 ≠ L` (`pSetOffChanges`). `fstep_eq_iff` is the per-state iff. This is a **clean pure input condition**: it reads the instruction at the PC, the labels of r1 and r2, and whether r3 exists, and replays no recursion. **b ⊆ ¬r** on valid inputs (`member_stepChanged`). For the high-stamp disjuncts, `pSetOffChanges_of_reachesHigh` applies: if `K1 = L`, fp is already reachable in the well-formed input, and so is the too-high frame, which is a contradiction. For differing operands at a low PC, `indist` of r1 and r2 with `K1 = K2 = L` forces equal frames and integers. ¬r ⊄ b. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`. The outputs differ (the label `H` vs `L`), but the new `L` pointer leaks nothing: equal operands, and no too-high frame reachable. **Predicate incompleteness**: I found no witness in ¬r ∖ b with ¬P, and the blind checker reports 0 misses. I do not claim that b is complete. |

effort: BS about 190 lines (`BS.lean` without the header: `registerUpdate_of_registerContent`,
`regs_not_indist`, `psetoffOperands_spec`, `buggy_step`, `reachable_from_root_set_congr`,
`reach_of_mem_reachableFromFrame`, `frameReachesHighStamp_spec`,
`not_wf_of_frameReachesHighStamp`, `mem_of_registerUpdate_self`, `member_spec`,
`bug_soundness`). It also uses 80 shared lines in `Step.lean` (`Sb`/`Sf`,
`pSetOffRegs`/`pSetOffStep` parametrised by the result label, `fstep_pSetOff{,_Sb,_Sf}`,
`fstep_eq_of_not_pSetOff`). FS + quantification takes 165 lines in `FS.lean`: about 95 for the
footprint (`pSetOffChanges`, `stepChanged`, `registerUpdate_eq_iff`, `fstep_eq_iff`,
`footprint_eq/ne`, `fix_soundness_footprint`) and about 70 for b ⊆ ¬r (`join_eq_bot`,
`pSetOffChanges_of_operands`, `pSetOffChanges_of_reachesHigh`, `member_stepChanged`), which
reuse `psetoffOperands_spec`, `member_spec`, `frameReachesHighStamp_spec` and
`reach_of_mem_reachableFromFrame` from BS. The witnesses in `Claims.lean` take about 40 lines, all
checked by `decide`. FC is 10 lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas:
- reachability: `Lib.reachable_from_root_set_sound`, `Lib.well_formed_iff`, `Lib.Reach.root`;
- indistinguishability and lattice: `Lib.indist_St_low`, `Lib.flows_bot`, `Lib.flows_L`;
- lists: `Lib.nth_error_Z_some_iff`, `Lib.update_list_Z_eq`, `Lib.nth_error_Z_update`,
  `Lib.mem_of_nth_error_Z`, `Lib.indist_list_nth_error_Z_some`.

FS uses the same lemmas plus `Lib.nth_error_Z_eq`. Neither uses `ssni_smart_correct`, `Steps/`,
`Step.wf` or `Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPSetOff_1/Axioms.lean`):
```
'IFC.Claims.OpPSetOff_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.bs_witness_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- The well-formedness disjunct of b was the only non-routine part, and it was much easier than
  OUTCOME.md predicted. BS needs only **soundness** of the blind predicate's
  `reachable_from_root_set` call, not completeness. Every frame it returns is `Lib.Reach`able in
  any state with the same memory in which the start frame is reachable. So there was no fuel
  sufficiency, no worklist-order independence, no monotonicity in the root set, and no
  `nub_by`/`get_mframes_from_atoms` reasoning. Two facts were enough: `reachable_from_root_set`
  reads the state only through `st_mem` (`reachable_from_root_set_congr`, a 9-line induction on
  the fuel), and `Lib.reachable_from_root_set_sound` holds for any fuel and worklist. The start
  frame is reachable in the stepped state as a direct root: the new atom `Ptr fp n @ L` is in the
  registers, and the PC flows to `l`. `well_formed_iff` then gives the contradiction.
- The same soundness lemma, applied to the input state itself, gives b ⊆ ¬r. If the pointer in
  r1 were labelled `L`, the too-high frame would already be reachable in the well-formed input.
- Unfolding `fstep` on `PSetOff` means a nested split on two register contents. One lemma,
  `fstep_pSetOff`, is parametrised by the rule's result label `resLab K1 K2` (`bugLab` or `join`,
  `run_tmr` by `rfl` for each table) and is shared by both tables. The structure follows
  `OpPGetOff_1`.
- A small elaboration snag: `reach_of_mem_reachableFromFrame rfl …` needs the source state given
  explicitly, because `rfl : st_mem st = st_mem st'` lets Lean unify `st` with `st'`.
