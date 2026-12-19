# IFC/OpPutLab_1 claims

Mutant: the `PutLab` rule is `≪ TRUE , BOT , BOT ≫` (base: `≪ TRUE , BOT , LabPC ≫`). After
`PutLab l r`, the new PC is labelled `L` instead of keeping the PC label. The write to `r`
(`Vlab l @ L`) and everything else are unchanged.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: the first state's PC label is not observable at the observer label `lab`; both states are
about to run a `PutLab` whose target register exists; and the observer can tell the two states
apart in something it only compares when the PC is observable: the two PC addresses differ, or
the stacks are not `indist_stack`, or the register files differ (different lengths, or a
non-`indist_atom` pair) at some register other than the first state's `PutLab` target.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | `member_spec` unpacks b (via `putLabTarget_some`). The buggy step of each state is `St im μ σ rs' (PAtm (j+1) L)`, where `rs'` is `rs` with `r := Vlab l @ L` (`fstep_putLab_Sb`, `registerUpdate_some`). L flows everywhere, so st1' and st2' are both low, and `propSSNI_smart` answers `some (indist lab st1' st2' && …)`. If `indist lab st1' st2'` held, `Lib.indist_St_low` would give equal instruction memories, equal PCs (so `j1 = j2`), related stacks and related registers. With the same instruction memory and the same index, both states run the same `PutLab l r` (so st2's target is st1's, and both write the same atom). Each remaining disjunct of b then contradicts one of these. Stack: the step leaves it unchanged. Other register / length: `regsDifferOutside_spec` (induction with the running index) and `regs_not_indist_outside` (an update at r keeps the difference). The PC-address disjunct contradicts `j1 = j2` directly. Validity is used only to pass the precondition. No well-formedness reasoning is needed: `indist` is the first conjunct. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [PutLab L 0] ∅ (ST []) [Vint 0 @ L] (PAtm 0 H)`. Nothing differs, so it is not a member. The buggy new PC is `(1, L)` and the base one is `(1, H)`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `PutLab l r1` whose target register exists and whose PC label is not `L` (`putLabChanges`; `fstep_eq_iff` is the per-state iff). This is a **clean pure input condition**: it reads the instruction at the PC, the existence of its target register and the PC label, and replays no recursion. **b ⊆ ¬r** (`member_stepChanged`: a PC label that does not flow to `lab` is not `L`). ¬r ⊄ b, and ¬r ∖ b has both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`, where the outputs differ but P holds. This covers the high-PC inputs where the states agree on everything b checks, and the low-PC steps (PC label `M1`, `M2` or `H`) whose results stay well formed. **Predicate incompleteness**, each proved as `Valid w ∧ member w = false ∧ stepChanged w = true ∧ ¬ P w` by `decide`. These are both of OUTCOME.md's "expected on larger inputs" gaps. (1) Well-formedness failure: `miss_witness_high` (observer `L`, PC `(0, M1)`, hidden) and `miss_witness_low` (observer `H`, PC `(0, M1)`, observable). Here `w = Var lab s s`, with `s` at `PutLab L 1`, `r0` a pointer labelled `L` to the one frame (stamp `M1`), and `r1 = Vint 0 @ L`. Lowering the PC to `L` makes `r0` a root at label `M2`, so the result reaches a frame whose stamp `M1` does not flow to `M2`. (2) Different instructions: `miss_witness_bret` (observer `L`, imem `[PutLab L 0, BRet]`, st1 at `(0, H)`, st2 at `(1, H)`, one stack frame returning to `(5, L)` with label `H`). st2 is not at a `PutLab`, so this is not a member. Both steps reach observable PCs, `(1, L)` and `(5, L)`, which differ. b is not complete. |

effort: BS 137 lines (`BS.lean`: `putLabTarget_some`, `member_spec`, `regsDifferOutside_spec`,
`regs_not_indist_outside`, `registerUpdate_some`, `bug_soundness`), plus 78 shared lines in
`Step.lean` (`Sb`/`Sf`, `putLabStep` parametrised by the new PC label, `fstep_putLab{,_Sb,_Sf}`,
`fstep_eq_of_not_putLab`, `registerUpdate_isSome`). FS + quantification took 78 lines (`FS.lean`:
`putLabChanges`, `stepChanged`, `fstep_eq_iff`, `footprint_eq/ne`, `fix_soundness_footprint`,
`member_stepChanged`), plus about 70 lines of witnesses in `Claims.lean`, all checked by
`decide`. `member_stepChanged` reuses `member_spec` from BS. FC is 12 lines. (Line counts
include headers and doc comments.)
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`,
`Lib.nth_error_Z_update`, `Lib.nth_error_Z_eq`, `Lib.update_list_Z_length`, `Lib.flows_bot`.
`Step.lean` and FS use `Lib.update_list_Z_eq`, `Lib.nth_error_Z_eq` and `Lib.flows_bot`. Neither
uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC uses
`IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPutLab_1/Axioms.lean`):
```
'IFC.Claims.OpPutLab_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.miss_witness_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.miss_witness_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPutLab_1.miss_witness_bret' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Not much. The step is one rule with no side condition. The only shared obligation is that
  `registerUpdate` succeeds when `registerContent` is `some` (`registerUpdate_isSome`). The rule's
  value (`run_tmr … OpPutLab #v[] LPC`) is `rfl` for a variable `LPC` under both tables.
- b compares the registers outside *st1's* target only, so the BS proof first derives st2's
  target. Assuming `indist lab st1' st2'` gives equal instruction memories and `j1 + 1 = j2 + 1`.
  So `nth_error_Z im j` names the same `PutLab l r` in both states, and the PC-address disjunct
  is refuted by the same fact.
- `member` matches on `putLabTarget st1, putLabTarget st2`. `split at h` and a small inversion
  lemma (`putLabTarget_some`) unpack it.
- `regsDifferOutside` walks two lists with a running index. The induction generalizes over the
  index and `rs2`, and states the result with `List.getElem?` at a `Nat` position. It becomes
  `nth_error_Z` only at the use site, where `Lib.nth_error_Z_update` shows that the update at r
  leaves that position alone.
