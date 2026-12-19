# IFC/OpPcLab_1 claims

Mutant: the `PcLab` rule is `≪ TRUE , BOT , BOT ≫` (base: `≪ TRUE , BOT , LabPC ≫`). After
`PcLab r`, the new PC is labelled `L` instead of keeping the PC label. The write to `r`
(`Vlab LPC @ L`) and everything else are unchanged.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: st1's PC is not observable at the observer label `lab`. Both states are at a `PcLab r`
instruction whose target register exists. The two states also differ in something a low PC
would make visible: their PC indices differ, or (with the same target r) their PC labels differ,
their full stacks are distinguishable at `lab`, some register other than r is distinguishable at
`lab`, or the register files differ in length.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | `member_spec` unpacks b. The buggy step of each state is `St im μ σ rs' (PAtm (j+1) L)`, where `rs'` is `rs` with `r := Vlab LPC @ L` (`fstep_pcLab_Sb`, `registerUpdate_some`). L flows everywhere, so st1' and st2' are both low, and `propSSNI_smart` answers `some (indist lab st1' st2' && …)`. `Lib.indist_St_low` on `indist lab st1' st2'` then gives equal PCs, related stacks and related registers. Each disjunct of b contradicts one of these. PC index: `j1+1 = j2+1`. PC label: register r holds `Vlab L1 @ L` vs `Vlab L2 @ L` (`regs_not_indist_target`). Stack: the stack is unchanged. Other register: `regsDifferExcept_spec` (induction: the lengths differ, or entries at some n ≠ r are distinguishable) together with `regs_not_indist_except` (an update at r keeps both). Validity is used only to pass the precondition. No well-formedness reasoning is needed: `indist` is the first conjunct. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [PcLab 0] ∅ (ST []) [Vint 0 @ L] (PAtm 0 H)`. Nothing varies, so it is not a member. The buggy new PC is `(1, L)` and the base one is `(1, H)`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `PcLab r1` whose target register exists and whose PC label is not `L` (`pcLabChanges`; `fstep_eq_iff` is the per-state iff). This is a **clean pure input condition**: it reads the instruction at the PC, the existence of its register and the PC label, and replays no recursion. **b ⊆ ¬r** (`member_stepChanged`: a PC label that does not flow to `lab` is not `L`). ¬r ⊄ b, and ¬r ∖ b has both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`, where the outputs differ but P holds. This kind covers the high-PC inputs where the states agree on everything b checks, and the low-PC steps (PC label `M1`, `M2` or `H`) whose results stay well formed. **Predicate incompleteness**: the well-formedness failures that OUTCOME.md expects on larger inputs. `miss_witness_high` (observer `L`, PC `(0, M1)`, hidden) and `miss_witness_low` (observer `H`, PC `(0, M1)`, observable) prove `Valid w ∧ member w = false ∧ stepChanged w = true ∧ ¬ P w` by `decide`. In both, `w = Var lab s s`, with `s` at `PcLab 1`, `r0` a pointer labelled `L` to the one frame (stamp `M1`), and `r1 = Vint 0 @ L`. Lowering the PC to `L` makes `r0` a root at label `M2`, so the result reaches a frame whose stamp `M1` does not flow to `M2`. b is not complete, from high PCs and from low PCs. |

effort: BS 142 lines (`BS.lean`: `member_spec`, `regsDifferExcept_spec`,
`regs_not_indist_except`, `regs_not_indist_target`, `registerUpdate_some`, `bug_soundness`),
plus 78 shared lines in `Step.lean` (`Sb`/`Sf`, `pcLabStep` parametrised by the new PC label,
`fstep_pcLab{,_Sb,_Sf}`, `fstep_eq_of_not_pcLab`, `registerUpdate_isSome`). FS + quantification
took 76 lines (`FS.lean`: `pcLabChanges`, `stepChanged`, `fstep_eq_iff`, `footprint_eq/ne`,
`fix_soundness_footprint`, `member_stepChanged`) plus about 50 lines of witnesses in
`Claims.lean`, all checked by `decide`. `member_stepChanged` reuses `member_spec` from BS. FC is
12 lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`,
`Lib.nth_error_Z_update`, `Lib.nth_error_Z_eq`, `Lib.update_list_Z_length`, `Lib.flows_bot`,
`Lib.flows_L`. `Step.lean` and FS use `Lib.update_list_Z_eq`, `Lib.nth_error_Z_eq` and
`Lib.flows_bot`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or
`Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPcLab_1/Axioms.lean`):
```
'IFC.Claims.OpPcLab_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.miss_witness_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPcLab_1.miss_witness_low' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Not much. The step is one rule with no side condition, and the only shared obligation is
  `registerUpdate` succeeding when `registerContent` is `some` (`registerUpdate_isSome`).
- `regsDifferExcept` walks two lists with a running index `k`. The induction generalizes over `k`
  and `rs2` and states the result with `List.getElem?` at a `Nat` position `n` with `k + n ≠ r`.
  It is converted to `nth_error_Z` at `↑n` only at the use site, where `Lib.nth_error_Z_update`
  shows that the update at r leaves position n alone.
- The pc-index disjunct does not need `r1 = r2`, and st2's old PC label does not matter: both
  new PCs are `L`, so the low branch of `indist` decides. The `isHigh` conjunct of b is what puts
  `propSSNI_smart` in its high-to-low branch, which reads `indist lab st1' st2'` first.
