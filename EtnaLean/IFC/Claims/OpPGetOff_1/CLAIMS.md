# IFC/OpPGetOff_1 claims

Mutant: the `PGetOff` rule is `≪ TRUE , BOT , LabPC ≫` (base: `≪ TRUE , Lab1 , LabPC ≫`).
The offset read out of a pointer is labelled `L`, whatever the pointer's label `K`. Nothing else
changes.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: st1's PC is observable at `lab` and points to `PGetOff r1 r2`, and r2 is an existing register
(`0 ≤ r2 < length regs`). In both states r1 holds a pointer, and the two pointers have different
offsets. By indistinguishability at the low PC, that means r1's label is not observable at `lab`,
so the offset is secret.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | `indist` at the low PC gives the same imem and PC and register lists of equal length (`Lib.indist_St_low`, `Lib.indist_list_length`), so both states run the same `PGetOff r1 r2`. `ptrOffsetAt` gives the pointer atoms in r1, and `regInRange` makes `registerUpdate` succeed in both states. The buggy step writes `Vint o1 @ L` and `Vint o2 @ L` with `o1 ≠ o2`. `regs_not_indist` then makes the registers distinguishable at r2, so `propSSNI_smart` answers `some false`. No well-formedness reasoning is needed. `bsWitness`: `PGetOff 0 0` at PC `0 @ L`, r0 = `Vptr (Ptr (0,L) off) @ H` with off = 0 vs 1, empty memory and stack. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s`, where `s` is `PGetOff 0 0` at PC `0 @ L` with r0 = `Vptr (Ptr (0,L) 0) @ H`. The offsets are equal, so it is not a member. The buggy result in r0 is `Vint 0 @ L`, the base result is `Vint 0 @ H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : Valid x → member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `PGetOff r1 r2` where r1 holds a pointer labelled `K ≠ L` and r2 exists (`pGetOffChanges`). `fstep_eq_iff` is the per-state iff. This is a **clean pure input condition**: it reads the instruction at the PC, r1's atom and whether r2 exists, and replays no recursion. **b ⊆ ¬r** on valid inputs (`member_stepChanged`): the low-PC `indist` makes r1's labels equal, and the differing offsets make that label hidden, so it is not `L`. ¬r ⊄ b. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`. The outputs differ but P holds. This kind covers equal offsets, high PCs (only the stacks are compared) and steps where st2 is stuck. **Predicate incompleteness**: I found no witness in ¬r ∖ b with ¬P. The checker also reports 0 misses. I do not claim that b is complete. |

effort: BS 122 lines (`BS.lean`: `registerContent_of_ptrOffsetAt`, `registerUpdate_some`,
`regs_not_indist`, `member_spec`, `member_steps`, `bug_soundness`) plus 88 shared lines in
`Step.lean` (`Sb`/`Sf`, `pGetOffRegs`/`pGetOffStep` parametrised by the result label,
`fstep_pGetOff{,_Sb,_Sf}`, `fstep_eq_of_not_pGetOff`). FS + quantification 123 lines (`FS.lean`:
`pGetOffChanges`, `stepChanged`, `registerUpdate_eq_iff`, `fstep_eq_iff`, `footprint_eq/ne`,
`fix_soundness_footprint`, `member_stepChanged`) plus about 25 lines of witnesses in
`Claims.lean`, all checked by `decide`. `member_stepChanged` reuses `member_spec` and
`registerContent_of_ptrOffsetAt` from BS. FC is 10 lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`, `Lib.nth_error_Z_update`,
`Lib.update_list_Z_eq` and `Lib.flows_L`. FS uses `Lib.update_list_Z_eq`, `Lib.nth_error_Z_eq`,
`Lib.nth_error_Z_some_iff`, `Lib.indist_St_low`, `Lib.indist_list_nth_error_Z_some` and
`Lib.flows_L`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or
`Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPGetOff_1/Axioms.lean`):
```
'IFC.Claims.OpPGetOff_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Little was hard. The structure follows `OpBinOp_1` (the same bug shape: a result label
  replaced by `BOT`). `PGetOff` has one operand register, so there is no operation-specific
  arithmetic.
- Unfolding `fstep` on `PGetOff` means splitting on the atom in r1 down to `Vptr (Ptr fp off)`.
  One lemma, `fstep_pGetOff`, takes the rule's value
  (`run_tmr t .OpPGetOff #v[K] LPC = some (some (resLab K), LPC)`, by `rfl` for each table) and
  is shared by both tables.
- `member_spec`: the nested `match` on the two `ptrOffsetAt` results needs `cases h : …` and the
  named equations. `rfl` does not work, because the scrutinee is not replaced.
- `member_stepChanged` is the one place that needs `Valid`. Without `indist`, st1's pointer could
  be labelled `L`. With `indist`, `indist_atom` gives equal labels and either a hidden label or
  equal pointers, and the second is ruled out by `o1 ≠ o2`.
- There is no well-formedness reasoning: `indist` is the first conjunct of `propSSNI_smart`'s
  answer. In the witnesses, the pointer points into a frame `(0, L)` that is not in memory, which
  is still well formed (stamp `L`), so `decide` closes `Valid`.
