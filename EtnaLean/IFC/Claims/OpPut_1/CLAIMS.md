# IFC/OpPut_1 claims

Mutant: the `Put` rule is `≪ TRUE , BOT , BOT ≫` (base: `≪ TRUE , BOT , LabPC ≫`). After
`Put x r`, the new PC is labelled `L` instead of keeping the PC label. The write to `r`
(`Vint x @ L`) and everything else stay the same.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: st1's PC is not observable at `lab`, and both st1 and st2 are about to run a `Put x r` whose
destination register exists. The observer can also already tell the two states apart in a way
the `Put` does not overwrite: (a) the PC indices differ, (b) the full stacks are not
`indist_stack`, or (c) the register files differ in length, or some register other than st1's
destination `r` holds atoms that are not `indist_atom` at `lab`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness` (case (a)) and `bs_witness_regs` (case (c)), each `Valid w ∧ member w = true ∧ ¬ P w` (`decide`) | `member_spec` unpacks b. Each state's buggy step is `St im μ σ rs' (PAtm (j+1) L)`, where `rs'` is `rs` with `r := Vint x @ L` (`fstep_put_Sb`, `registerUpdate_some`). `L` flows to every label, so st1' and st2' are both low and `propSSNI_smart` answers `some (indist lab st1' st2' && …)`. If `indist lab st1' st2'` held, `Lib.indist_St_low` would give equal imems, equal PCs (so `j1 = j2`), related stacks and related registers. (a) contradicts `j1+1 = j2+1`. (b) contradicts the related stacks, since the stack is unchanged. For (c): with `im1 = im2` and `j1 = j2`, both states run the same `Put x r`, so `r1 = r2`. Then `regsDifferOutside_spec` (induction: the lengths differ, or some position `n` with `n ≠ r` holds distinguishable entries) and `regs_not_indist_outside` (an update at `r` keeps both facts) contradict the related registers. `Valid` is used only to get past the precondition. The equal imems come from the assumed `indist lab st1' st2'`, not from `Valid`. No well-formedness reasoning is needed. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s`, where `s = St [Put 0 0, Put 0 0] ∅ (ST []) [Vint 0 @ L] (PAtm 0 H)`. Nothing varies, so it is not a member. The buggy new PC is `(1, L)` and the base one is `(1, H)`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `Put _ r1` whose destination register exists and whose PC label is not `L` (`putChanges`). `fstep_eq_iff` is the per-state iff. This is a **clean pure input condition**: it reads the instruction at the PC, whether its register exists, and the PC label, and it replays no recursion. **b ⊆ ¬r** (`member_stepChanged`: a PC label that does not flow to `lab` is not `L`). ¬r ⊄ b, and ¬r ∖ b contains both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`. The outputs differ but P holds. This covers high-PC inputs where the states agree on everything b checks, and low-PC steps (PC label `M1`, `M2` or `H`) whose results stay well formed. **Predicate incompleteness** (OUTCOME.md's well-formedness gap): `miss_witness_high` (observer `L`, PC `(0, M1)`, not observable) and `miss_witness_low` (observer `H`, PC `(0, M1)`, observable) each prove `Valid w ∧ member w = false ∧ stepChanged w = true ∧ ¬ P w` by `decide`. In both, `w = Var lab s s` with `s` at `Put 0 1`, `r0` an `L`-labelled pointer to the one frame (stamp `M1`) and `r1 = Vint 0 @ L`. Lowering the PC to `L` makes `r0` a root at label `M2`. The result then reaches a frame whose stamp `M1` does not flow to `M2`, so `well_formed st1'` fails. b is not complete, from high PCs and from low PCs. |

effort: BS 129 lines (`BS.lean`: `member_spec`, `regsDifferOutside_spec`,
`regs_not_indist_outside`, `bug_soundness`; the theorem `bug_soundness` itself is 40 lines). It
also uses 83 shared lines in `Step.lean` (`Sb`/`Sf`; `putStep`, parametrised by the new PC label;
`fstep_put{,_Sb,_Sf}`; `fstep_eq_of_not_put`; `registerUpdate_isSome`/`_some`). FS +
quantification took 77 lines (`FS.lean`: `putChanges`, `stepChanged`, `fstep_eq_iff`,
`footprint_eq/ne`, `fix_soundness_footprint`, `member_stepChanged`), plus about 60 lines of
witnesses in `Claims.lean`, all checked by `decide`. `member_stepChanged` reuses `member_spec`
from BS. FC is 12 lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`,
`Lib.nth_error_Z_update`, `Lib.nth_error_Z_eq`, `Lib.update_list_Z_length` and `Lib.flows_bot`.
`Step.lean` and FS use `Lib.update_list_Z_eq`, `Lib.nth_error_Z_eq` and `Lib.flows_bot`. Neither
uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC uses
`IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPut_1/Axioms.lean`):
```
'IFC.Claims.OpPut_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.bs_witness_regs' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.miss_witness_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPut_1.miss_witness_low' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Not much. The mutant has the same shape as OpPcLab_1 (one rule with no side condition, and
  only the new PC label changes), so the proof follows that sibling's structure.
- The only step not in OpPcLab_1 is case (c). b names only st1's destination `r` and does not
  require st2's to be the same. The proof gets `r1 = r2` from the hypothesised
  `indist lab st1' st2'`: it gives equal imems and PCs, hence the same PC index, hence the same
  `Put` instruction. Without this, a `Put` in st2 to a different register could overwrite the
  differing register.
- `regsDifferOutside` walks two lists with a running index `k`. The induction generalises over
  `k` and `rs2`. The result is stated with `List.getElem?` at a `Nat` position, and it is
  converted to `nth_error_Z` only at the use site.
