# IFC/OpPGetOff_2 claims

Mutation (`Variants/Sf.lean` vs `Variants/Sb_OpPGetOff_2.lean`): `PGetOff`'s rule
`≪ TRUE , Lab1 , LabPC ≫` becomes `≪ TRUE , Lab1 , BOT ≫`. Both tables write the same atom
`Vint off @ K` (K = the label of the pointer in r1) into r2. The new PC label is `bot` (= `L`)
instead of the old PC label LPC. Both tables step on exactly the same inputs, and the results
differ only in the PC label. Files: `Step.lean` (S, and the `PGetOff` step under either table as
`pgetoffStep` with the new PC label as a parameter), `BS.lean`, `FS.lean` (footprint and
witnesses), `Claims.lean` (FC), `Axioms.lean`.

b: both states are about to run `PGetOff r1 r2`, and st1's PC label does not flow to the
observer label. Both steps can run: r1 holds a pointer and register r2 exists, in each state.
And the two states differ in something the observer could see once the PC became observable:
different PC indices, stacks that are not `indist_stack` as whole stacks (no `cropTop`),
register files that differ in length or in a register other than r2 (`regsAgreeExcept`, skipping
st1's r2), or r1 pointers whose labels differ, or whose label is observable and whose offsets
differ (`offsetsAgree`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` (`BS.lean`); non-vacuity `bs_witness` (`FS.lean`) | On a member, both buggy steps run (`fstep_Sb_enabled`). Each goes to PC `(j_i + 1, L)` with r2 set by `List.set` (`registerUpdate_of_regInRange`). st1 is high and both results are low, so `propSSNI_smart` answers `some (indist st1' st2' && …)`. Suppose `indist st1' st2'` held. `Lib.indist_St_low` then gives equal imems, `j1 = j2`, related full stacks and related updated registers. Equal imem and index mean the same `PGetOff r1 r2` in both states, so `b1 = b2`. The updated registers then give `regsAgreeExcept lab r2 0` (`regsAgreeExcept_of_indist_set`). At index r2 they give `indist_atom (Vint off1 @K1) (Vint off2 @K2)`, which is `offsetsAgree` (`offsetsAgree_of_indist_atom`). So the whole conjunction that `member` negates would hold, a contradiction. Well-formedness of the results is never needed. Valid is used only to discharge the precondition `if`. `bs_witness` (by `decide`): observer `L`, PC `H`, r1 = `ptr (0,L) 0` vs `ptr (0,L) 1` at `L`, so `¬P`. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`, `Claims.lean`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules` is `default_table` by `rfl`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [PGetOff 0 1] ∅ (ST []) [Vptr (Ptr (0,L) 0) @L, Vint 0 @L] (PAtm 0 H)`. It is not a member: the two states are equal, so nothing differs. The buggy step gives PC `(1, L)`, the base step `(1, H)`. |
| FS quantified | exact footprint, PROVED. It is a **clean pure input condition**, not a control-flow footprint. | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs Valid; per state `fstep_eq_iff : fstep Sb st = fstep Sf st ↔ pgetoffChanges st = false`); restricted FS `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`; `member_stepChanged : member x = true → stepChanged x = true`; `collateral_witness`, `miss_witness` | r = `¬ stepChanged`. `stepChanged x = pgetoffChanges st1 \|\| pgetoffChanges st2`. `pgetoffChanges st` holds when st is at `PGetOff r1 r2`, r1 holds a pointer (`ptrOffsetIn` is some), r2 exists (`regInRange`), and `pc_lab ≠ bot`. It reads only the instruction at the PC, the type of r1, the register count and the PC label, and replays no recursion. **b ⊆ ¬r** (`member_stepChanged`): st1's PC does not flow to lab, so it is not `L`, and b's own operand conditions are the rest. Valid is not needed. **¬r ⊄ b**, and ¬r ∖ b has both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`. The outputs differ but P holds, because equal states stay indistinguishable and the pointer to a block stamped `L` keeps the result well formed. **Predicate incompleteness**: `miss_witness : Valid missWitness ∧ member missWitness = false ∧ stepChanged missWitness = true ∧ ¬ P missWitness`. This is the gap OUTCOME.md predicted and left out of b. `missWitness` is `fsWitness` with r1 = `Vptr (Ptr (0,H) 0) @L`, two equal states. Under PC `H` the registers are not a root at `L`, so the input is well formed. The buggy step lowers the PC to `L`, the `L` pointer becomes a root at `L` and reaches a block stamped `H`, so `well_formed st1' = false`. Completeness of b is not claimed. |

effort: BS 161 lines (`BS.lean`, 147 non-blank): `regsAgreeExcept_of_indist`,
`regsAgreeExcept_of_indist_set`, `offsetsAgree_of_indist_atom`, `pgetoffAt_spec`,
`ptrOffsetIn_spec`, `member_spec`, `fstep_Sb_enabled`, `bug_soundness`. FS + quantification 138
lines (`FS.lean`, 117 non-blank): `pgetoffChanges`, `stepChanged`, `fstep_eq_iff`,
`footprint_eq`, `footprint_ne`, `fix_soundness_footprint`, `member_stepChanged`, and the four
witnesses (`fsWitness`, collateral, miss, BS non-vacuity), each checked by `decide`. FS also reuses
`member_spec` from `BS.lean` in `member_stepChanged`. BS and FS share `Step.lean` (85 lines, 75
non-blank): `Sb`/`Sf`, `pgetoffStep`, `fstep_pgetoff_Sb`/`fstep_pgetoff_Sf`,
`registerUpdate_of_regInRange`, `regInRange_of_registerUpdate`. FC is 4 lines in `Claims.lean`.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff` (`Lib/Indist.lean`), `Lib.indist_list_cons`, `Lib.indist_list_length`,
`Lib.indist_list_getElem?` (`Lib/Lists.lean`), `Lib.flows_L` (`Lib/Lattice.lean`), and through
`Step.lean` `Lib.nth_error_Z_some_iff`, `Lib.update_list_Z_eq`, `Lib.update_list_Z_some`. FS uses
only the `Step.lean` lemmas, `member_spec` and `Lib.flows_L`. Neither uses `ssni_smart_correct`,
`Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPGetOff_2/Axioms.lean`):
```
'IFC.Claims.OpPGetOff_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPGetOff_2.miss_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little; the proof follows OpBinOp_4's.
- b compares registers with st1's r2 only (`regsAgreeExcept lab b1 0`), and it does not require
  the two states to run the same instruction. Proving `indist` of the results false by
  contradiction sidesteps this: `indist` of the low results already gives equal imems and PC
  indices, hence the same `PGetOff r1 r2`. So there is no case split on whether `b1 = b2`.
- The register bookkeeping goes in the direction "related after `List.set` at k ⇒
  `regsAgreeExcept` skipping k" (`Int` offset `n + k` against a `Nat` index). This is one
  induction that carries the offset, plus a helper for the tail after k. The opposite direction
  ("a difference survives the update") would need a pointwise characterization instead.
- Unfolding `fstep` for `PGetOff`: `split` on the nested `match` failed. Explicit `cases` on
  `registerContent r r1`, then the value and the pointer, then `registerUpdate`, works. The
  `registerUpdate` term in the goal sometimes needs `hu` passed to `simp` explicitly, because
  `cases hu : …` does not rewrite it there.
- No well-formedness reasoning was needed. The miss and collateral witnesses evaluate
  `well_formed` by plain `decide`.
