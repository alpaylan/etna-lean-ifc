# IFC/OpMLab_1 claims

Mutant: the `MLab` rule is `≪ TRUE , BOT , LabPC ≫` (base: `≪ TRUE , Lab1 , LabPC ≫`). The step
`MLab r1 r2` writes the label `C` of the frame that `r1` points to into `r2`, labelled `L`
instead of the pointer's label `K`. Nothing else changes.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: st1's PC is observable at `obs`, and both states are at the same `MLab r1 r2` instruction.
The target register r2 exists in both states. In each state, r1 holds a pointer whose label the
observer cannot see (`isHigh k obs`). Both pointers point to existing frames, and the two frames
have different labels.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`. Not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | `member_spec` unpacks b. Each state is at `MLab r1 r2` with `r1 = Vptr pᵢ @ Kᵢ`, `mlab μᵢ pᵢ = some Cᵢ`, `C1 ≠ C2`, and r2 present. `mlab_step_Sb` runs the buggy step to `St im μ σ (r[r2 := Vlab Cᵢ @ L]) (PAtm (j+1) LPC)`. `regs_not_indist` shows the two updated register lists are distinguishable at r2. Then `Lib.indist_St_low` (the PC label is unchanged, so still low) makes `indist` of the outputs false, and `propSSNI_smart` returns `some false`. The `isHigh` conjuncts and the input `indist` are not used. `Valid` only selects the branch of `propSSNI_smart`. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s`, with `s = St [MLab 0 0] mem2 (ST []) [Vptr (Ptr (0,H) 0) @ H] (PAtm 0 L)` and `mem2 = ⟨[(H, [Fr L [], Fr H []])]⟩`. The two states are equal, so the frame labels agree and x is not a member. The buggy result in r0 is `Vlab L @ L`, the base result is `Vlab L @ H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at an `MLab r1 r2` that runs and whose pointer label is not `L` (`mlabChanges`). "Runs" means r1 holds `Vptr p @ K`, `mlab μ p` is defined, and r2 exists. This is a **clean pure input condition**: it reads the instruction at the PC, the register r1, the frame the pointer names, and whether r2 exists. It replays no recursion. `fstep_eq_iff` is the per-state iff. **b ⊆ ¬r** (`member_stepChanged`, already in st1: a high K is not `L`). ¬r ⊄ b. **Collateral change** (in ¬r ∖ b, P holds): `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness` (equal frame labels at a low PC), and `collateral_high_pc_witness : Valid highPcWitness ∧ member highPcWitness = false ∧ stepChanged highPcWitness = true ∧ P highPcWitness`. The second has the pointers of `bsWitness` (frames labelled L vs H) but PC `H`. **Predicate incompleteness**: no witness found. OUTCOME.md reports 0 misses. The informal reason: with a low K, the input `indist` makes the pointers equal, and well-formedness makes the frame's stamp low, so memory indist makes the frame labels equal. Completeness of b is **not** claimed or proved. |

effort: BS 137 lines (`BS.lean`: `registerUpdate_some`, `regs_not_indist`, `highPointerIn_spec`,
`frameLabelsDiffer_spec`, `mlabOperands_spec`, `member_spec`, `mlab_step_Sb`,
`bug_soundness`). Another 99 shared lines are in `Step.lean` (`Sb`/`Sf`, `bugLab`/`baseLab`,
`mlabRegs`/`mlabStep` parametrised by the result label, `fstep_mlab{,_Sb,_Sf}`,
`fstep_eq_of_not_mlab`). FS + quantification took 117 lines (`FS.lean`: `mlabChanges`,
`stepChanged`, `registerUpdate_eq_iff`, `fstep_eq_iff`, `footprint_eq/ne`,
`fix_soundness_footprint`, `ne_bot_of_high`, `member_stepChanged`), plus about 35 lines of
witnesses in `Claims.lean`, all checked by `decide`. `member_stepChanged` reuses `member_spec` and
`frameLabelsDiffer_spec` from BS. FC is 10 lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_list_nth_error_Z_some`, `Lib.nth_error_Z_update`, `Lib.nth_error_Z_some_iff`,
`Lib.update_list_Z_eq` and `Lib.flows_L`. FS uses `Lib.update_list_Z_eq` and
`Lib.nth_error_Z_eq`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`,
`well_formed_iff` or `Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpMLab_1/Axioms.lean`):
```
'IFC.Claims.OpMLab_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMLab_1.collateral_high_pc_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Little was hard; the proof follows the OpBinOp_1 structure (same `BOT` result-label mutation).
- Unfolding `fstep` on `MLab`: the `let C ← mlab μ p` bind and the match on the value in r1
  (`Vint`/`Vlab`/`Vptr`) have to be split separately. One lemma, `fstep_mlab`, takes the rule's
  value `run_tmr t .OpMLab #v[K, C] LPC = some (some (resLab K C), LPC)` (`rfl` for each table).
- In `fstep_eq_iff`, `cases hm : mlab μ p` does not rewrite inside the match. `simp [hm]` is
  needed in both branches.
- Unpacking b: `member` nests three matches (`mlabOperands`, `highPointerIn`,
  `frameLabelsDiffer`). Each helper has a small `_spec` lemma proved with `split at h`.
- No well-formedness reasoning: register r2 of the outputs already makes `indist` false. BS
  does not even need the input `indist`, because b requires st2 to be at the same `MLab` with r2
  present.
