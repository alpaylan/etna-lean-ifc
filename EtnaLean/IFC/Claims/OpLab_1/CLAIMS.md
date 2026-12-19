# IFC/OpLab_1 claims

Mutant: the `Lab` rule is `≪ TRUE , BOT , BOT ≫` (base: `≪ TRUE , BOT , LabPC ≫`). After a
`Lab r1 r2` the new PC is labelled `L` instead of keeping its label. Nothing else changes: `r2`
gets `Vlab K @ L` in both tables, where K is the label of `r1`.
Files: `Step.lean` (S under both tables, register-range lemmas), `BS.lean`, `FS.lean`,
`Claims.lean` (FC, witnesses), `Axioms.lean`.

b: st1's PC label does not flow to the observer label (the PC is high), and both states run the
same enabled `Lab r1 r2`: it is the instruction at each state's PC, and `0 ≤ r1, r2 <
#registers` in both. On top of that, the two states differ in something the high PC was hiding:
(i) different PC addresses, (ii) stacks that are not `indist_stack`, (iii) register files with
different lengths, or observably different (`indist_atom` fails) at some index other than `r2`
(`regsDifferAwayFrom`), or (iv) different labels on `r1`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`. Not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | `fstep_Sb_of_labEnabled`: each enabled buggy step gives `St im μ σ (rs.set r2.toNat (Vlab K @ L)) (PAtm (j+1) L)`. The new PCs are `L` (`Lib.flows_bot`), so `propSSNI_smart` takes the high → low → low branch and answers `some (indist st1' st2' && …)`. `results_not_indist`: by `Lib.indist_St_low`, `indist` of the results needs equal PCs, related stacks and related registers. Then (i) gives `j1+1 ≠ j2+1`. (ii): the stacks are unchanged. (iii): `regsDifferAwayFrom_set`, by induction on the two lists and the index; writing index n keeps lists that differ away from n distinguishable. (iv): r2 holds `Vlab K1 @ L` vs `Vlab K2 @ L`, which an observer sees. All four disjuncts are used. No well-formedness reasoning. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [Lab 0 0] ∅ (ST []) [Vint 0 @ L] (PAtm 0 H)`. Both states are equal, so nothing differs and it is not a member. The buggy new PC is `PAtm 1 L`, the base one `PAtm 1 H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x` and `footprint_ne : stepChanged x = true → Sb x ≠ Sf x`. Neither needs `Valid`, so both hold under `Valid` too. Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `Lab r1 r2` with both registers in range and a PC label other than `L` (`labChanges`). This is a **clean pure input condition**: it reads the instruction at the PC, the register file's length and the PC label, and replays no recursion. `fstep_eq_iff` is the per-state iff. **b ⊆ ¬r** (`member_stepChanged`: a member's PC is high, so its label is not `L`). ¬r ⊄ b, and ¬r ∖ b has both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`, where the outputs differ but P holds. This kind covers equal states, high PCs with nothing hidden that differs, and low PCs labelled `M1`/`M2`/`H` whose lowered successor stays well formed. **Predicate incompleteness** (b is not complete), two kinds, both `Valid ∧ member = false ∧ stepChanged = true ∧ ¬ P` by `decide`. `miss_wf_witness` is OUTCOME.md's (a): observer `H`, PC `M1` (observable), r0 an `L` pointer to a frame stamped `M1`, instruction `Lab 0 1`. With the PC lowered to `L`, r0 becomes a root at level `L`, so `well_formed` of the result fails; `indist` holds. `miss_instr_witness` is OUTCOME.md's (b): observer `L`, high PCs at addresses 0 and 1 of `[Lab 0 0, Lab 0 1]`. st2 runs a different `Lab`, so `labEnabled st2 0 0` fails. Both results are at observable PCs 1 and 2. |

effort: BS 120 lines (`BS.lean`: `regsDifferAwayFrom_set` (17 lines), `labEnabled_spec`,
`member_spec`, `fstep_Sb_of_labEnabled`, `results_not_indist` (30 lines), `bug_soundness`) plus
109 shared lines in `Step.lean`. The shared lines are `Sb`/`Sf`; `labStep`, parametrised by the
new PC label; `fstep_lab{,_Sb,_Sf}`; `fstep_eq_of_not_lab`; and `regInRange_iff`,
`regInRange_toNat`, `registerUpdate_of_{,not_}inRange`. FS + quantification is 87 lines
(`FS.lean`: `labChanges`, `stepChanged`, `fstep_eq_iff`, `footprint_eq/ne`,
`fix_soundness_footprint`, `member_stepChanged`) plus about 45 lines of witnesses in
`Claims.lean`, all checked by `decide`. FC is 10 lines. Line counts include comments and blank
lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`, the
`indist_list` cons/nil simp lemmas, `Lib.nth_error_Z_eq`, `Lib.flows_bot` and `Lib.flows_L`.
`Step.lean` uses `Lib.update_list_Z_eq` and `Lib.nth_error_Z_some_iff`. FS uses
`Lib.flows_bot`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or
`Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpLab_1/Axioms.lean`):
```
'IFC.Claims.OpLab_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.miss_wf_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLab_1.miss_instr_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- `omega` does not use hypotheses about a variable of type `regId` (an `abbrev` for `Int`). The
  hypotheses `0 ≤ r` and `r < ↑rs.length` that come from unfolding `regInRange` are ignored, and
  `omega` gives a spurious counterexample. `regInRange_toNat` goes through `Int.toNat_lt`
  instead, and every later index argument uses it.
- `rw` cannot rewrite `registerUpdate` inside `labStep`'s `match` (motive), so `simp only` is
  used.
- `regsDifferAwayFrom` has a catch-all `| _, _, _ => true` for different lengths. The lemma
  `regsDifferAwayFrom_set` needs one case per list shape. Both length mismatches close by the
  `indist_list` nil/cons simp lemmas, and no length hypothesis is needed.
- Otherwise the step is simple. The PC is the only thing the mutant changes, so BS needs only
  `indist` of the two results (the first conjunct of `propSSNI_smart`'s answer) and no
  well-formedness reasoning. Well-formedness matters only for the predicate miss
  `miss_wf_witness`.
