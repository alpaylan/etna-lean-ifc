# IFC/OpMSize_1 claims

Mutation: the buggy `MSize` rule is `≪ TRUE , BOT , JOIN (LabPC) (Lab1) ≫` and the base rule is
`≪ TRUE , Lab2 , JOIN (LabPC) (Lab1) ≫`. An `MSize r1 r2` writes the frame size `Vint n` into
`r2`. The buggy table labels it `bot` (= `L`); the base table labels it with the frame's label
`C`. The new PC label `LPC ⊔ K` is the same in both. Files: `Step.lean` (S under both tables),
`BS.lean`, `FS.lean`, `Claims.lean` (FC, the factoring corollaries and the top-level import),
`Axioms.lean`.

b: st1's PC is observable at `lab`, and the instruction there is `MSize r1 r2`. Register `r1`
holds a pointer whose label K is observable, and register `r2` exists. The frame the pointer
refers to exists in both memories, and its size (`msize`) differs between st1 and st2.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | `member_spec` unpacks b. Since st1's PC is low, `Lib.indist_St_low` gives st2 the same imem and PC, and a register list related by `indist_list`. So st2's `r1` holds the same pointer `p @ K` (`indist_atom_iff`, K is low), and st2's `r2` exists (equal lengths). `msize` = some gives `mlab` = some in each state (`mlab_of_msize`). Both buggy steps run (`fstep_msize_Sb`) to PC `(j+1) @ LPC ⊔ K`, which is low, writing `Vint n1 @ L` and `Vint n2 @ L` into `r2`. `propSSNI_smart` takes the "st1 low" branch, and `indist st1' st2'` fails at `r2` because `L` is observable and `n1 ≠ n2`. Well-formedness of the results is never needed. |
| FC | PROVED | `fix_correctness` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`, `Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [MSize 0 0] ⟨[(L, [Fr H []])]⟩ (ST []) [ptr((0,L),0)@L] (PAtm 0 L)`. It is not a member because the frame sizes agree. Sb writes `Vint 0 @ L` and Sf writes `Vint 0 @ H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `member_changed`; `collateral_witness` | ¬r = `changed x`: some state is at an enabled `MSize r1 r2` with frame label `C ≠ bot` (`msizeChanges`). "Enabled" means `r1` holds `Vptr p @ _`, `mlab μ p = some C`, and `r2` exists. The condition reads only the instruction at the PC, the operand registers and the label of the frame they point to. It replays no recursion of S. When it holds, both tables step and differ exactly in the result label of `r2` (`bot` vs `C`, read at index `r2` of the `List.set`). Otherwise they agree: a disabled `MSize` is stuck in both, `C = bot` gives equal results, and every other instruction gives the same step (`fstep_Sb_eq_Sf_of_instr`). **b ⊆ ¬r on valid inputs** (`member_changed`). It is proved indirectly: BS gives ¬P on a member, and outside the footprint P holds (`P_of_not_changed`, which goes through `Pf_holds`). The direct reason is that a low pointer at a low PC is a root, so well-formedness makes the frame's stamp observable, and an observable frame labelled `bot` has the same size in indistinguishable memories. Every failure of P therefore lies in ¬r. ¬r ∖ b: **collateral change** (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness**: no witness found. The OUTCOME.md argument suggests none: results differ from inputs only in `r2` (an int) and in a PC label that is raised, so well-formedness is kept and the only observable difference is the `bot`-labelled size. This is not proved, and b is not claimed complete. No projection or refinement was used: the base label `C` is in the buggy output only through the memory and a pointer that `r2` may have overwritten. |

effort: BS 114 lines (`BS.lean`: `member_spec` ≈ 39 lines and `bug_soundness` ≈ 56 lines, with doc
comments). It also uses ≈ 70 lines of `Step.lean`: `Sb`/`Sf`, `run_tmr_msize_Sb`, `mlab_of_msize`,
`fstep_msize`, `fstep_msize_Sb`, `registerUpdate_some`. FS (+ quant) 139 lines (`FS.lean`:
witness, footprint, `fstep_Sb_eq_Sf_iff`, `Sb_eq_Sf_iff`, factoring, collateral witness). It also
uses ≈ 40 FS-only lines of `Step.lean` (`run_tmr_msize_Sf`, `msize_of_mlab`, `fstep_msize_Sf`,
`fstep_Sb_eq_Sf_of_instr`, `registerUpdate_none`) plus the shared ≈ 70. `Claims.lean` (FC,
`P_of_not_changed`, `member_changed`) is 52 lines.

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_list_nth_error_Z`, `Lib.indist_list_nth_error_Z_some`, `Lib.indist_list_length`,
`Lib.indist_atom_iff`, `Lib.nth_error_Z_some_iff`, `Lib.nth_error_Z_update`,
`Lib.update_list_Z_eq`, `Lib.flows_join_of` and `Lib.flows_bot`. FS and its footprint use only
`Lib.nth_error_Z_some_iff` and `Lib.update_list_Z_eq`. Neither uses `ssni_smart_correct`,
`Steps/`, `Step.wf`, `well_formed_iff` or `Refine`. Only FC, `P_of_not_changed` and
`member_changed` (all through `Pf_holds`) use `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpMSize_1/Axioms.lean`):
```
'IFC.Claims.OpMSize_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. Most of the work was plumbing.
- BS needs st2's step from st1's. `Lib.indist_St_low` (low PC) gives equal imem and PC and an
  `indist_list` on the registers. From that, the pointer register is equal (low label) and `r2`
  is in range (`indist_list_length`). Only `msize` of st2 comes from b; `mlab` follows because
  both read the same `get_memframe` (`mlab_of_msize`).
- In `fstep_Sb_eq_Sf_iff`, for instructions other than `MSize`, a combined `simp` (unfolding
  `msizeChanges` and `fstep` together) timed out at `isDefEq`. Splitting it into
  `fstep_Sb_eq_Sf_of_instr` (`simp only [fstep, …]`, then `rfl` per instruction) and a separate
  `simp` on `msizeChanges` fixed it.
- In the changed branch, the two results differ only in `r.set r2 (Vint n @ bot)` against
  `r.set r2 (Vint n @ C)`. Reading index `r2` (`List.getElem?_set_self`) gives `bot = C`.
- All witnesses, including `well_formed` with its fuelled reachability, are checked by kernel
  `decide`.
