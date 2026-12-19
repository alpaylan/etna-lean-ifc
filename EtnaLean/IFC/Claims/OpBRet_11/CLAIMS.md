# IFC/OpBRet_11 claims

Mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpBRet_11.lean`): `BRet`'s rule
`≪ LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3) , Lab2 , Lab3 ≫` becomes
`≪ LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3) , Lab2 , BOT ≫`. The side condition `R ⊔ LPC ⊑ B ⊔ LPC'`
and the result label `B` stay the same. The new PC label is `bot` (= `L`) instead of the return
address's label `LPC'`. Both tables step on exactly the same inputs, and their results differ
only in the PC label. Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean`
(FC, `P_of_unchanged`, the BS witness), `Axioms.lean`.

b: both states are about to execute `BRet`, and both can return. "Can return" means: the top
frame's result register `r` holds an atom in the current registers, `r` is an index into the
frame's saved registers, and (that atom's label ⊔ PC label) ⊑ (frame's result label ⊔
return-address label). In addition, the first state's return address is not observable at the
observer label. Finally, the two stacks differ in a way the observer can see, away from the
result registers: the top frames' return addresses `j` differ, or their saved register lists
have different lengths, or at some index that is neither frame's result register the saved
atoms are distinguishable, or the frames below the top frames are not `indist_stack`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` (`BS.lean`); non-vacuity `bs_witness` (`Claims.lean`: valid, in b, `propSSNI_smart = some false`, by `decide`) | On a member, both buggy steps succeed (`canReturn_step`). Each pops the top frame, writes the result into the saved registers, and returns to `PAtm j bot`. `bot` flows to every observer, so `propSSNI_smart` answers `some (indist lab st1' st2' && …)` in both branches. With a low st1 PC, st2 steps. With a high one, st1' and st2' are both low. With observable PCs, `indist` needs equal PCs, related stacks and related registers (`indist_St_low`). Each disjunct of `framesDiffer` breaks one of them (`returned_not_indist`). The update keeps the register count and leaves indices other than the result register unchanged (`update_list_Z_length`, `nth_error_Z_update`). `savedDiffer`'s Int index from 0 becomes a `Nat` list index (`savedDiffer_true`). `Valid` is used only to get past the precondition `if`. `highReturn` and the inputs' indistinguishability are not used, and `well_formed` of the results never matters. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted : Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral` (`decide`) | `wCollateral`: observer `L`, one state against itself: `St [BRet] ∅ (ST [SF (PAtm 0 M1) [0@L] 0 L]) [0@L] (PAtm 0 L)`. It is not a member because nothing differs. The buggy step returns to `0@L`, the base step to `0@M1`. |
| FS quantified | exact footprint, PROVED; a **clean pure input condition**, not a control-flow footprint | `step_eq_iff_unchanged : Sb x = Sf x ↔ unchanged x = true` (for every x, no `Valid` needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf` and `P_of_unchanged`; `wCollateral_collateral`, `wIncomplete_incomplete` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st` holds when st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r B`, `registerContent regs r = some (Atm _ R)`, `registerContent saved r` is some, `R ⊔ LPC ⊑ B ⊔ LPC'`, and `LPC' ≠ bot`. It reads the instruction at the PC, the top frame, the result register and the labels the rule reads, and replays nothing. Per state: `fstep_eq_iff_not_bretChanged` (in the stepping case the results are equal iff `PAtm jp bot = PAtm jp LPC'`). There is no stuck/non-stuck direction, because both tables share the side condition. Footprint vs b: **b ⊆ ¬r**, without needing Valid (`member_changed`: st1's `canReturn` is exactly the stepping part, and `highReturn` gives `LPC' ⋢ lab`, hence `LPC' ≠ bot`). Factoring: P reads the table only through S (`propSSNI_smart_eq_of_steps_eq`), so P holds wherever r holds (`P_of_unchanged`), and every failure of P lies in ¬r. **¬r ∖ b ≠ ∅**, and it contains both kinds of input. (i) **Collateral change**: `wCollateral_collateral` (the FS witness is changed, and P holds). (ii) **Predicate incompleteness**: `wIncomplete_incomplete`, observer `L`, `St [BRet] ∅ (ST [SF (PAtm 0 H) [0@L] 0 L]) [n@L] (PAtm 0 H)` for n = 0 vs n = 1. It is Valid (high PCs, the high frame is cropped), changed, and not a member: the frames agree everywhere, and the only difference is the returned register, which is the result register. The buggy returns land at `0@L` with registers `[0@L]` vs `[1@L]`, so ¬P. This is gap (1) of OUTCOME.md. No projection or refinement is used: the base PC label `LPC'` is not kept in the buggy output (the frame is popped), so no `r` with `Sf x = r (Sb x)` exists. |

effort: shared step lemmas in `Step.lean`, 106 non-blank lines: `Sb`/`Sf`, both `run_tmr` BRet
facts, generic `fstep_BRet`, `fstep_Sb_BRet`, `fstep_Sf_BRet`, `fstep_eq_of_not_BRet`,
`registerUpdate_isSome`, `exists_registerUpdate`. Of these, about 40 lines (`Sf`,
`run_tmr_Sf_BRet`, `fstep_Sf_BRet`, `fstep_eq_of_not_BRet`) are used only by FS. BS: 113
non-blank lines (`BS.lean`, docs included: `atBRet_true`, `canReturn_step`, `savedDiffer_true`,
`returned_not_indist`, `bug_soundness`), plus 15 lines for `bs_witness` in `Claims.lean`.
FS + quantification: 146 non-blank lines (`FS.lean`): footprint, exactness and `member_changed`
about 105, factoring 10, witnesses 31. It reuses `atBRet_true` from `BS.lean`. FC +
`P_of_unchanged`: 12 lines in `Claims.lean`.

Does BS/FS use Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib/Lists.lean`
(`update_list_Z_eq` through `registerUpdate_isSome`, `update_list_Z_length`,
`nth_error_Z_update`, `nth_error_Z_eq`, `indist_list_length`, `indist_list_getElem?`),
`Lib/Indist.lean`'s `indist_St_low` and `indist_stack_iff`, and the lattice's `flows_bot`. FS uses
only `Step.lean`'s lemmas, `nth_error_Z_eq` / `update_list_Z_eq` (through `registerUpdate_isSome`)
and `flows_bot`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or
`Refine`. Only FC and the extra `P_of_unchanged` (through `pf_holds`) use
`IFC.Lib.ssni_smart_correct`. The witnesses are checked by kernel `decide` on the actual `indist`
and `well_formed`.

axioms (`lake lean EtnaLean/IFC/Claims/OpBRet_11/Axioms.lean`):
```
'IFC.Claims.OpBRet_11.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.P_of_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_11.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. OUTCOME.md's list was accurate, but each item turned out to be short:
- Unfolding `fstep` on `BRet` follows the OpBRet_6 pattern. A generic `fstep_BRet` for any
  table, then the `run_tmr` facts by `show` + `cases` on the side condition. The
  `#v[R, B, LPC'][i]` projections do not reduce under `simp`.
- `canReturn` gives the side condition and the existence of the result slot directly. The
  existence of the slot becomes "`registerUpdate` succeeds" via `registerUpdate_isSome`.
- The two SSNI branches needed no separate reasoning: once both steps are rewritten, one `simp`
  with `flows_bot` closes both, because in each the answer is `some (indist st1' st2' && …)`.
- `savedDiffer` (Int index from `n`, skipping both result registers) is related to list
  positions by a short induction returning a `Nat` index `k` with `n + k ≠ r1, r2` (`omega`). At
  `n = 0`, `nth_error_Z` at `↑k` is `l[k]?`.
- Lean details. `exists_registerUpdate` needed its implicit arguments pinned, or `simp` saw a
  metavariable goal. In the footprint's iff, `cases` on the side condition did not rewrite the
  `bretChanged` side, so it uses `by_cases` + `simp [hf]`. `simp [eq_comm]` looped, and an
  explicit `exact eq_comm` replaced it.
