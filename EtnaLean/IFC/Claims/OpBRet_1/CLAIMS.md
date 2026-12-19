# IFC/OpBRet_1 claims

The mutation drops the side condition of `OpBRet`. Base: `≪ LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3) , Lab2 , Lab3 ≫`, so a return needs `R ⊔ LPC ⊑ B ⊔ LPC'`, where `R` is the label of the result register, `LPC` the current PC label, `B` the frame's result label and `LPC'` the label of the return address. Buggy: `≪ TRUE , Lab2 , Lab3 ≫`. The result labels (`B` for the returned atom, `LPC'` for the new PC) are the same in both tables. So the buggy table steps wherever the base table does, with the same result, and it also steps where the base condition fails.

b: both states are about to execute `BRet`, and their top stack frames have the same return address, the same result register r1 and the same result label B. The return address's label LPC' and B are both observable at `lab`. r1 is a valid index into both frames' saved registers. The current values of register r1 differ between the two states.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness_low`, `bs_witness_high` (`Claims.lean`) | Hypotheses: Valid and member. b supplies everything both buggy steps need: `BRet` at both PCs, the same frame `SF (PAtm jp LPC') saved_i r1 B`, r1 inside `saved_i` (`inRange` ⇒ `registerUpdate` succeeds, `registerUpdate_isSome_of_inRange`), and r1 inside the current registers (`valuesDiffer`). The buggy `BRet` has no side condition, so both states step (`fstep_Sb_BRet`) to the same observable PC `PAtm jp LPC'`. Their register r1 holds `Atm v1 B` vs `Atm v2 B`, with `v1 ≠ v2` and B observable, so `indist` fails on the results (`regs_distinct`, via `indist_St_low` and `indist_list_nth_error_Z_some`). Both branches of `propSSNI_smart` (st1's PC observable or not) then answer `some false`. Valid is used only for the precondition of `propSSNI_smart`. Witnesses (checked by `decide`): observer `L`, PC `L`, r1 at `H` holding `0` vs `1` (low branch); PC `H`, r1 at `L` holding `0` vs `1` (high branch). Both give `some false`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: observer `L`, st1 = st2 = `St [BRet] ∅ (ST [SF (PAtm 0 L) [0@L] 0 L]) [0@L] (PAtm 0 H)`. It is Valid, and outside b because the values are equal. The buggy step goes through, while the base step is stuck (`L ⊔ H ⋢ L ⊔ L`). Checked by `decide`. |
| FS quantified | exact footprint, PROVED. It is a clean pure input condition, **not** a control-flow footprint. There is also a direction (refinement) lemma and a factoring lemma. | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x`, for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `sf_refines_sb`, `fstep_Sb_of_Sf`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_unchanged`; witnesses `wCollateral_collateral`, `wIncomplete_incomplete` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st` holds when st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r1 B`, `registerContent regs r1 = some (Atm _ R)`, `(registerContent saved r1).isSome`, and `R ⊔ LPC ⋢ B ⊔ LPC'`. It reads only the instruction at the PC, the top frame, the result register and the labels the rule reads. On a changed state the buggy step succeeds and the base step is `none`. The change runs in one direction: the base table refines the buggy one (`sf_refines_sb`, via `Lib/Refine.lean`), so every base step is a buggy step (`fstep_Sb_of_Sf`). No refinement `Sf x = r (Sb x)` is used: the buggy output does not record `R` or `LPC`, so whether the base step was stuck cannot be recovered from `Sb x` alone. **Footprint vs b:** **b ⊆ ¬r** on valid inputs (`member_changed`, proved directly, without BS/FC). If the base condition held on st1, then since `B ⊔ LPC'` is observable, both `LPC` and `R` would be observable. Valid would then make the two r1 values equal (`indist_St_low`, `indist_list_nth_error_Z_some`, `indist_atom_iff`), which b rules out. Valid is needed here, because b alone does not relate st1's and st2's registers. **Factoring:** P reads the table only through S (`propSSNI_smart_eq_of_steps_eq`), so P holds wherever r holds (`P_of_unchanged`), and every failure of P lies in ¬r. **¬r ∖ b ≠ ∅**, and it splits into two kinds. (i) **Collateral change**: `wCollateral_collateral` (the FS witness: changed, and P holds). (ii) **Predicate incompleteness**: `wIncomplete_incomplete` (Valid, not a member, changed, ¬P). It is the same state but with r1 holding `Vptr (Ptr (0,H) 0)` at `L` under PC `H`. At `L` the registers are not a root under the high PC, so the input is well formed. The buggy step returns the pointer at `L` to PC `L`, where it reaches a frame stamped `H`, so the result is not `well_formed`. This is the failure mode OUTCOME.md predicted and left out of b. |

effort: the shared step lemmas in `Step.lean` take 75 lines: the two `run_tmr` BRet lemmas, `fstep_BRet`, `fstep_eq_of_not_BRet`, `registerUpdate_isSome` and `registerUpdate_isSome_of_inRange`.

BS takes 117 lines (`BS.lean`), plus 19 lines for the two `bs_witness_*` in `Claims.lean`:
- header: 17;
- decoding b (`atBRet_true`, `valuesDiffer_true`, `topFrame_some`, `bretLeak_true`): 42;
- `fstep_Sb_BRet` and `regs_distinct`: 21;
- `bug_soundness`: 37.

FS plus quantification takes 156 lines (`FS.lean`), plus 13 lines of factoring in `Claims.lean`:
- header: 21;
- `Sb`/`Sf`, the refinement, the footprint and its exactness: 78;
- `member_changed`: 33;
- witnesses: 24.

FC takes about 12 lines (`Claims.lean`). All line counts are non-blank lines, docs included.

BS/FS use Lib correctness? **no**:
- BS uses the list lemmas of `Lib/Lists.lean` (`update_list_Z_eq`, `nth_error_Z_eq`, `nth_error_Z_update`, `indist_list_nth_error_Z_some`) and the `indist` eliminators of `Lib/Indist.lean` (`indist_St_low`, `indist_atom_iff`).
- FS uses the same lemmas, plus the lattice (`flows_trans`, `flows_join_of`, `flows_of_join_left`, `flows_of_join_right`) in `member_changed`, and `Lib/Refine.lean` (`fstep_refine`, `RuleRefines.refl`) for the direction lemma.
- Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf` or `well_formed_iff`. The witnesses are checked by `decide` on the actual `well_formed`/`indist`.
- Only FC and the factoring corollary `P_of_unchanged` use `ssni_smart_correct`, through `pf_holds`.

axioms:
```
'IFC.Claims.OpBRet_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.bs_witness_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.bs_witness_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.sf_refines_sb' depends on axioms: [propext]
'IFC.Claims.OpBRet_1.fstep_Sb_of_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.P_of_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_1.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. b states the frame equalities and the index condition explicitly, so BS
needs no `cropTop` or `indist_stackFrame` reasoning. The previous prover's `Step.lean` and
`BS.lean` were nearly complete and needed two repairs:
- `registerUpdate_isSome_of_inRange`: `omega` found no usable constraints (the index has type
  `regId`, an abbreviation of `Int`). It is now proved by `Int.toNat_lt`.
- `bretLeak_true`: the destructuring pattern had one nesting level too many for the
  left-associated `&&` chain, and `isLow` had to be unfolded.

FS followed the OpBRet_4 template (also a mutation that only adds `BRet` steps).
`member_changed` is the one step that needs Valid: it needs `indist` to tie st1's r1 label to
the equality of the two values.
