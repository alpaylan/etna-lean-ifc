# IFC/OpBRet_5 claims

The mutation changes only the side condition of `OpBRet`. Base: `R ⊔ LPC ⊑ B ⊔ LPC'`
(`LE (JOIN Lab1 LabPC) (JOIN Lab2 Lab3)`). Buggy: `LPC ⊑ B` (`LE LabPC Lab2`). The result label
(`B`) and the PC label (`LPC'`) are the same in both. Neither condition implies the other, so the
step can change in either direction. Files: `Step.lean` (S under both tables), `BS.lean`,
`FS.lean`, `Claims.lean` (FC, factoring, BS witnesses), `Axioms.lean`.

b: st1 runs an enabled `BRet`: its top frame is `SF (PAtm _ LPC') saved r B`, `LPC ⊑ B`, and `r`
exists in the current and in the saved registers. The returned register's label `R` does not flow
to `B ⊔ LPC'`, and the value becomes visible in one of two ways. (a) Leak: st1's PC is observable,
st2's `BRet` is enabled, the frame's `LPC'` and `B` both flow to `lab`, and the two states hold
different atoms in `r`. (b) Pointer exposure: for some label `l` with `LPC' ⊑ l` and `B ⊑ l`, the
returned register holds a pointer `Vptr (Ptr fp _)`, and some frame reachable at `l` from `fp` in
the input memory has a stamp that does not flow to `l`. This must hold in a state whose step P
compares: st1 or st2 when st1's PC is observable; st1 or st2 when st1's PC is unobservable and
both frames return to an observable `LPC'` (with st2 enabled); only st1 when st1 stays
unobservable.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness_leak`, `bs_witness_exposure_low`, `bs_witness_exposure_return`, `bs_witness_exposure_stay` (`Claims.lean`, each Valid ∧ member ∧ `propSSNI_smart = some false`, by `decide`) | Hypotheses: Valid and member. `bret_step`: an enabled `BRet` steps under the buggy table to `PAtm jp LPC'`, with `r` written into `saved` at label `B`. The result's PC is observable iff `returnAddrObservable`, and `exposesUnstamped` makes the result not well formed. That last fact is `not_wf_of_returnsUnstampedPointer`: the returned pointer, now labelled `B ⊑ l` in registers observable at `l`, is an `l`-root of the result (`Reach.root`). The input's `reachable_from_root_set … [] [fp]` reads only the memory, which is unchanged (`reachable_from_root_set_congr`), so every frame it lists is `Reach`-able in the result (`reachable_from_root_set_sound`). One of those frames is stamped above `l`, so the result is not `WF` (`well_formed_iff`). Case (a) is `leak_not_indist`: at the observable PC, `indist` gives the same observable top frame (`indist_stackFrame_iff`) and the same label at `r` (`indist_atom_iff`). So different returned atoms carry different values, and at the observable label `B` the results are distinguishable. `bug_soundness` then walks `propSSNI_smart`'s three branches. Valid is used for the precondition, and in (a) for `indist` of the inputs. The conjunct `returnedAboveFrame` is not used, as OUTCOME.md predicted. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: lab `L`, st1 = st2 = `St [BRet] ∅ (ST [SF (PAtm 0 L) [0@L] 0 L]) [0@H] (PAtm 0 L)`. It is Valid. It is outside b because the two returned atoms are equal and are not pointers. The buggy step goes through (`L ⊑ L`), while the base step is stuck (`H ⊔ L ⋢ L ⊔ L`). Checked by `decide`. |
| FS quantified | exact footprint, PROVED. It is a clean pure input condition, **not** a control-flow footprint. A factoring lemma is included. | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x`, for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_unchanged`; witnesses `wCollateral_collateral`, `wBaseOnly_collateral` | `unchanged x = !bretChanged st1 && !bretChanged st2`. `bretChanged st` holds when st is at a `BRet` with top frame `SF (PAtm _ LPC') saved r1 B`, `registerContent regs r1 = some (Atm _ R)`, `(registerContent saved r1).isSome`, and `(LPC ⊑ B) ≠ (R ⊔ LPC ⊑ B ⊔ LPC')`. It reads only the instruction at the PC, the top frame, the result register and the labels the rule reads. **Footprint vs b:** **b ⊆ ¬r on every input**, without Valid (`member_changed`). Every disjunct of b puts some compared state at an enabled `BRet` (`LPC ⊑ B`) with `R ⋢ B ⊔ LPC'`, so the base condition fails there (`changed_of_returnedAboveFrame`). **Factoring:** P reads the table only through S (`propSSNI_smart_eq_of_steps_eq`), so P holds wherever r holds (`P_of_unchanged`), and every failure of P lies in ¬r. **¬r ∖ b ≠ ∅**, and both witnesses found are **collateral changes**. `wCollateral_collateral` (the FS witness): the buggy step succeeds where the base step is stuck, and P holds. `wBaseOnly_collateral`: PC `M1`, return to `M1`, `B = L`, register at `L`. The base step succeeds (`L ⊔ M1 ⊑ L ⊔ M1`) and the buggy one is stuck (`M1 ⋢ L`), so P is a discard. No predicate-incompleteness witness (Valid, ¬member, ¬P) was found. Completeness of b is **not** claimed. |

effort: the shared step lemmas in `Step.lean` take 73 lines: the two `run_tmr` BRet lemmas, `fstep_BRet`, `fstep_eq_of_not_BRet`, `registerUpdate_isSome` and `exists_registerUpdate`, adapted from OpBRet_2.

BS takes 220 lines (`BS.lean`), plus 31 lines for the four `bs_witness_*` in `Claims.lean`:
- header: 23;
- decoding b (`bretFrame_some`, `bretEnabled_true`): 23;
- `fstep_Sb_of_frame`: 18;
- case (b), pointer exposure (`reachable_from_root_set_congr`, `not_wf_of_returnsUnstampedPointer`, `bret_step`): 60;
- case (a), the leak (`regs_distinct`, `leak_not_indist`): 53;
- `bug_soundness`: 43.

FS plus quantification takes 148 lines (`FS.lean`), plus 14 lines of factoring in `Claims.lean`:
- header: 20;
- `Sb`/`Sf`, the footprint and its exactness: 61;
- `changed_of_returnedAboveFrame` and `member_changed`: 37;
- witnesses: 30.

FC takes about 26 lines (`Claims.lean`, with its header). All line counts are non-blank lines, docs included.

BS/FS use Lib correctness? **no**:
- BS uses the list lemmas of `Lib/Lists.lean` (`nth_error_Z_update`, `mem_of_nth_error_Z`, `indist_list_nth_error_Z_some`, and `update_list_Z_eq` / `nth_error_Z_eq` through `registerUpdate_isSome`).
- BS uses the `indist` eliminators of `Lib/Indist.lean` (`indist_St_low`, `indist_stackFrame_iff`, `indist_atom_iff`).
- BS uses the basic reachability lemmas of `Lib/Reach.lean` (`Reach`, `reachable_from_root_set_sound`, `well_formed_iff`).
- FS uses `Step.lean`, BS's decoders `bretEnabled_true` / `bretFrame_some`, and the lattice (`flows_join`).
- Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf` or `Refine`. The witnesses are checked by kernel `decide` on the actual `indist` and `well_formed`.
- Only FC and the factoring corollary `P_of_unchanged` use `ssni_smart_correct`, through `pf_holds`.

axioms (`lake lean EtnaLean/IFC/Claims/OpBRet_5/Axioms.lean`):
```
'IFC.Claims.OpBRet_5.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.bs_witness_leak' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.bs_witness_exposure_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.bs_witness_exposure_return' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.bs_witness_exposure_stay' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.P_of_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBRet_5.wBaseOnly_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: less than OUTCOME.md expected. The main points:
- **Case (b) needs only one direction.** OUTCOME.md expected a union lemma for `reachable` on the post-step state, with a fuel bound and order independence. BS only needs the sound direction: every frame in the input's `reachable_from_root_set … [] [fp]` is `Reach`-able in the result. Lib's `reachable_from_root_set_sound` holds for any fuel. It applies once a 6-line `reachable_from_root_set_congr` shows the function reads only the memory, and `fp` is a root of the result. `well_formed_iff` then turns the high stamp into `well_formed = false`. No fuel bound and no completeness were needed.
- **The high-PC branch returning to an observable PC needs no `cropTop` reasoning.** b asks for st2's enabledness and `returnAddrObservable` directly, and b's only failure mode there is (b), which is per state. A leak cannot happen in that branch, because the buggy `LPC ⊑ B` with a high PC makes `B` high.
- **Lean details.**
  - The `rw` with `reachable_from_root_set_congr` needed `(st := st)` pinned, because `rfl` let unification pick the wrong state.
  - `if_pos` / `if_neg` are deprecated in this toolchain, so the `if`s in `member` are discharged with `simp only [h, ite_true]`.
  - The `run_tmr` reduction follows the OpBRet_6 pattern: `show` the reduced `match`, then `cases … <;> rfl`.
- **The footprint vs b.** b ⊆ ¬r holds even without Valid, because b's `returnedAboveFrame` conjuncts, unused in BS, are exactly what makes the base condition fail.
