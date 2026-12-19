# IFC/OpMSize_4 claims

Mutation: the `MSize` rule is `≪ TRUE , Lab2 , Lab1 ≫` (buggy) instead of
`≪ TRUE , Lab2 , JOIN LabPC Lab1 ≫` (base). The new PC label of an `MSize` is the pointer label
`K` and drops the current PC label `LPC`. The result label (the frame label `C`) and the result
value (the frame size) are the same in both tables. Files: `Step.lean` (S under both tables),
`BS.lean`, `FS.lean`, `Claims.lean` (FC, and the top-level import), `Axioms.lean`.

b: st1's PC is not observable at the observer label. Both states are about to execute an
`MSize r1 r2` whose pointer register r1 holds a pointer into an existing frame, with a pointer
label that is observable (in st1 and in st2), and r2 exists. The two states can also be told
apart by something the MSize does not overwrite once their PCs are observable: their PC addresses
differ, the two pointer labels differ, their stacks are not `indist_stack`, or some register
other than st1's destination r2 is distinguishable (or the register files have different
lengths).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | On a member, both buggy steps run and write `n @ C` into the destination. `msizeOperands_of_msizeLowPtrLabel` turns b's `get_memframe` check into `mlab`/`msize` success, and `fstep_msize_of_msizeOperands` does the step. Both steps set the PC to `(j+1) @ K`, which is observable. So `propSSNI_smart` takes its "st1 high, st1' low, st2' low" branch and returns `some (indist st1' st2' && …)`. `indist` fails on each disjunct of `observablyApart`: the PC index or the PC label differs (`PAtm` injectivity), or the stack is unchanged and not `indist_stack`, or a register outside the destination differs and survives the update (`regs_set_not_indist`, through `regsDifferExcept_spec`). In the register case, `indist st1' st2'` gives equal imems and PC addresses (`Lib.indist_St_low`). So both states run the same `MSize` and st2's destination is st1's r2. `Valid` is used only to get past the precondition `if`. Well-formedness of the results never matters. |
| FC | PROVED | `fix_correctness` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [MSize 0 0] ⟨[(L, [Fr L [0@L]])]⟩ (ST []) [ptr((0,L),0)@L] (PAtm 0 H)`. It is not a member because the two states are equal. Sb gives PC `1@L`, Sf gives `1@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness`, `incompleteness_witness`, `incompleteness_not_P` | ¬r = `changed x`: some state has `msizeOperands st = some (_, K, _, _)` and `pc_lab ⋢ K` (`msizeChanges`). That is, the state is at an enabled `MSize`: the pointer register holds `Vptr p @ K`, `mlab`/`msize` succeed, and the destination exists. Its PC label does not flow to `K`. The buggy label `K` and the base label `LPC ⊔ K` differ exactly then (`join_eq_right_iff`). The condition reads only the instruction at the PC, the two operand registers, the frame the pointer targets, and the PC label. It replays no recursion of S. **b ⊆ ¬r** (`member_changed`: a hidden LPC cannot flow to an observable K, by `Lib.flows_trans`). Factoring: P reads the table only through S, so outside the footprint P holds (`P_of_not_changed`). Every failure of P therefore lies in ¬r. ¬r ∖ b contains both kinds. **Collateral change** (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness** (`incompleteness_witness`): `Var L s' s'` with `s' = St [MSize 1 0] ⟨[(H, [Fr L [0@L]])]⟩ (ST []) [0@L, ptr((0,H),0)@L] (PAtm 0 H)`. It is Valid, not a member and changed, and P = `some false`. The lowered PC makes the registers roots at `L`, and register 1 still reaches the H-stamped frame. This is a well-formedness failure, gap (3) in OUTCOME.md. No projection or refinement was used: the base label needs the input's LPC, which the buggy output does not keep. |

effort: BS 97 lines (`BS.lean`: `regsDifferExcept_spec`, `regs_set_not_indist`, `bug_soundness`,
with header and doc comments). It also uses ≈ 113 lines of `Step.lean`: `Sb`/`Sf`,
`run_tmr_msize_Sb`/`_Sf`, `msizeOperands`, `fstep_msize`, `registerUpdate_some`,
`msizeOperands_some`, `fstep_msize_of_msizeOperands`, `msizeOperands_of_msizeLowPtrLabel`.
FS (+ quant) 139 lines (`FS.lean`: witness, footprint, `Sb_eq_Sf_iff`, `member_changed`,
factoring, collateral and incompleteness witnesses). It also uses ≈ 51 FS-only lines of
`Step.lean` (`registerUpdate_none`, `fstep_Sb_eq_Sf_of_msizeOperands_none`) plus the shared
≈ 113. FC + `P_of_not_changed` take 19 lines (`Claims.lean`).

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_list_length`, `Lib.indist_list_getElem?`,
`Lib.update_list_Z_some`, and (through `Step.lean`) `Lib.update_list_Z_eq` and
`Lib.nth_error_Z_some_iff`. FS uses only `Lib.flows_trans` (in `member_changed`) and the same
list lemmas through `Step.lean`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`,
`well_formed_iff` or `Refine`. Only FC, and the extra `P_of_not_changed` (through `Pf_holds`), use
`IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpMSize_4/Axioms.lean`):
```
'IFC.Claims.OpMSize_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_4.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little; this mirrors OpLoad_4 (same mechanism: the rule drops `LabPC` from the new
PC label).
- b checks the pointer's frame with `Memory.get_memframe (st_mem st) p.1` directly, while `fstep`
  reads it through `mlab` and `msize`. `msizeOperands_of_msizeLowPtrLabel` bridges the two: after
  destructuring `p = Ptr fp i` and the frame `Fr C data`, both reduce to the same `get_memframe`
  match, which gives `mlab = some C` and `msize = some data.length`.
- Unlike OpLoad_4's b, this b skips only st1's destination r2 and does not require
  st2's destination to be the same. The register disjunct gets it from the results' `indist`
  (`Lib.indist_St_low` gives equal imems and PCs, so the same instruction), not from `Valid`.
- `fstep` on `MSize` went through with one generic lemma (`fstep_msize`), parametrised by any
  table whose `MSize` rule gives `(some C, pcl)`. Both tables do by `rfl` on `run_tmr`.
- All witnesses, including `well_formed` with its fuelled reachability, are checked by kernel
  `decide`.
