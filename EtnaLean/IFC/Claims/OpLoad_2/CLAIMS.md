# IFC/OpLoad_2 claims

Mutation: the buggy `Load` rule is `≪ TRUE , Lab3 , BOT ≫`. The base rule is
`≪ TRUE , Lab3 , JOIN LabPC (JOIN Lab1 Lab2) ≫`. A `Load` therefore sets the new PC label to
`bot` (= `L`) instead of `LPC ⊔ (K ⊔ C)`, where `LPC` is the old PC label, `K` the pointer label
and `C` the frame label. The result label (the loaded atom's label) is the same in both tables.

Files:
- `Step.lean`: S under both tables.
- `BS.lean`, `FS.lean`.
- `Claims.lean`: FC, and the top-level import.
- `Axioms.lean`.

b: both states are at an enabled `Load r1 r2`. That means register r1 holds a pointer p with
label K, `load μ p` gives a cell, `mlab μ p` gives a frame label C, and register r2 exists.
st1 reads cell a1 and st2 reads cell a2. Then one of two cases holds:
- st1's PC is observable at `lab`, K or C is secret at `lab`, and a1, a2 are distinguishable
  (`indist_atom` false).
- st1's PC is secret at `lab`, and the two states differ observably somewhere the load does not
  overwrite: different PC indices, some register other than r2 distinguishable at `lab`, or
  distinguishable cells a1, a2.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | On a member, both buggy steps run (`fstep_load_of_loadOperands`), write the loaded atom into the destination and set the PC to `(j+1) @ bot`. `bot` is observable at every `lab` (`Lib.flows_bot`). So `propSSNI_smart` returns `some (indist st1' st2' && …)` in both branches: the observable-PC branch, and the hidden-PC branch where st1' and st2' are both low. `indist st1' st2'` then fails, read through `Lib.indist_St_low`. If the PC indices differ, `indist` fails on the PCs. If they are equal, then since `indist` forces `im1 = im2`, both states run the same instruction, so st2's destination is st1's `r2`. After that, a register other than r2 survives the update and still differs (`regs_set_not_indist`, through `regsDifferOutside_spec`), or r2 holds a1 and a2, which are distinguishable (`regs_set_not_indist_at`). As OUTCOME.md predicted, the K/C-secrecy conjunct in the observable branch is not used. Well-formedness of the results never matters. |
| FC | PROVED | `fix_correctness` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` holds by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [Load 0 0] ⟨[(L, [Fr L [0@L]])]⟩ (ST []) [ptr((0,L),0)@L] (PAtm 0 H)`. It is not a member because the two states are equal. Sb gives PC `1@L` and Sf gives `1@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness`, `incompleteness_witness`, `incompleteness_not_P` | **The footprint.** ¬r = `changed x`: some state has `loadOperands st = some (K, C, _, _)` and `LPC ⊔ (K ⊔ C) ≠ bot`, i.e. not all of LPC, K and C are `L` (`join_eq_bot_iff`). This reads only the instruction at the PC, the operand registers, the target frame's label and the PC label, and replays no recursion of S. **b ⊆ ¬r** (`member_changed`): from an observable PC, K or C is secret, so not `L`; from a hidden PC, LPC is not `L`. **Factoring:** P reads the table only through S, so P holds outside the footprint (`P_of_not_changed`), and every failure of P lies in ¬r. **¬r ∖ b** contains both collateral change and predicate incompleteness. *Collateral change* (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. *Predicate incompleteness* (`incompleteness_witness`): `Var L s' s'` with `s' = St [Load 1 0] ⟨[(H, [Fr L [0@L]])]⟩ (ST []) [0@L, ptr((0,H),0)@L] (PAtm 0 H)`. It is Valid, not a member and changed, and P = `some false`. The lowered PC makes the registers roots at `L`, and register 1 reaches the H-stamped frame, so well-formedness fails. This is gap (a) in OUTCOME.md. No projection or refinement was used, because the base label needs the input's LPC, K and C, which the buggy output does not keep. |

effort:
- BS: 114 lines (`BS.lean`: `regsDifferOutside_spec`, `regs_set_not_indist`,
  `regs_set_not_indist_at`, `bug_soundness`, with doc comments). It also uses about 89 shared
  lines of `Step.lean`: `Sb`/`Sf`, `run_tmr_load_Sb`/`_Sf`, `fstep_load`, `registerUpdate_some`,
  `loadOperands_some`, `fstep_load_of_loadOperands`.
- FS (+ quant): 142 lines (`FS.lean`: witness, footprint, `join_eq_bot_iff`, `Sb_eq_Sf_iff`,
  `member_changed`, factoring, the collateral and incompleteness witnesses). It also uses about
  53 FS-only lines of `Step.lean` (`registerUpdate_none`, `fstep_Sb_eq_Sf_of_loadOperands_none`)
  on top of the shared 89.
- FC + `P_of_not_changed`: 20 lines (`Claims.lean`).
- The proof structure is adapted from the sibling `OpLoad_4` proofs. Those files were read, not
  imported; this mutant's `loadOperands` returns `(K, C, a, r2)` and checks the operands in a
  different order.

BS/FS uses Lib correctness? **No.**
- BS uses only basic Lib lemmas: `Lib.indist_St`, `Lib.indist_St_low`, `Lib.flows_bot`,
  `Lib.indist_list_getElem?`, `Lib.indist_list_nth_error_Z_some`, `Lib.update_list_Z_some`,
  `Lib.nth_error_Z_update`. Through `Step.lean` it also uses `Lib.update_list_Z_eq` and
  `Lib.nth_error_Z_some_iff`.
- FS uses only `Lib.flows_L` (in `member_changed`) and the same list lemmas through `Step.lean`.
- Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or `Refine`.
- Only FC, and the extra `P_of_not_changed` (through `Pf_holds`), use
  `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpLoad_2/Axioms.lean`):
```
'IFC.Claims.OpLoad_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_2.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little; most of it was plumbing.
- **The destination is named only once.** `member` takes the destination `r2` from st1 only, so
  BS has to show that st2 loads into the same register. The PC-equality conjunct of the results'
  `indist` gives equal PC indices. Together with `im1 = im2` from the input's `indist`, the two
  instruction lookups then coincide, which identifies the two `Load` instructions. When the
  indices differ, the PC conjunct already fails, so a single `indist_St_low` read covers both
  branches of `member`.
- **Shaping the hypotheses.** `unfold member` left the outer `match x` in place; `simp only
  [member]` reduces it. The two `member` branches had to be merged into one disjunction
  (`hdiff`) before reading the results.
- **No reachability reasoning.** The memory and imem are unchanged by `Load`, so BS needs only
  `indist st1' st2' = false`.
- **Witnesses.** All of them are checked by kernel `decide`, including `well_formed` with its
  fuelled reachability.
- **Not explored.** OUTCOME.md's gap (b), misses that appear only through full-stack comparison
  or register files of different lengths, was not given a witness. Every miss lies in `changed`
  anyway (`P_of_not_changed`).
