# IFC/OpMSize_2 claims

Mutation: the `MSize` rule is `≪ TRUE , Lab2 , BOT ≫` (buggy) instead of
`≪ TRUE , Lab2 , JOIN LabPC Lab1 ≫` (base). An `MSize` sets the new PC label to `L`. It drops
both the current PC label `LPC` and the pointer label `K`. The result label (`Lab2`, the frame
label `C`) is the same in both tables. Files: `Step.lean` (S under both tables), `BS.lean`,
`FS.lean`, `Claims.lean` (FC, BS witnesses, `P_of_not_changed`, the top-level import),
`Axioms.lean`.

b: both states are at an `MSize r1 r2` whose operands exist (`r1` holds a pointer to an existing
frame, `r2` exists; in st2 at st2's own PC). Two pointed frames "differ visibly" when their labels
differ, or when they share a label observable at `lab` and their sizes differ. b holds in two
cases:
- (A) the PC is observable, the pointer in `r1` has a secret label, and the frames differ visibly;
- (B) the PC is secret, and either the frames differ visibly or the states differ in something
  only the secret PC hid. That is: the PC indices differ, the uncropped stacks are distinguishable,
  or a register other than `r2` is distinguishable (or the register files have different lengths).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness_lowPc` (case A), `bs_witness_highPc` (case B), both `Valid w ∧ member w = true ∧ ¬ P w` by `decide` | On a member, both buggy steps run (`fstep_msize_of_msizeOperands`). Each writes `Vint n @ C` into its destination and sets the PC to `(j+1) @ L`, which is observable. So `propSSNI_smart` answers `some (indist st1' st2' && …)`: in the "st1 low" branch for (A), and in the "st1 high, st1' low, st2' low" branch for (B). One lemma, `results_indist`, covers both cases. If `indist st1' st2'` holds, then by `Lib.indist_St_low` at PC label `L` the PC indices are equal. Then (same imem) both states run the same instruction, so they have the same destination. The stacks are also indistinguishable. `regsDifferExcept` is false (`regs_set_not_indist`). `frameMetaDiffers` is false: otherwise the destination holds distinguishable atoms (`atom_not_indist_of_frameMetaDiffers`, `regs_set_not_indist_at`). Each disjunct of b contradicts one of these. `Valid` is used only to get past the precondition `if`. The "pointer is secret" conjunct of (A) is not needed. Well-formedness of the results never matters. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [MSize 0 0] ⟨[(L, [Fr L []])]⟩ (ST []) [ptr((0,L),0)@L] (PAtm 0 H)`. It is not a member, because the two states are equal. Sb gives PC `1@L`; Sf gives `1@(H ⊔ L) = 1@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness`, `incompleteness_witness`, `incompleteness_not_P` | ¬r is `changed x`: some state has `msizeOperands st = some (K, _, _, _)` and `pc_lab ⊔ K ≠ L` (`msizeChanges`). That is, the state is at an enabled `MSize` (pointer register, `mlab`/`msize` defined, destination exists) and the base PC label `LPC ⊔ K` is not the buggy `L` (`join_eq_bot_iff`). The condition reads only the instruction at the PC, the operand registers and the frame they point to. It replays no recursion of S. **b ⊆ ¬r** (`member_changed`): in (A), K is secret, so K ≠ L; in (B), LPC is secret, so LPC ≠ L. Factoring: P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`). So P holds outside the footprint (`P_of_not_changed`), and every failure of P lies in ¬r. ¬r ∖ b contains both kinds. **Collateral change** (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness** (`incompleteness_witness`): `Var L s' s'` with `s' = St [MSize 0 1] ⟨[(H, [Fr L []])]⟩ (ST []) [ptr((0,H),0)@L, 0@L] (PAtm 0 H)`. It is Valid, not a member and changed, and P = `some false`. The lowered PC makes the registers roots at `L`, and register 0 reaches the H-stamped frame. This is a well-formedness failure, the gap OUTCOME.md predicted. No projection or refinement was used: the base label needs the input's LPC and K, which the buggy output does not keep. |

effort: BS 138 lines (`BS.lean`: `regsDifferExcept_spec`, `regs_set_not_indist`,
`regs_set_not_indist_at`, `atom_not_indist_of_frameMetaDiffers`, `results_indist`,
`bug_soundness`, doc comments included). BS also uses about 65 shared lines of `Step.lean`:
`Sb`/`Sf`, `run_tmr_msize_Sb`/`_Sf`, `fstep_msize`, `registerUpdate_some`, `msizeOperands_some`,
`fstep_msize_of_msizeOperands`. The two BS witnesses take 20 lines in `Claims.lean`. FS (+ quant)
takes 136 lines (`FS.lean`: the witness, footprint, `Sb_eq_Sf_iff`, `member_changed`, factoring,
the collateral and incompleteness witnesses), plus about 52 FS-only lines of `Step.lean`
(`registerUpdate_none`, `fstep_Sb_eq_Sf_of_msizeOperands_none`) and the shared ≈ 65. FC and
`P_of_not_changed` take 20 lines (`Claims.lean`).

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_atom_iff`, `Lib.flows_bot`, `Lib.indist_list_length`,
`Lib.indist_list_getElem?`, `Lib.indist_list_nth_error_Z_some`, `Lib.update_list_Z_some` and
`Lib.nth_error_Z_update`. Through `Step.lean` it also uses `Lib.update_list_Z_eq` and
`Lib.nth_error_Z_some_iff`. FS uses only `Lib.flows_L` (in `member_changed`) and the same list
lemmas through `Step.lean`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`,
`well_formed_iff` or `Refine`. Only FC and `P_of_not_changed` (through `Pf_holds`) use
`IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpMSize_2/Axioms.lean`):
```
'IFC.Claims.OpMSize_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.bs_witness_lowPc' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.bs_witness_highPc' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_2.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little, because the structure matches IFC/OpLoad_4 (also a PC-label mutation of
a one-register-write instruction).
- One lemma, `results_indist`, serves both cases of b. Since the buggy PC label is `L`, both
  results' PCs are observable whatever the input PC was, so `indist` of the results always goes
  through its observable-PC branch. Equal PC indices plus equal imems give the same
  `MSize r1 d`, so the destination is shared without a case split on b.
- `regsDifferExcept` here counts with a `Nat` index cast to `Int` (`(i : Int) != r`). The
  pointwise spec carries `((i + k : Nat) : Int) ≠ d`, and `omega` closes `d.toNat ≠ k`.
- `msize` returns a `Nat` and the result is `Vint ↑n`. `frameMetaDiffers` compares the `Nat`s, so
  the atom lemma needs the cast's injectivity (`simpa` to `↑n1 = ↑n2`, then `omega`).
- All witnesses, including `well_formed` with its fuelled reachability, are checked by kernel
  `decide`.
