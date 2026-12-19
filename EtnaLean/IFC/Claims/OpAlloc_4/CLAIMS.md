# IFC/OpAlloc_4 claims

b: both states are at the same `Alloc r1 r2 r3`, and its operands fit in both (r1 holds a
non-negative integer with label K, r2 a label value with label K', r3 is an existing register).
In addition, one of these holds: (1) in one of the states, the PC label does not flow to that
state's K ⊔ K'; or (2) st1's PC is not observable at the observer label, and the two states differ
in the PC index, in the whole stack (`indist_stack`), or in a register other than r3 (or the
register files have different lengths).

Mutation: `Alloc`'s rule `≪ TRUE , JOIN Lab1 Lab2 , LabPC ≫` becomes `≪ TRUE , JOIN Lab1 Lab2 , BOT ≫`.
The new PC label is `bot` instead of the old PC label LPC. The new pointer's label (K ⊔ K') and the
frame's stamp (K ⊔ K' ⊔ LPC) do not change.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (= `bug_soundness`, `BS.lean`) | Both states step at their `Alloc` to a PC `(j+1, bot)` (`fstep_alloc`, `Common.lean`). Both results then have an observable PC, so in either branch `propSSNI_smart` answers `some (indist st1' st2' && wf st1' && wf st2')` (`propSSNI_smart_of_bot_steps`). Disjunct (1) for state i: at observer K ⊔ K' the registers of st_i' are roots (PC `bot`), and the new pointer `@K⊔K'` reaches a frame stamped K ⊔ K' ⊔ LPC ⋢ K ⊔ K', so `well_formed st_i' = false` (`not_well_formed_of_alloc`, by `Reach.root` + `well_formed_iff`). Disjunct (2): both results have low PCs, so `indist` asks for equal PCs, `indist_stack` on the unchanged stacks, and `indist_list` on the registers after r3 is set. A difference outside r3 survives the update (`not_indist_set_of_differ`, from `regsDifferOutside_false`), so `indist st1' st2' = false` (`not_indist_of_differ`). Disjunct (2)'s "st1 is high" conjunct is not needed for BS. Not vacuous: `bs_witness` (valid, in b, `propSSNI_smart = some false`, by `decide`). |
| FC | PROVED | `claim_FC` (from `Pf_all`) | From `IFC.Lib.ssni_smart_correct`, unconditional: `Pf x` holds for every x (`IFC.Sf.rules` is `default_table` by `rfl`). |
| FS | REFUTED | `claim_FS_refuted`, witness `fs_witness` | `fsWitness`: observer `L`, both states `St [Alloc 0 1 0] ∅ (ST []) [Vint 0 @H, Vlab L @L] (PAtm 0 H)`. It is valid and `member = false` (H ⊑ H ⊔ L, and the two states are equal). `Sb ≠ Sf`: the new PC is `(1, L)` under the buggy table and `(1, H)` under the base table. `P` and `Pf` both hold on it (all by `decide`), so this change is collateral. |
| FS quantified | exact footprint (clean, pure input condition) | `Sb_eq_Sf_iff`, `claim_FS_footprint_eq`, `claim_FS_footprint_ne`, `claim_member_in_changed`, `miss_witness` | r = `allocPcUnchanged x`: neither state satisfies `allocPcChanges`. `allocPcChanges st` means st is at an `Alloc r1 r2 r3` whose operands fit (b's own `allocOperandLabels st r1 r2 r3` is `some`) and `pc_lab ≠ bot`. `Sb x = Sf x ↔ r x` holds for every x, with no validity needed (per state: `fstep_Sb_eq_Sf_iff`, using `fstep_alloc` and `fstep_alloc_stuck`). It is a condition on the instruction at the PC, the registers it reads, and the PC label, so it is not a control-flow footprint. b ⊆ ¬r (`claim_member_in_changed`): in each disjunct some state's PC label fails to flow to a label, so it is not `bot`. ¬r ∖ b is non-empty and splits into two parts. **Collateral change**: `fs_witness`, a high PC with operands above it and equal states, where P and Pf hold. Another collateral case, by inspection only (no theorem): st2's operands do not fit, so st2 is stuck under both tables and SSNI_smart discards. **Predicate incompleteness**: `miss_witness`, the blind author's `xr3`, checked by `decide`. Observer L. Both states run `[Alloc 0 1 0]` with regs `[Vint 1 @K, Vlab L @L]`, where st1 has K = H and PC (0,H) and st2 has K = M1 and PC (0,M1). It is valid, `member = false`, in ¬r, and `¬ P`. Completeness of b is not claimed. |

effort: BS 134 lines (`BS.lean`, 102 non-blank non-comment). FS + quantification + both witnesses
164 lines (`FS.lean`, 111 non-blank non-comment). There are also 97 shared lines (`Common.lean`, 67
non-blank non-comment: Sb/Sf, the two `run_tmr` facts, `alloc` / register-update lemmas, the
inversion of b's `allocOperandLabels`, and `fstep_alloc`, which gives both tables' `Alloc` step),
plus a 52-line `Claims.lean` that collects the statements and the BS witness.
Lib correctness: BS no, FS no. BS uses only basic Lib lemmas: lattice (`flows_bot`, `flows_refl`,
`flows_join`, `join_assoc`), `well_formed_iff` + `Reach.root` (`Lib/Reach.lean`), `indist_St_low`
and `indist_stack_iff` (`Lib/Indist.lean`), `indist_list_length` and `indist_list_getElem?`
(`Lib/Lists.lean`), and `alloc_some` (`Lib/Mem.lean`, through `Common.lean`). FS uses only
`Lib/Lists` and `Lib/Mem` (through `Common.lean`) and `flows_bot`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpAlloc_4.claim_BS' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_4.claim_FC' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_4.claim_FS_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_4.fs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_4.claim_FS_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_4.claim_FS_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_4.claim_member_in_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_4.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_4.miss_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The blind author warned about the fuelled reachability (`get_root_set`,
`nub_by`, fuel). That goes away with `IFC.Lib.well_formed_iff`: the new pointer is a `Reach.root`
at observer K ⊔ K' because the PC is `bot`. The case split on `propSSNI_smart` also goes away.
Both results have PC `bot`, so both branches give the same comparison, and one `simp` closes it.
The only real bookkeeping was disjunct (2)'s registers: an `Int`-indexed `regsDifferOutside`
against a `Nat`-indexed `List.set`. The fix was to characterize `regsDifferOutside … = false`
pointwise (`regsDifferOutside_false`, by induction) and then use `List.getElem?_set_ne` and
`indist_list_getElem?`. For FS, the other 19 instructions step the same under both tables by
`rfl` after unfolding `fstep`. In the `Alloc` case, the two steps differ only in the PC label.
