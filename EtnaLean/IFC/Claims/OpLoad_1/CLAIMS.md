# IFC/OpLoad_1 claims

Mutation: the `Load` rule is `≪ TRUE , BOT , JOIN LabPC (JOIN Lab1 Lab2) ≫` (buggy) instead of
`≪ TRUE , Lab3 , JOIN LabPC (JOIN Lab1 Lab2) ≫` (base). A `Load` writes the loaded value into the
destination with label `bot` (= `L`) instead of the cell's label `Ll`. The new PC label
`LPC ⊔ K ⊔ C` is the same in both tables. Files: `Step.lean` (S under both tables), `BS.lean`,
`FS.lean`, `Claims.lean` (FC, `P_of_not_changed`, `member_changed`), `Axioms.lean`.

b: st1's PC is observable at the observer label, and the instruction at the PC is `Load r1 r2`
with an existing target register r2. In both states r1 holds a pointer whose label is observable
and that points into a frame whose label is observable, the pointed-to cell exists, and the two
states store different values in that cell.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x` | st1's PC is observable, so `Lib.indist_St_low` gives equal imem and equal PCs (st2 runs the same `Load r1 r2`) and indist register lists, which have equal lengths. So `registerUpdate` at r2 succeeds in st2 too. Both buggy steps run (`fstep_load`) and write `Atm v1 bot` and `Atm v2 bot` into r2. `propSSNI_smart` takes the "st1 low" branch, which answers `indist st1' st2' && …`. The new PC label `LPC1 ⊔ K1 ⊔ C1` is observable. If `indist st1' st2'` held, `indist_St_low` would relate the registers. Index r2 would then force `v1 = v2` (`indist_atom_iff`, `flows_bot`), contradicting `v1 != v2` (`regs_update_not_indist`). No case split on the PC is needed, and neither is `p1 = p2`. `Valid` is used only for the precondition `if` and for indist of the inputs. Well-formedness is never used. |
| FC | PROVED | `fix_correctness` (via `Pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl` (`Sf_rules_eq_default_table`). |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s` with `s = St [Load 0 0] ⟨[(L, [Fr L [0@H]])]⟩ (ST []) [ptr((0,L),0)@L] (PAtm 0 L)`. It is not a member because the two cell values are equal. Sb writes `0@L` into register 0; Sf writes `0@H`. |
| FS quantified | exact footprint, **clean pure input condition** (PROVED) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ changed x = false` (no `Valid` needed); `fs_footprint_same`, `fs_footprint_changed`, `fix_soundness_footprint`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `member_changed`; `collateral_witness`, `incompleteness_witness`, `incompleteness_not_P` | ¬r = `changed x`: in some state, `loadedAtom st = some (Atm _ Ll)` with `Ll ≠ bot` (`loadChanges`). `loadedAtom` means: the instruction at the PC is `Load r1 r2`, r1 holds `Vptr p @ _`, `load`/`mlab` at p succeed, and r2 exists. The condition reads only the instruction at the PC, the two operand registers and the pointed-to cell and frame. It replays no recursion of S. Off an enabled Load both tables step the same (`fstep_Sb_eq_Sf_of_loadedAtom_none`). On one, the results differ only in the label written at r2 (`fstep_load_of_loadedAtom`, `registerContent_update`). **b ⊆ ¬r on valid inputs** (`member_changed`): a valid member fails P (BS), and P holds outside the footprint (`P_of_not_changed`). Informally (not separately proved): WF plus indist make the two cells indistinguishable atoms with the same label, so different values force a non-observable label `≠ bot`. Factoring: P reads the table only through S, so every failure of P lies in ¬r. ¬r ∖ b contains both kinds. **Collateral change** (`collateral_witness`): `fsWitness` is Valid, not a member and changed, and P = `some true`. **Predicate incompleteness** (`incompleteness_witness`): OUTCOME.md's hand-built miss, reduced to one instruction, `Var L s' s'` with `s' = St [Load 0 1] ⟨[(L, [Fr L [ptr((0,H),0)@H]]), (H, [Fr H [0@L]])]⟩ (ST []) [ptr((0,L),0)@L, 0@L] (PAtm 0 L)`. It is Valid, not a member and changed, and P = `some false`. The loaded pointer `ptr((0,H),0)` becomes an L-labelled root that reaches an H-stamped frame, a well-formedness failure. No projection or refinement was used: the base label `Ll` is not kept in the buggy output. |

effort: BS 111 lines (`BS.lean`: `loadOperands_some`, `observableCellValue_some`,
`regs_update_not_indist`, `bug_soundness`, with doc comments). It also uses ≈ 36 lines of
`Step.lean`: `Sb`/`Sf`, `run_tmr_load_Sb`/`_Sf`, `fstep_load`, `registerUpdate_some`,
`registerContent_update`. FS (+ quant) 126 lines (`FS.lean`: witness, footprint, `Sb_eq_Sf_iff`,
factoring, collateral and incompleteness witnesses). It also uses ≈ 94 FS-only lines of `Step.lean`
(`registerUpdate_none`, `loadedAtom`, `fstep_load_of_loadedAtom`,
`fstep_Sb_eq_Sf_of_loadedAtom_none`) plus the shared ≈ 36. `Claims.lean` (FC, `P_of_not_changed`,
`member_changed`) is 50 lines.

BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`, `Lib.nth_error_Z_some_iff`,
`Lib.indist_atom_iff`, `Lib.flows_join_of`, `Lib.flows_bot`, and (through `Step.lean`)
`Lib.update_list_Z_eq` and `Lib.nth_error_Z_update`. FS and its footprint use only the list lemmas
through `Step.lean`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or
`Refine`. Only FC and the extras `P_of_not_changed` and `member_changed` (through `Pf_holds`) use
`IFC.Lib.ssni_smart_correct`. `member_changed` also uses `bug_soundness`.

axioms (`lake lean EtnaLean/IFC/Claims/OpLoad_1/Axioms.lean`):
```
'IFC.Claims.OpLoad_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.incompleteness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpLoad_1.incompleteness_not_P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little; the proof follows the blind author's sketch, with two simplifications.
- BS does not need the frame-label case split OUTCOME.md describes (C1 ≠ C2 versus C1 = C2), and it
  does not need p1 = p2. The new PC label of st1' is observable, so `indist_St_low` on st1' alone
  already gives the register relation, whatever st2's PC is. Index r2 then fails.
- `unfold member` kept the outer `match x`, so `split` split on the variation. `simp only [member]`
  reduced it.
- `observableCellValue_some` returns `st_regs`/`st_mem` projections, which had to be simplified
  before `fstep_load` matched.
- `Pred.lean`'s `loadOperands` reads only the opcode's operands. The footprint therefore needs its
  own `loadedAtom` (an enabled Load with its loaded atom), defined in `Step.lean`.
- All witnesses, including `well_formed` with its fuelled reachability, are checked by kernel
  `decide`.
