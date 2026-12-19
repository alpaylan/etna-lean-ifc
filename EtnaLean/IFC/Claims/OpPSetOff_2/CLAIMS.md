# IFC/OpPSetOff_2 claims

Mutant: the `PSetOff` rule is `≪ TRUE , Lab1 , LabPC ≫` (base: `≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫`).
The new pointer written to r3 is labelled `K1`, the label of the pointer in r1. The label `K2` of
the offset in r2 is dropped. Nothing else changes.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, witnesses),
`Axioms.lean`.

b: both states run the same `PSetOff r1 r2 r3` at a PC the observer can see. In both states, r1
holds a pointer whose label the observer can see, r2 holds an integer, and r3 exists. The two
integers in r2 differ, so on valid inputs r2 is secret.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | `member_spec` unpacks b. `member_step` runs the buggy step in each state: it writes `Vptr (Ptr fp n) @ K1` into r3, where `flows K1 lab`, and keeps the PC label, so the PC stays observable. `regs_not_indist` gives an observable label in st1' and different values (`n1 ≠ n2`; `fp1 = fp2` is not needed), so the result registers are distinguishable at r3. The PC is low, so `indist` compares the registers and `propSSNI_smart` answers `some false`. The proof uses `indist` of the inputs only to pass the precondition `if`, because b states the low PC and the low r1 pointer for both states. No well-formedness reasoning is needed. `bsWitness`: `PSetOff 0 1 0` at PC `0 @ L`, r0 = `Vptr (Ptr (0,L) 0) @ L`, r1 = `Vint n @ H` with n = 0 vs 1, empty memory and stack. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | From `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s`, where `s` is the BS witness state with n = 0. The offsets are equal, so it is not a member. The buggy r0 is `Vptr (Ptr (0,L) 0) @ L`, the base r0 is the same pointer `@ H`. |
| FS quantified | exact footprint (PROVED) | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. Also `member_stepChanged : Valid x → member x = true → stepChanged x = true` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `PSetOff r1 r2 r3` where r1 holds a pointer labelled `K1`, r2 an integer labelled `K2`, r3 exists, and `K1 ≠ join K1 K2` (`pSetOffChanges`). In the lattice that last condition is `¬ flows K2 K1`. `fstep_eq_iff` is the per-state iff. This is a **clean pure input condition**: it reads the instruction at the PC, the atoms of r1 and r2, and whether r3 exists. It replays no recursion. **b ⊆ ¬r** on valid inputs (`member_stepChanged`). The low-PC `indist` makes the r2 labels equal, and `n1 ≠ n2` makes `K2` hidden. If `join K1 K2 = K1`, then `K2 ⊑ K1 ⊑ lab`, a contradiction. ¬r ⊄ b. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`. The outputs differ but P holds. Other inputs of this kind (not proved one by one) have equal offsets, a high PC, an r1 pointer labelled above the observer (e.g. `M1` with an `M2` offset), or a step where the other state is stuck. **Predicate incompleteness**: I found no witness in ¬r ∖ b with ¬P, and the checker reports 0 misses. I do not claim that b is complete. |

effort: BS 131 lines (`BS.lean`: `registerContent_of_lowPointerReg`, `registerContent_of_intReg`,
`registerUpdate_some`, `regs_not_indist`, `member_spec`, `member_step`, `bug_soundness`) plus 99
shared lines in `Step.lean` (`Sb`/`Sf`, `pSetOffRegs`/`pSetOffStep` parametrised by the result
label, `fstep_pSetOff{,_Sb,_Sf}`, `fstep_eq_of_not_pSetOff`). FS + quantification 141 lines
(`FS.lean`: `pSetOffChanges`, `stepChanged`, `registerUpdate_eq_iff`, `fstep_eq_iff`,
`footprint_eq/ne`, `fix_soundness_footprint`, `member_stepChanged`) plus about 25 lines of
witnesses in `Claims.lean`, all checked by `decide`. `member_stepChanged` reuses `member_spec`,
`registerContent_of_lowPointerReg` and `registerContent_of_intReg` from BS. FC is 10 lines.
BS/FS uses Lib correctness? **No.** BS uses only the basic list lemmas `Lib.nth_error_Z_some_iff`,
`Lib.update_list_Z_eq`, `Lib.nth_error_Z_update` and `Lib.indist_list_nth_error_Z_some`. It does
not use `Lib.indist_St_low`. FS uses `Lib.update_list_Z_eq`, `Lib.nth_error_Z_eq`,
`Lib.indist_St_low`, `Lib.indist_list_nth_error_Z_some`, and the lattice lemmas
`Lib.flows_join_right` and `Lib.flows_trans`. Neither uses `ssni_smart_correct`, `Steps/`,
`Step.wf`, `well_formed_iff` or `Refine`. Only FC uses `IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPSetOff_2/Axioms.lean`):
```
'IFC.Claims.OpPSetOff_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_2.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Little was hard. The structure follows `OpPGetOff_1`, which has the same bug shape (a result
  label weakened, side condition `TRUE`, PC label `LabPC`). `PSetOff` reads two registers, so
  `fstep_pSetOff` splits on both atoms down to `Vptr (Ptr fp _)` and `Vint n`. In the non-pointer
  case it also splits on r2, so that the two-scrutinee `match` reduces by `rfl`.
- `member_spec`: b's `match` over both states' instructions and the nested `&&` chain need
  `cases` on both lookups, and then `cases h : intReg …` with the named equations.
- BS is easier than the author expected. b states the low PC and the low r1 pointer for *both*
  states, so BS needs neither `indist_St_low` nor equal frames. The values `Ptr fp1 n1` and
  `Ptr fp2 n2` differ because `n1 ≠ n2`.
- `member_stepChanged` is the one place that needs `Valid`. Without `indist`, `K2` could flow to
  `K1`. With `indist`, the two r2 labels are equal and hidden. The lattice lemmas then rule out
  `join K1 K2 = K1`.
- In the witnesses, the pointer points into a frame `(0, L)` that is not in memory. The state is
  still well formed (stamp `L`), so `decide` closes `Valid`.
