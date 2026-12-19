# IFC/OpPSetOff_4 claims

Mutant: the `PSetOff` rule is `≪ TRUE , JOIN Lab1 Lab2 , BOT ≫` (base:
`≪ TRUE , JOIN Lab1 Lab2 , LabPC ≫`). After `PSetOff r1 r2 r3`, the new PC is labelled `L`
instead of keeping the PC label. The write `Vptr (Ptr fp n) @ K1 ⊔ K2` to r3 and everything else
are unchanged.
Files: `Step.lean` (S under both tables), `BS.lean`, `FS.lean`, `Claims.lean` (FC, factoring,
witnesses), `Axioms.lean`.

b: both states are about to run the same `PSetOff r1 r2 r3`, with well-shaped operands in both
(r1 holds a pointer, r2 an integer, r3 exists). The first state's PC label is not observable at
`lab`. The two states also differ at `lab` somewhere PSetOff does not write: their PC addresses
differ, their full stacks are not `indist_stack`, or some register other than r3 holds atoms that
are not `indist_atom` (or the register lists have different lengths).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness : ∀ x, Valid x → member x = true → ¬ P x`; not vacuous: `bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness` (`decide`) | `member_spec` unpacks b. `fstep_Sb_of_ok` turns `psetoffOperandsOk` into a successful buggy step `St im μ σ rs' (PAtm (j+1) L)`, where `rs'` is `rs` with r3 overwritten (`psetoffOperandsOk_iff`, `registerUpdate_some`, `fstep_pSetOff_Sb`). L flows everywhere, so both results are low, and `propSSNI_smart` answers `some (indist lab st1' st2' && …)`. `Lib.indist_St_low` on `indist lab st1' st2'` gives equal PCs, related stacks and related registers. Each disjunct of `distinguishableOnceLow` contradicts one of these. PC index: `j1+1 = j2+1`. Stack: unchanged. Register away from r3: `regsDifferAwayFrom_spec` (induction: the lengths differ, or entries at some n ≠ r3 are distinguishable) with `regs_not_indist_awayFrom` (an update at r3 keeps both). Valid is used only for the precondition. No well-formedness reasoning: `indist` is the first conjunct. `bsWitness`: observer `L`, `PSetOff 0 1 0` at PC `0 @ H`, r0 = `Vptr (Ptr (0,L) 0) @ L`, r1 = `Vint 0 @ L` vs `Vint 1 @ L`, empty memory and stack. |
| FC | PROVED | `fix_correctness : ∀ x, Valid x → member x = true → Pf x` (via `pf_holds : ∀ x, Pf x`) | from `IFC.Lib.ssni_smart_correct`, unconditional. `IFC.Sf.rules = default_table` by `rfl`. |
| FS | REFUTED | `fix_soundness_refuted : Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness` (`decide`); `fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x` | `fsWitness = Var L s s`, `s = St [PSetOff 0 1 0] ∅ (ST []) [Vptr (Ptr (0,L) 0) @ L, Vint 0 @ L] (PAtm 0 H)`. Nothing differs, so it is not a member. The buggy new PC is `(1, L)`, the base one `(1, H)`. |
| FS quantified | exact footprint (PROVED); **clean pure input condition**, not a control-flow footprint | `footprint_eq : stepChanged x = false → Sb x = Sf x`, `footprint_ne : stepChanged x = true → Sb x ≠ Sf x` (neither needs `Valid`). Restricted FS: `fix_soundness_footprint : Valid x → member x = false → stepChanged x = false → Sb x = Sf x`. `member_stepChanged : member x = true → stepChanged x = true`. Factoring: `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_stepChanged`. Witnesses `collateral_witness`, `miss_witness_alias`, `miss_witness_wf` | r = `¬ stepChanged`. `stepChanged x` holds when some state of x is at a `PSetOff r1 r2 r3` with `psetoffOperandsOk` (b's own operand-shape helper) and a PC label other than `L` (`pSetOffChanges`; `fstep_eq_iff` is the per-state iff). It reads only the instruction at the PC, the shapes of its operand registers and the PC label, and replays no recursion. **b ⊆ ¬r** (`member_stepChanged`, no Valid needed: a PC label that does not flow to `lab` is not `L`). Factoring: P reads the table only through S, so P holds outside the footprint (`P_of_not_stepChanged`, via `pf_holds`), and every failure of P lies in ¬r. ¬r ⊄ b, and ¬r ∖ b has both kinds. **Collateral change**: `collateral_witness : stepChanged fsWitness = true ∧ P fsWitness`. **Predicate incompleteness**, both of OUTCOME.md's gaps (1) and (2), each `Valid w ∧ member w = false ∧ stepChanged w = true ∧ ¬ P w` by `decide`: `miss_witness_alias` (gap 1: `PSetOff 0 1 0`, so r3 = r1; PC `0 @ H`, observer `L`; r0 = pointer `@ L` to frame `(0,L)` vs `(1,L)`; the only difference is at r3, which b skips, but the step writes pointers into the two different frames, labelled `L ⊔ L = L`, and the lowered PC exposes them) and `miss_witness_wf` (gap 2: observer `L`, PC `0 @ M1`, two equal states with memory `[(M1, [Fr M1 []])]` and r0 = `Vptr (Ptr (0,M1) 0) @ L`; the lowered PC makes the registers roots at a label the stamp `M1` does not flow to, so `well_formed st1'` fails). b is not complete. |

effort: BS 128 lines (`BS.lean`: `member_spec`, `regsDifferAwayFrom_spec`,
`regs_not_indist_awayFrom`, `fstep_Sb_of_ok`, `bug_soundness`, with header and doc comments),
plus about 80 lines of `Step.lean` that BS uses (`Sb`, `registerUpdate_isSome`/`_some`,
`pSetOffStep`, `fstep_pSetOff`, `fstep_pSetOff_Sb`, `psetoffOperandsOk_iff`).
FS + quantification 80 lines (`FS.lean`: `pSetOffChanges`, `stepChanged`, `fstep_eq_iff`,
`footprint_eq/ne`, `fix_soundness_footprint`, `member_stepChanged`), plus about 40 FS-only lines
of `Step.lean` (`Sf`, `fstep_pSetOff_Sf`, `fstep_eq_of_not_pSetOff`) and the shared ones, plus
about 55 lines in `Claims.lean` (factoring 9, witnesses ≈ 45, all `decide`). `member_stepChanged`
reuses `member_spec` from BS. FC is 10 lines.
BS/FS uses Lib correctness? **No.** BS uses only basic Lib lemmas: `Lib.indist_St_low`,
`Lib.indist_stack_iff`, `Lib.indist_list_length`, `Lib.indist_list_nth_error_Z_some`,
`Lib.nth_error_Z_update`, `Lib.nth_error_Z_eq`, `Lib.update_list_Z_length`, `Lib.flows_bot`, and
(through `Step.lean`) `Lib.update_list_Z_eq`. FS uses `Lib.flows_bot` and the same list lemmas
through `Step.lean`. Neither uses `ssni_smart_correct`, `Steps/`, `Step.wf`, `well_formed_iff` or
`Refine`. Only FC and the extra factoring lemma `P_of_not_stepChanged` (through `pf_holds`) use
`IFC.Lib.ssni_smart_correct`.

axioms (`lake lean EtnaLean/IFC/Claims/OpPSetOff_4/Axioms.lean`):
```
'IFC.Claims.OpPSetOff_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.fix_soundness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.fix_soundness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.member_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.P_of_not_stepChanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.miss_witness_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpPSetOff_4.miss_witness_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The proofs follow the OpPcLab_1 template, which has the same bug shape
(new PC label replaced by `BOT`).
- `fstep` on `PSetOff` unfolds with one `simp only` once the instruction and the two operand
  registers are given as equations. The rule's value
  (`run_tmr t .OpPSetOff #v[K1, K2] LPC = some (some (K1 ⊔ K2), newPcLab)`) is `rfl` for
  variable labels under both tables.
- `psetoffOperandsOk_iff` turns b's Boolean shape check into equations. The pointer is left as a
  `Pointer` there and destructured to `Ptr fp o` at the use sites. Asking for `Ptr fp o` directly
  left a goal `∃ a b o, p = Ptr (a, b) o` after `simp_all`.
- `member_spec`: the nested `match` on the two instruction lookups needs `cases h : …`, then a
  rewrite and a case split on the first instruction.
- The tables agree on a badly shaped `PSetOff` (both stuck), including when r3 does not exist,
  where `registerUpdate` is `none` (`registerUpdate_isSome`).
- The gap (1) witness needs no memory at all: under a hidden PC the registers are not compared, so
  two `L`-labelled pointers into different unallocated `L`-stamped frames are Valid. The lowered
  PC then compares them.
