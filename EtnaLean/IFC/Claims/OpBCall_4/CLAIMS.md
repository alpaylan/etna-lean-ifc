# IFC/OpBCall_4 claims

The mutation changes only the PC label of `OpBCall`. Base: `≪ TRUE , JOIN Lab2 LabPC , JOIN Lab1 LabPC ≫`,
so the new PC label is `Ll ⊔ LPC`. Buggy: `≪ TRUE , JOIN Lab2 LabPC , BOT ≫`, so the new PC label
is always `L`. The side condition (`TRUE`) and the pushed frame's return label (`K ⊔ LPC`) are
the same in both tables. Both tables step on exactly the same inputs, and the results differ
only in the new PC label.

b: both states are about to run a `BCall` that can go ahead. Each state's next instruction is
`BCall r1 r2 r3`, `r1` holds an integer (the call target) and `r2` holds a label. And the observer
at `lab` can tell the two states apart in at least one of three ways: the two call targets differ,
the register files are not `indist_list indist_atom lab`, or the full stacks are not
`indist_stack lab`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness` (`Claims.lean`) | Valid + member. Under the buggy table both `BCall`s step (`fstep_Sb_BCall`) to PC label `L`, which every observer sees (`flows_L`). So `propSSNI_smart` answers `some (indist lab st1' st2' && …)` in both of its branches: st1 low, or st1 high with st1' and st2' low. There is one `split`, and both arms close the same way. With observable PCs, `indist` needs equal PCs (the targets), related registers (the call leaves them unchanged) and related stacks. The stacks are the input stacks with one frame pushed on each, and `indist_list_cons` reduces them to the input stacks. Any of b's three differences makes `indist` false (`indist_bcallState_false`). Neither the pushed frames nor `indist lab st1 st2` is used, nor the fact that st2 is high when st1 is. Valid is used only for the precondition `if`. `bs_witness`: targets `0` vs `1`, PC `H`, observer `L`, answer `some false`, by `decide`. |
| FC | PROVED | `fix_correctness` (via `pf_holds : ∀ x, Pf x`, `FC.lean`) | From `IFC.Lib.ssni_smart_correct`, unconditional (`IFC.Sf.rules = default_table` by `rfl`). |
| FS | REFUTED | `fs_refuted` | Witness `wCollateral`: observer `L`, st1 = st2 = `St [BCall 0 1 0] ∅ (ST []) [Vint 0 @ L, Vlab L @ L] (PAtm 0 H)`. It is Valid, and outside b because nothing differs. The buggy PC becomes `PAtm 0 L`, the base PC `PAtm 0 H`. Checked by `decide`. |
| FS quantified | exact footprint, PROVED; a pure input condition, **not** a control-flow footprint; plus factoring lemma | `step_eq_iff_unchanged` (`Sb x = Sf x ↔ unchanged x` for every x, no Valid needed); template forms `fs_footprint_eq` / `fs_footprint_ne`; factoring `propSSNI_smart_eq_ssniOf`, `P_iff_Pf_of_step_eq`; `member_changed`, `invalidMember_unchanged`; witnesses `wCollateral_collateral`, `wLowPC_collateral`, `wIncomplete_incomplete`, `wIncompleteRet_incomplete` | `unchanged x = !bcallChanged st1 && !bcallChanged st2`. `bcallChanged st` holds when: st is at a `BCall r1 r2 _`; `registerContent regs r1 = some (Atm (Vint _) Ll)`; `registerContent regs r2 = some (Atm (Vlab _) _)`; and not (`Ll = L` and `LPC = L`). That is `Ll ⊔ LPC ≠ L` (`join_eq_L_iff`). The condition reads the instruction at the PC, the operand shapes and labels, and the PC label. It does not replay the machine. Per state: `fstep_eq_iff_not_bcallChanged`. **Factoring:** `propSSNI_smart t x = ssniOf x (fstep t st1, fstep t st2)` for both tables, by `rfl`. So `Sb x = Sf x → (P x ↔ Pf x)`. **Footprint vs b:** **b ⊆ ¬r on Valid inputs** (`member_changed`). A valid member fails P (BS), while on an unchanged input P ↔ Pf, which always holds (FC). The inclusion needs Valid: `invalidMember_unchanged` is a member (PC `L`, targets `0 @ L` vs `1 @ L`) that is not Valid and not changed. **¬r ∖ b ≠ ∅**, and it splits into two parts. (i) **Collateral change**: `wCollateral_collateral` (high PC `H` lowered to `L`, identical states, P holds) and `wLowPC_collateral` (observer `M1`, observable PC `M1` lowered to `L`, P holds). (ii) **Predicate incompleteness**, of two kinds. The first is `wIncomplete_incomplete`, through `well_formed`, as OUTCOME.md's "gap" predicted. It is `wCollateral` plus a register holding a pointer `@ L` to block `(0, H)`. At PC `H` the registers are not `L`-roots. After the buggy call the PC is `L`, the pointer reaches a frame stamped `H`, and st1' is not `well_formed`. The second, **not predicted by OUTCOME.md**, is `wIncompleteRet_incomplete`, through `indist`. The code is `[BCall 0 1 0, BRet]`. st1 is at the `BCall` (PC `0 @ H`), st2 at the `BRet` (PC `1 @ H`), and they share the stack `[SF (0 @ L) [0 @ L] 0 H]`. b's guard `bcallTarget st2 = some _` fails. The buggy call makes st1' observable, the return makes st2' observable, and `indist` sees stacks of lengths 2 and 0. The checker population (one instruction copied across the imem) cannot produce a st2 at a different instruction. All witnesses are Valid, outside b, and changed, checked by `decide`. There is no base-only direction: both tables step on the same inputs. |

effort: shared step lemmas `Step.lean`, 68 non-blank lines (`Sb`/`Sf`, the two `run_tmr` BCall
facts by `rfl`, `bcallState`, `fstep_Sb_BCall`, `fstep_Sf_BCall`, `fstep_eq_of_not_BCall`,
`join_eq_L_iff`). BS: 74 non-blank lines in `BS.lean` (`bcallTarget_some` 15,
`indist_bcallState_false` 17, `bug_soundness` 27, docs included), plus about 10 lines for
`bs_witness` in `Claims.lean`. FS + quantification: 166 non-blank lines in `FS.lean`, docs
included. Of these, header and footprint with its exactness take about 67, the factoring lemma
32, `member_changed` 9, and the witnesses about 58. FC: 17 lines in `FC.lean`. BS/FS use Lib
correctness? **BS: no.** It uses only `Lib/Lists.lean`'s `indist_list_cons`, `Lib/Lattice.lean`'s
`flows_L` and the shared `Step.lean`. **FS (`fs_refuted`, the footprint, the factoring): no.** They
use only `Step.lean` and `decide`. **`member_changed` (b ⊆ ¬r): yes, indirectly.** It goes through
`pf_holds`, i.e. `IFC.Lib.ssni_smart_correct`, combined with BS and the factoring lemma. No proof
uses `Steps/`, `Step.wf`, `well_formed_iff` or the `Lib/Indist.lean` eliminators.

axioms:
```
'IFC.Claims.OpBCall_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.fs_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.step_eq_iff_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.propSSNI_smart_eq_ssniOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.invalidMember_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.wCollateral_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.wLowPC_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.wIncomplete_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBCall_4.wIncompleteRet_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. OUTCOME.md expected three things to be hard. They were simpler, or not
needed:
- (1) "st1 high forces st2 high" (from Valid) is not needed. Both buggy results have PC label
  `L`, which is observable at every `lab`. So both branches of `propSSNI_smart` reached here
  return the same `indist lab st1' st2' && …`, and a single `split` closes both.
- (2) The case "st1 low: Valid forces equal registers and stacks" is not needed either. b's three
  differences each break `indist` of the results directly, whatever st1's PC.
- (3) Unfolding `fstep` on `BCall` is one `simp only`, once the two `run_tmr` facts are stated by
  `rfl`. The pushed frames need not be shown high: `indist_list_cons` splits off the heads.

The only non-routine part was finding a second kind of incompleteness, the st2-at-`BRet` witness.
OUTCOME.md's prediction that b would stay exact while all stamps are `L` assumed both states run
the same instruction. That holds in the checker population, not in general.
