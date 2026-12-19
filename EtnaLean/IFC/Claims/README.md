# IFC claims, one directory per mutant

`Claims/<m>/` (for each of the 66 active mutants, as they are done):

- `Pred.lean`: the claim's `Input`, `Valid`, `P` (SSNI_smart under `IFC.Sb_<m>.rules`), `Pf`
  (under `IFC.Sf.rules`) and the blind predicate b (`member`), imported verbatim from the blind
  packet `experiments/semantic-diff/blind-lean/IFC/<m>/` (ephyra-mono) by
  `etna-lean/tools/import_pred_ifc.py`.
- `Claims.lean` (and helpers): bug soundness, fix correctness, fix soundness.
- `Axioms.lean`: `#print axioms` of every main theorem (not built; `lake lean` on it).
- `CLAIMS.md`: the report.

The lean_lib `IFCBugQuantification` (lakefile) globs every module under `Variants/` and `Claims/`.
