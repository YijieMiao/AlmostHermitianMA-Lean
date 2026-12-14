# Verification records

The [reproduction instructions](../VERIFICATION.md#reproduction) cover the main project and the four supplementary files.

## Main project

* [Dependency paths](paths.json) records 39 required paths from 11 entry points. Run `python3 scripts/check_axioms.py` followed by `python3 scripts/check_manuscript.py` after building the project. Compare `audit/manuscript.json` with `Checks/paths.json`.
* [Selected axiom reports](entries.txt) cover these 11 declarations and three radius lemmas. Each declaration also occurs in [Tests/Axioms.lean](../Tests/Axioms.lean) with `assert_no_sorry` and `#print axioms`.

The following records give the exit status followed by any output from the corresponding Lean file.

| Check | Source | Record |
|---|---|---|
| Auxiliary estimates | [ManuscriptEstimates](../Tests/ManuscriptEstimates.lean) | [Result](ManuscriptEstimates.txt) |
| Peak radius | [PeakRadius](../Tests/PeakRadius.lean) | [Result](PeakRadius.txt) |
| Trace and mixed power | [PaperTrace](../Tests/PaperTrace.lean) | [Result](PaperTrace.txt) |
| Flat torus | [TorusOperator](../Tests/TorusOperator.lean) | [Result](TorusOperator.txt) |
| Mean normalization | [CoverMean](../Tests/CoverMean.lean) | [Result](CoverMean.txt) |
| Expanded Dini statement | [OriginalDini](../scripts/OriginalDini.lean) | [Result](OriginalDini.txt) |
| Expanded Hölder statement | [OriginalHolder](../scripts/OriginalHolder.lean) | [Result](OriginalHolder.txt) |

## Supplementary calculations

The [standalone files](../SectionChecks/README.md) produce the axiom reports for [Section 3](section3.txt), [Section 4](section4.txt), [Section 5](section5.txt) and [Section 6](section6.txt). Run `python3 scripts/check_sections.py` from the repository root to check all 64 theorems.
