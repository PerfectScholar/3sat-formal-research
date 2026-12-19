# 3-SAT formal research archive

**Research snapshot #2513 • 19 December 2026 • Maintainer: [PerfectScholar](https://github.com/PerfectScholar)**

This archive preserves an extended, human-directed investigation of 3-SAT using Codex and Lean. The original goal was a uniform deterministic decision procedure with a fixed polynomial bound in the encoded input length, and a formal connection to P versus NP. The latest recorded results still leave the general completeness obligation open.

The archive is offered for independent mathematical scrutiny and continuation. Individual results may be useful without resolving the original question. The operator set goals, questioned intermediate claims, directed independent audits, and changed the reporting process. Codex generated and checked much of the recorded mathematical work.

## Start here

- [Research origin and initial question](docs/ORIGIN.md) — the original motivation, research instruction and evolution of the observation process.
- [AI configuration and original Goal](docs/AI-RESEARCH-SETUP.md) — archived objective, model settings and later research rules.
- [Research handoff](docs/HANDOFF.md) — selected historical results, known limitations and current open obligations.
- [Reproduction guide](docs/REPRODUCE.md) — toolchain pins, module manifest, replay command and verification scope.
- [Bilingual milestone index](history/milestones/README.md) — browse all 2,513 milestones in English and Traditional Chinese.
- [Bilingual original-record CSV](history/index-bilingual.csv) — 2,579 records with source titles, title provenance and both languages.
- [Original history index](history/index.csv) — revised milestones and their source files.
- [Recorded mathematical history](history/goal-research-state.json) — the full core ledger at capture, with local paths normalized.
- [Source manifest](history/source-manifest.csv) — SHA-256 hashes, registered status and first recorded milestone.
- [Environment lock](environment/dependencies.json) — upstream revisions.
- [Traditional Chinese overview](README.zh-Hant.md).

## Repository layout

| Directory | Content |
|---|---|
| outputs/ | Core mathematical Lean sources and accompanying experiments |
| work/ | Historical supporting files and registered replay witnesses |
| coverage/ | Separate coverage-line source snapshot and supporting material |
| history/ | Ledger, crosswalk, measurement tables, capture metadata |
| environment/ | Dependency pins and module import index |
| scripts/ | Portable replay and integrity tools |
| docs/ | Handoff, reproduction, contribution and attribution notes |

Registered mathematical sources retain their bytes and original relative paths. Supplemental sources preserve work present at capture, including files that have no registered milestone. The archive contains a frozen copy of the current source state, so an older milestone may refer to a source that was revised afterward. Historical build artifacts and unrelated personal conversation material are outside the repository.

## Status and contributions

This is a public research snapshot at milestone 2513. Original project material is available under the [Apache License 2.0](LICENSE) to the extent the maintainer has rights to license it. Third-party materials retain their own terms and notices. See [contribution guidance](CONTRIBUTING.md), [attribution](docs/ATTRIBUTION.md) and [citation metadata](CITATION.cff). An open question remains open until a precise statement and its evidence are established. Please report any mistaken claim, import collision, missing dependency, proof replay failure or earlier related work with the source and exact theorem.

The snapshot does not claim P=NP or P≠NP, nor does it certify the novelty of every result. Read individual theorem types, applicability hypotheses, axiom reports and cost models.
