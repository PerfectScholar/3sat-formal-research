# Reproducing archived checks

## Environment

The recorded research started on Lean 4.19.0. The current formal checker is Lean 4.36.0-rc2 (commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a). The root lean-toolchain file pins it. The original ledger's top-level leanVersion field is historical and remains unchanged. The current upstream checkout and every transitive revision are listed in environment/dependencies.json. The original upstream Lake manifest is preserved in environment/lake-manifest.upstream.json.

Requirements for fresh verification are Git, Python 3.9+ and Lean/Elan with Lake. Consult the official [Lean installation instructions](https://lean-lang.org/install/manual/). Upstream packages must be restored at the recorded revisions. The source tree includes no precompiled proof objects, patched Lean executables or private account configuration.

## Quick check

From the repository root:

```sh
python scripts/verify_archive.py
python scripts/replay.py --target BlockRepresentatives --plan
python scripts/replay.py --milestone 593 --plan
```

The second and third commands list the archived import closure. For an initial full-source replay:

```sh
python scripts/replay.py --setup --target BlockRepresentatives
```

The setup command clones Cslib Frontier at its exact recorded revision into .replay/dependency, invokes its standard Lake build (which may restore its available artifact cache), and checks the actual upstream Git revisions and tracked worktree state. If the external build is already available, use --dependency-root PATH instead. On machines with a manually installed Lean binary, specify --lean PATH and, when using --setup, --lake PATH.

To reproduce the registered import closure of one milestone after dependencies are built:

```sh
python scripts/replay.py --milestone 593 --build-dir .replay/m593
```

To request the entire registered closure:

```sh
python scripts/replay.py --all --build-dir .replay/full
```

The full check may be very expensive. The runner is intentionally sequential, stops on an error, and writes one local log per checked module. Each run requires an empty build directory so stale local artifacts cannot count as a successful replay.

The optional --trusted-prerequisites PATH mode checks only selected target files with an existing project artifact directory. This is a quick integration check with a different evidence boundary from a full rebuild. The original verification convention uses Lean with the repository root and a module-named output .olean, so the runner follows that convention.

## Source selection and limits

The manifest lists each registered file's relative path, first registered milestone and SHA-256. It also lists supplemental and coverage files. The main module index derives import edges from the captured source headers and includes supplemental files needed by the registered closure. It selects the newer outputs/BoundaryStates.lean (which contains signedClosureEquivalence) rather than the earlier work/BoundaryStates.lean; both copies are present. The coverage files remain in their original separate source layout and may require additional environment or module resolution to replay. Unregistered working files are preserved for review and may contain experiments or unfinished proofs.

The source snapshots represent versions present during capture, not all intermediate source versions. The new runner's full import plan was checked for closed local references and ordering. Actual local checks are listed in history/replay-sample.json. There has been no independent fresh compilation of all modules; a clean installation with all external dependencies fetched from scratch is also untested. Original per-milestone replay notes are historical evidence. Successful compilation alone does not establish an intended statement or its novelty.

Historical PowerShell scripts and Python experiments are retained for research provenance. Some still reflect assumptions of the original workstation. Use scripts/replay.py for the portable entry point.
