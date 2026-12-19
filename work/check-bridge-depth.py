"""Measure a bridge's direct Lean declaration dependencies in the project."""

import argparse
import csv
import hashlib
import json
import subprocess
from collections import defaultdict
from dataclasses import dataclass, field
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory


WORK = Path(__file__).resolve().parent
AUDIT = WORK / "dependency-audit-206"
ARTIFACTS = WORK / "lean436-artifacts"
LEAN = WORK / "lean-4.36.0-rc2-windows/bin/lean.exe"
BRIDGE_MODULE = "ResidualGuardedParityDelayedSyndromeCNFBlockNative"
BRIDGE_NAME = "P_eq_NP_of_native_block_checker"


@dataclass
class Module:
    imports: list
    declarations: dict = field(default_factory=dict)


def read_exports(path):
    modules = {}
    with path.open(encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            if "error" in row:
                raise ValueError(row)
            name = row["module"]
            if "name" in row:
                modules[name].declarations[row["name"]] = row
            else:
                modules[name] = Module(row["imports"])
    return modules


def extract_changed(paths):
    with TemporaryDirectory() as tmp:
        requests = Path(tmp) / "objects.txt"
        results = Path(tmp) / "exports.jsonl"
        requests.write_text("\n".join(map(str, paths)), encoding="utf-8")
        subprocess.run(
            [str(LEAN), "--run", str(AUDIT / "extract.lean"), str(requests), str(results)],
            check=True,
            cwd=WORK,
        )
        return read_exports(results)


def current_closure(root, baseline, old_modules):
    if baseline:
        project = old_modules.keys()
        old_hashes = {}
    else:
        project = {path.stem for path in (WORK.parent / "outputs").rglob("*.lean")}
        with (AUDIT / "snapshot-sha256.tsv").open(encoding="utf-8-sig") as source:
            old_hashes = {
                row["module"]: row["object_sha256"]
                for row in csv.DictReader(source, delimiter="\t")
                if row["version"] == "4.36.0-rc2" and row["object_sha256"]
            }
    if root not in project:
        raise ValueError(f"Bridge module is outside the project: {root}")

    included = {}
    pending = {root}
    while pending:
        changed = []
        for name in sorted(pending):
            if baseline:
                included[name] = old_modules[name]
                continue
            obj = ARTIFACTS / f"{name}.olean"
            with obj.open("rb") as artifact:
                digest = hashlib.file_digest(artifact, "sha256").hexdigest()
            if digest == old_hashes.get(name):
                included[name] = old_modules[name]
            else:
                changed.append(obj)
        if changed:
            exports = extract_changed(changed)
            if exports.keys() != {path.stem for path in changed}:
                raise ValueError("Extracted modules do not match the requested objects")
            included.update(exports)
        pending = {
            imported
            for name in pending
            for imported in included[name].imports
            if imported in project and imported not in included
        }
    return included


def longest_chain(modules, root, theorem):
    providers = defaultdict(set)
    for module, data in modules.items():
        for name in data.declarations:
            providers[name].add(module)

    @cache
    def import_scope(module):
        visible = {module}
        for imported in modules[module].imports:
            if imported in modules:
                visible.update(import_scope(imported))
        return visible

    bridge, = [
        name
        for name, declaration in modules[root].declarations.items()
        if declaration["kind"] == "theorem" and (name == theorem or name.endswith("." + theorem))
    ]
    pending = set()

    @cache
    def visit(module, name):
        node = (module, name)
        if node in pending:
            raise ValueError(f"Cyclic declaration dependency at {name}")
        pending.add(node)
        declaration = modules[module].declarations[name]
        refs = set(declaration["value"])
        if declaration["kind"] == "theorem":
            refs.update(declaration["type"])
        best = ()
        for ref in sorted(refs):
            choices = providers.get(ref, set()) & import_scope(module)
            if not choices:
                continue
            if module in choices:
                provider = module
            elif len(choices) == 1:
                provider, = choices
            else:
                raise ValueError(f"Ambiguous dependency {ref} from {module}: {sorted(choices)}")
            if (provider, ref) == node:
                continue
            tail = visit(provider, ref)
            if len(tail) > len(best):
                best = tail
        pending.remove(node)
        return (node,) + best

    return visit(root, bridge)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", default=BRIDGE_MODULE)
    parser.add_argument("--theorem", default=BRIDGE_NAME)
    parser.add_argument("--baseline", action="store_true", help="Use only the milestone 206 snapshot")
    parser.add_argument("--output", type=Path, help="Write the declaration chain as TSV")
    args = parser.parse_args()
    old_modules = read_exports(AUDIT / "lean436.jsonl")
    modules = current_closure(args.module, args.baseline, old_modules)
    chain = longest_chain(modules, args.module, args.theorem)
    if args.output:
        with args.output.open("w", encoding="utf-8", newline="") as handle:
            writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
            writer.writerow(("edges_from_bridge", "declaration", "kind", "module"))
            for distance, (module, name) in enumerate(chain):
                writer.writerow((distance, name, modules[module].declarations[name]["kind"], module))
    print(f"D={len(chain) - 1}")


if __name__ == "__main__":
    main()
