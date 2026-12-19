"""Verify the frozen research archive's source inventory and ledger mapping."""
import csv
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read_csv(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def main():
    capture = json.loads((ROOT / "history/capture.json").read_bytes())
    ledger = json.loads((ROOT / "history/goal-research-state.json").read_bytes())
    assert ledger["renumberedMilestones"][-1]["number"] == capture["cutoff"]
    records = read_csv("history/index.csv")
    assert len(records) == capture["raw_records"]
    assert {int(row["milestone"]) for row in records} == set(range(1, capture["cutoff"] + 1))
    listed = {p for row in records for p in row["files"].split("; ")}
    manifest = read_csv("history/source-manifest.csv")
    assert len(manifest) == capture["total_lean_files"]
    paths = {row["path"] for row in manifest}
    assert len(paths) == len(manifest)
    registered = {row["path"] for row in manifest if row["status"] == "registered"}
    assert registered == listed and len(registered) == capture["registered_lean_files"]
    for row in manifest:
        f = ROOT / row["path"]
        assert f.resolve().is_relative_to(ROOT) and f.is_file(), row["path"]
        content = f.read_bytes()
        assert len(content) == int(row["bytes"]), row["path"]
        assert hashlib.sha256(content).hexdigest() == row["sha256"], row["path"]
    graph = json.loads((ROOT / "environment/module-index.json").read_bytes())
    modules = graph["modules"]
    assert not graph["unresolved_imports"]
    assert set(m["source"] for m in modules.values()) <= paths
    assert registered <= set(m["source"] for m in modules.values())
    checked, visiting = set(), set()
    def visit(m):
        if m in checked:
            return
        assert m not in visiting, ("cyclic import", m)
        visiting.add(m)
        for dependency in modules[m]["dependencies"]:
            visit(dependency)
        visiting.remove(m)
        checked.add(m)
    for name in modules:
        visit(name)
    print(f"OK: {capture['cutoff']} milestones; {len(records)} records; "
          f"{len(registered)} registered Lean files; {len(manifest)} total Lean files; "
          f"{len(checked)} indexed modules.")
    print("Source identity, record coverage and import ordering checks passed.")


if __name__ == "__main__":
    main()

