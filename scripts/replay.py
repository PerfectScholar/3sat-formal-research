"""Replay the archived Lean sources in dependency order, using the original checker convention."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
INDEX = json.loads((ROOT / "environment/module-index.json").read_text(encoding="utf-8"))
LOCK = json.loads((ROOT / "environment/dependencies.json").read_text(encoding="utf-8"))
MODULES = INDEX["modules"]


def die(message):
    raise SystemExit(message)


def run(command, **kwargs):
    subprocess.run([str(x) for x in command], check=True, **kwargs)


def git(path, *args):
    return subprocess.check_output(
        ["git", "-C", str(path), *args], text=True, encoding="utf-8"
    ).strip()


def check_checkout(path, revision):
    if not path.is_dir() or git(path, "rev-parse", "HEAD") != revision:
        die(f"Dependency revision mismatch: {path.name}")
    if git(path, "status", "--porcelain", "--untracked-files=no"):
        die(f"Tracked dependency source differs: {path.name}")


def prepare(dep, lake):
    if not dep.exists():
        dep.parent.mkdir(parents=True, exist_ok=True)
        run(["git", "clone", "--no-checkout", LOCK["repository"], dep])
        run(["git", "-C", dep, "checkout", "--detach", LOCK["revision"]])
    check_checkout(dep, LOCK["revision"])
    # Lake reads the pinned upstream manifest. Build/restore its libraries using its normal entry.
    run([lake, "build"], cwd=dep)
    check_dependencies(dep)


def check_dependencies(dep):
    check_checkout(dep, LOCK["revision"])
    package_root = dep / ".lake/packages"
    for package in LOCK["packages"]:
        check_checkout(package_root / package["name"], package["revision"])


def order(targets):
    done, visiting, result = set(), set(), []
    def visit(name):
        if name in done:
            return
        if name in visiting:
            die(f"Import cycle: {name}")
        if name not in MODULES:
            die(f"Module absent from index: {name}")
        visiting.add(name)
        for prior in MODULES[name]["dependencies"]:
            visit(prior)
        visiting.remove(name)
        done.add(name)
        result.append(name)
    for name in targets:
        visit(name)
    return result


def find_targets(args):
    targets = list(args.target or [])
    if args.all:
        targets.extend(MODULES)
    if args.milestone:
        with (ROOT / "history/index.csv").open(encoding="utf-8", newline="") as file:
            for row in csv.DictReader(file):
                if int(row["milestone"]) in args.milestone:
                    targets.extend(Path(p).stem for p in row["files"].split("; "))
    if not targets:
        die("Choose --target MODULE, --milestone N, or --all. Add --plan for a dry run.")
    return list(dict.fromkeys(targets))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", action="append")
    parser.add_argument("--milestone", type=int, action="append")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--setup", action="store_true", help="Clone/build pinned Cslib Frontier")
    parser.add_argument("--dependency-root", type=Path, default=ROOT / ".replay/dependency")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--build-dir", type=Path, default=ROOT / ".replay/build")
    parser.add_argument("--trusted-prerequisites", type=Path,
                        help="Use previously compiled project prerequisites; only requested targets are checked")
    args = parser.parse_args()
    targets = find_targets(args)
    planned = order(targets)
    selected_sources = {MODULES[name]["source"] for name in planned}
    problems = [e for e in INDEX["unresolved_imports"] if e[0] in selected_sources]
    if problems:
        die(f"Unresolved imports in requested closure: {problems}")
    print(f"{len(targets)} targets, {len(planned)} modules in archived import closure")
    if args.plan:
        print("\n".join(f"{name}\t{MODULES[name]['source']}" for name in planned))
        return
    # The root toolchain is pinned. A custom executable must report the same version.
    version = subprocess.check_output([args.lean, "--version"], text=True, cwd=ROOT)
    if "version 4.36.0-rc2" not in version:
        die(f"Expected Lean 4.36.0-rc2, found: {version.strip()}")
    dep = args.dependency_root.resolve()
    if args.setup:
        prepare(dep, args.lake)
    check_dependencies(dep)
    paths = [dep / ".lake/build/lib/lean"]
    paths.extend(dep / ".lake/packages" / p["name"] / ".lake/build/lib/lean"
                 for p in LOCK["packages"])
    if not paths[0].exists():
        die("Missing compiled Cslib Frontier. Use --setup or supply a built checkout.")
    # Some upstream packages (e.g. Cli) need no compiled library for these imports.
    # Lean itself reports a missing imported module if one is actually required.
    paths = [p for p in paths if p.exists()]
    build = args.build_dir.resolve()
    # A fresh output directory avoids treating stale artifacts as verification.
    build.mkdir(parents=True, exist_ok=True)
    if any(build.iterdir()):
        die(f"Build directory must be empty: {build}")
    env = os.environ.copy()
    if args.trusted_prerequisites:
        prerequisites = args.trusted_prerequisites.resolve()
        if not prerequisites.is_dir():
            die("Prerequisite directory missing")
        # Preserve the original checker's priority for upstream Cslib Frontier modules.
        paths.insert(1, prerequisites)
        selected = [name for name in planned if name in targets]
        print("Target-only replay using existing compiled prerequisites.")
    else:
        selected = planned
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *paths]))
    with (build / "replay.jsonl").open("w", encoding="utf-8") as log:
        for i, name in enumerate(selected, 1):
            source = ROOT / MODULES[name]["source"]
            print(f"[{i}/{len(selected)}] {name}", flush=True)
            cmd = [args.lean, f"--root={ROOT}", "-o", build/f"{name}.olean", source]
            logfile = build / f"{name}.log"
            with logfile.open("w", encoding="utf-8") as output:
                result = subprocess.run([str(x) for x in cmd], cwd=ROOT, env=env,
                                        stdout=output, stderr=subprocess.STDOUT)
            log.write(json.dumps({"module": name, "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                                  "returncode": result.returncode}) + "\n")
            log.flush()
            if result.returncode:
                die(f"Replay failed at {name}; see {logfile}")
    print(f"Completed {len(selected)} module checks.")


if __name__ == "__main__":
    main()

