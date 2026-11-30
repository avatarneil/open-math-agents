#!/usr/bin/env python3
"""Check the matching research modules with the repository's pinned Lean and Mathlib."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", default=["MatchingCounterexample"])
    parser.add_argument("--project", type=Path, required=True,
                        help="built formal-conjectures project (normally .oma/formal-conjectures)")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    project = args.project.resolve()
    if not (project / "lean-toolchain").is_file():
        parser.error("--project needs a Lean project with its lean-toolchain file")
    base_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=project, text=True).strip()
    with tempfile.TemporaryDirectory(prefix="matching-lean-") as out:
        env = dict(os.environ, LEAN_PATH=out + os.pathsep + base_path)
        done = set()

        def check(name):
            if name in done:
                return
            if not name.isidentifier() or not (source / (name + ".lean")).is_file():
                parser.error("missing research module " + name)
            path = source / (name + ".lean")
            for line in path.read_text().splitlines():
                if line.startswith("import "):
                    for dep in line.split()[1:]:
                        if (source / (dep + ".lean")).is_file():
                            check(dep)
            print("Checking " + name, flush=True)
            subprocess.run(["lean", "--root=" + str(source), "-o",
                            str(Path(out) / (name + ".olean")), str(path)],
                           cwd=project, env=env, check=True)
            done.add(name)

        for module in args.modules:
            check(module)


if __name__ == "__main__":
    main()
