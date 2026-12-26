#!/usr/bin/env python3
"""Compare the Mathlib imports of Challenge and Solution with the pinned Lean."""

import argparse
from collections import deque
import json
from pathlib import Path
import subprocess


ALLOWED = ("Mathlib.Analysis.", "Mathlib.MeasureTheory.", "Mathlib.LinearAlgebra.")


def local_graph():
    """Use Lean's header parser even for the local files that have not been built."""
    files = [Path("Challenge.lean"), Path("Solution.lean"), *Path("Takagi").rglob("*.lean")]
    headers = json.loads(subprocess.check_output(["lean", "--deps-json", *files]))["imports"]
    graph = {}
    for file, header in zip(files, headers, strict=True):
        if header["errors"]:
            raise ValueError(f"{file} {header['errors']}")
        name = ".".join(file.with_suffix("").parts)
        graph[name] = {i["module"] for i in header["result"]["imports"]} - {"Init"}
    return graph


def mathlib_graph(roots):
    """Read the import graph from the compiled modules loaded by Lean."""
    query = "".join(f"import {name}\n" for name in sorted(roots)) + """
run_cmd do
  let h := (← Lean.getEnv).header
  for name in h.moduleNames, data in h.moduleData do
    if name.getRoot == `Mathlib then
      let deps := data.imports.toList.map (·.module.toString)
      IO.println ("deps " ++ name.toString ++ " " ++ String.intercalate " " deps)
"""
    result = subprocess.run(["lean", "--stdin"], input=query, text=True,
                            stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout or "Lean could not load the dependencies")
    graph = {}
    for line in result.stdout.splitlines():
        if line.startswith("deps "):
            _, name, *deps = line.split()
            graph[name] = {d for d in deps if d.startswith("Mathlib.")}
    return graph


def paths(graph, start):
    """Return one shortest import path to each reachable module."""
    found = {start: [start]}
    todo = deque([start])
    while todo:
        name = todo.popleft()
        for dep in sorted(graph.get(name, ())):
            if dep not in found:
                found[dep] = [*found[name], dep]
                todo.append(dep)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paths", action="store_true",
                        help="show one import path to each additional Mathlib module")
    args = parser.parse_args()
    local = local_graph()
    roots = set(paths(local, "Solution")) - local.keys()
    baseline = set(paths(local, "Challenge")) - local.keys()
    external = mathlib_graph(roots | baseline)
    graph = local | external
    challenge = paths(graph, "Challenge").keys() & external.keys()
    routes = paths(graph, "Solution")
    solution = routes.keys() & external.keys()
    added = solution - challenge
    extra = {m for m in roots if not m.startswith(ALLOWED)}
    indirect = {m for m in added if not m.startswith(ALLOWED)}
    print(f"Challenge loads {len(challenge)} Mathlib modules.")
    print(f"Solution loads {len(solution)}, including {len(added)} beyond Challenge.")
    print(f"{len(extra)} external imports outside analysis, measure theory and linear algebra.")
    for name in sorted(extra):
        print(" ", name)
    print(f"{len(indirect)} additional transitive modules fall outside those areas.")
    for area in ["NumberTheory", "RingTheory"]:
        names = sorted(m for m in added if m.startswith(f"Mathlib.{area}."))
        print(f"Solution adds {len(names)} {area} modules beyond Challenge.")
        for name in names:
            print(" ", name)
    if args.paths:
        for name in sorted(added):
            print(" -> ".join(routes[name]))
    if extra:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
