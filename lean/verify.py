#!/usr/bin/env python3
"""Clean Lean check from the sources. Run in a matching Mathlib environment."""
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import argparse
import hashlib
import os
import re
import subprocess

MODULES = "Targets Extract Rigidity Projection Count Transfer Ambient Localize Partners Three Growth Applications Input Tower Uniform Mix Sharp Examples Check".split()
TARGET = "826006f666f4db568d48a461cb4e19d0c01a2dc5c65cfb59d467a43b0f2289f8"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, description):
    if not condition:
        raise SystemExit(description)


def output(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, required=True, help="pinned Mathlib git checkout")
    p.add_argument("--fresh", action="store_true", help="also replay the complete import closure")
    args = p.parse_args()
    start = monotonic()
    version = output("lean", "--version")
    print(version)
    require("4.33.1" in version and VERSION in version, "wrong Lean toolchain")
    rev = output("git", "-C", str(args.mathlib), "rev-parse", "HEAD")
    print("Mathlib", rev)
    require(rev == MATHLIB, "wrong Mathlib revision")
    require(set(MODULES) == {f.stem for f in ROOT.glob("*.lean")}, "module list mismatch")
    checks = []
    for name in MODULES:
        buf = (ROOT / (name + ".lean")).read_bytes()
        sha = hashlib.sha256(buf).hexdigest()
        print("SHA256", sha, name + ".lean")
        if name == "Targets":
            require(sha == TARGET, "target bytes differ")
        src = buf.decode("utf-8")
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b", src),
                "unexpected token in " + name)
        checks.extend(re.findall(r"^#print axioms (\w+)$", src, re.M))
    require(len(checks) == 31 and len(set(checks)) == len(checks), "axiom check list changed")
    paths = [str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
    require(paths, "run under lake env or supply a compiled Mathlib on LEAN_PATH")
    with TemporaryDirectory(prefix="idsp-check-") as build:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([build] + paths), LEAN_NUM_THREADS="2")
        def run(*cmd, stdin=None, reject=False):
            print("+", " ".join(cmd).replace(build, "<clean>"), flush=True)
            proc = subprocess.run(cmd, cwd=ROOT, env=env, input=stdin, text=True, encoding="utf-8",
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(proc.stdout, end="", flush=True)
            print("exit", proc.returncode, flush=True)
            if reject:
                require(proc.returncode == 1 and "type mismatch" in proc.stdout.lower()
                        and "Many" in proc.stdout and "Two" in proc.stdout,
                        "negative control failed for an unexpected reason")
            else:
                require(proc.returncode == 0 and "warning:" not in proc.stdout, "build or replay failed")
            return proc.stdout
        lean = ("lean", "-j2", "-DautoImplicit=false")
        for name in MODULES:
            receipt = run(*lean, "-o", str(Path(build)/(name+".olean")), name+".lean")
        ax = re.findall(r"'IDSP\.(\w+)' depends on axioms: \[([^\]]*)\]", receipt)
        require([n for n, _ in ax] == checks, "missing or unexpected axiom reports")
        for name, items in ax:
            require(set(items.split(", ")) <= STANDARD, "unexpected axiom in " + name)
        print("PASS axiom reports", len(ax))
        print("Negative control. A two-term theorem cannot fill the many-term target.")
        run(*lean, "--stdin", stdin="import Check\nopen IDSP\n"
            "example (h : Common) : Many := two h\n", reject=True)
        print("PASS negative control rejected as expected")
        replay = run("leanchecker", "-v", *MODULES)
        require(set(re.findall(r"^replaying (\w+)$", replay, re.M)) == set(MODULES),
                "unexpected replay list")
        if args.fresh:
            replay = run("leanchecker", "-v", "--fresh", "Check")
            require("replaying Check with --fresh" in replay, "missing fresh replay")
        print("PASS", len(MODULES), "modules. Fresh closure", args.fresh,
              "Elapsed seconds", round(monotonic() - start, 1))


if __name__ == "__main__":
    main()
