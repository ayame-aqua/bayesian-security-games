"""Compile both modules and check the reported dependencies of each audited declaration.

Run with 'lake env python scripts/check_lean_axioms.py' from the package root.
"""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MODULES = {"BayesianSecurityGames": 22, "BayesianTracking": 39}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def audit(module, expected, build):
    source = (ROOT / f"{module}.lean").read_text(encoding="utf-8")
    clean = re.sub(r"--[^\n]*|/-.*?-/", "", source, flags=re.S)
    if re.search(r"\b(sorry|admit|axiom)\b", clean):
        raise SystemExit(f"{module} has an unfinished proof or an axiom declaration")
    names = re.findall(r"^#print axioms (\S+)", clean, flags=re.M)
    if len(names) != expected or len(set(names)) != expected:
        raise SystemExit(f"Expected {expected} distinct checks in {module}")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(build), env.get("LEAN_PATH")]))
    # Resolve the import of the base module from this run, before any cached package.
    result = subprocess.run(
        ["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-R", ".", "-o", str(build / f"{module}.olean"), f"{module}.lean"],
        cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8", errors="replace",
    )
    log = result.stdout
    print(log, end="")
    if result.returncode or re.search(r"\b(?:warning|error):|sorryAx", log):
        raise SystemExit(f"Compiler diagnostics in {module}")
    checks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    if sorted(name for name, _ in checks) != sorted(names):
        raise SystemExit(f"Missing or unexpected dependency reports in {module}")
    for name, axioms in checks:
        extra = {a.strip() for a in axioms.split(",")} - STANDARD
        if extra:
            raise SystemExit(f"Unexpected axioms for {name} {extra}")
    print(f"{module} passed {expected} dependency checks")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    with TemporaryDirectory(prefix="budget-lean-") as tmp:
        for name, count in MODULES.items():
            audit(name, count, Path(tmp))
    print(f"Verified {sum(MODULES.values())} declarations in {len(MODULES)} modules.")

