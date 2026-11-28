"""Build each Lean module and audit the transitive dependencies of its theorems."""

import os
from pathlib import Path
import re
import shutil
import subprocess


LEAN_DIR = Path(__file__).resolve().parents[1] / "lean"
MODULES = ("FieldTheory", "StatMech", "Quantum", "PulseComb", "CubicClock", "CubicSwitchBound",
           "IsingStrip", "StripResponse", "SevenThreshold", "WernerSeven")


def run(command):
    program = shutil.which(command[0])
    if program is None:
        raise SystemExit(f"{command[0]} is missing from PATH")
    print("$ " + " ".join(command), flush=True)
    result = subprocess.run([program, *command[1:]], cwd=LEAN_DIR,
                            env={**os.environ, "NO_COLOR": "1"},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="strict")
    print(result.stdout, end="")
    print(f"exit {result.returncode}", flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)


def main():
    sources = sorted((LEAN_DIR / "Frontiers").glob("*.lean")) + [LEAN_DIR / "Frontiers.lean"]
    forbidden = re.compile(r"\b(?:sorry|admit|native_decide|axiom)\b")
    for source in sources:
        match = forbidden.search(source.read_text(encoding="utf-8"))
        if match:
            raise SystemExit(f"{source.name}: found {match.group()}")
    print(f"PASS source check: {len(sources)} Lean sources", flush=True)
    run(["lean", "--version"])
    run(["lake", "--version"])
    for module in MODULES:
        run(["lake", "build", f"Frontiers.{module}"])
    run(["lake", "build"])
    run(["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"])


if __name__ == "__main__":
    main()
