"""Check a fresh transcript from the exact command in README.md."""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def audit(source, log):
    names = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
    if len(names) != 54 or len(set(names)) != 54 or names[0] != "Noisy.All.all_even_threshold":
        raise ValueError("Expected 54 distinct declarations starting with the main theorem")
    if re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|unsafe|extern|implemented_by)\b", source):
        raise ValueError("Review the source for a prohibited declaration or proof shortcut")
    if log.count("depends on axioms:") != len(names):
        raise ValueError("Unexpected report count")
    rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]\n]+)\]$", log, re.MULTILINE)
    if [name for name, _ in rows] != names:
        raise ValueError("Transcript order or declaration names differ from AllEven.lean")
    for name, axioms in rows:
        extra = {x.strip() for x in axioms.split(",")} - ALLOWED
        if extra:
            raise ValueError(f"{name} uses unexpected axioms {extra}")
    if re.search(r"warning:|error:|sorryAx", log):
        raise ValueError("Lean emitted a diagnostic")
    print("PASS. All 54 declarations use only the permitted axioms.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 check_axioms.py LEAN_LOG")
    audit(Path(__file__).with_name("AllEven.lean").read_text(encoding="utf-8"),
          Path(sys.argv[1]).read_text(encoding="utf-8"))
