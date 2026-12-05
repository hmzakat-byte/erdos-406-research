"""Compare an ordinary Lake build's axiom audit with the checked-in record."""
import argparse
import re
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_RECORD = re.compile(
    r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)


def read_audit(path):
    log = path.read_text(encoding="utf-8-sig", errors="replace")
    if "Build completed successfully." not in log or re.search(r"^error:", log, re.M):
        raise SystemExit(f"{path}: successful Lake build required")
    entries = {}
    for theorem, axioms in AXIOM_RECORD.findall(log):
        dependencies = frozenset(a.strip() for a in axioms.split(",") if a.strip())
        if dependencies - STANDARD:
            raise SystemExit(f"{path}: unexpected axioms for {theorem}: {sorted(dependencies - STANDARD)}")
        if entries.setdefault(theorem, dependencies) != dependencies:
            raise SystemExit(f"{path}: inconsistent audit for {theorem}")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build_log", type=Path)
    args = parser.parse_args()
    expected = read_audit(Path(__file__).with_name("AXIOMS.txt"))
    actual = read_audit(args.build_log)
    if not expected:
        raise SystemExit("AXIOMS.txt contains no declarations")
    different = sorted(name for name in expected.keys() | actual.keys()
                       if expected.get(name) != actual.get(name))
    if different:
        raise SystemExit("Mismatched or missing declarations:\n" + "\n".join(different))
    print(f"Verified the axiom audit for {len(actual)} declarations.")


if __name__ == "__main__":
    main()
