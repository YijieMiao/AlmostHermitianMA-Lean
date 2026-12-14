"""Run the four standalone Lean files and check every reported axiom set."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SECTIONS = {3: 8, 4: 16, 5: 20, 6: 20}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(section, count):
    source = Path("SectionChecks") / f"ma_round{section}_algebra.lean"
    code = (ROOT / source).read_text(encoding="utf-8")
    namespace = re.search(r"^namespace (\w+)$", code, re.M).group(1)
    names = re.findall(r"^theorem (\w+)\b", code, re.M)
    expected = {f"{namespace}.{name}" for name in names}
    if len(expected) != count or len(names) != count:
        raise ValueError(f"{source}: expected {count} distinct theorems")

    result = subprocess.run(
        ["lean", "-DwarningAsError=true", str(source)],
        cwd=ROOT, stdout=subprocess.PIPE, text=True, encoding="utf-8",
    )
    if result.returncode:
        raise SystemExit(result.stdout or result.returncode)
    checked = set()
    for line in result.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not match:
            raise ValueError(f"{source}: unexpected Lean output {line!r}")
        name, axioms = match.groups()
        extra = set((axioms or "").split(", ")) - {""} - ALLOWED
        if extra or name in checked:
            raise ValueError(f"{source}: unexpected or duplicate report for {name}: {line}")
        checked.add(name)
    if checked != expected:
        raise ValueError(f"{source}: mismatched reports {checked ^ expected}")
    print(f"Section {section}: {len(checked)} checks passed", flush=True)


if __name__ == "__main__":
    for number, total in SECTIONS.items():
        check(number, total)
    print(f"All {sum(SECTIONS.values())} scalar checks passed.")
