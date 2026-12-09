"""Reject proof holes and audit axioms of all public Lean theorems."""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom)\b")


def lean_sources() -> list[Path]:
    return sorted((LEAN / "GrhCrypto").rglob("*.lean"))


def main() -> int:
    errors = []
    names = []
    for path in lean_sources():
        text = path.read_text()
        if FORBIDDEN.search(text):
            errors.append(f"{path}: forbidden proof hole or axiom")
        for match in re.finditer(
            r"^namespace\s+([A-Za-z0-9_.]+)(.*?)^end\s+\1", text, re.MULTILINE | re.DOTALL
        ):
            prefix, block = match.group(1), match.group(2)
            names.extend(
                f"{prefix}.{name}"
                for name in re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", block, re.MULTILINE)
            )
        outside = re.sub(
            r"^namespace\s+[A-Za-z0-9_.]+.*?^end\s+[A-Za-z0-9_.]+", "", text, flags=re.MULTILINE | re.DOTALL
        )
        names.extend(re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", outside, re.MULTILINE))
    probe = ROOT / "lean" / "AxiomCheck.lean"
    body = "import GrhCrypto\n\n" + "\n".join(f"#print axioms {name}" for name in names) + "\n"
    probe.write_text(body)
    try:
        result = subprocess.run(["lake", "env", "lean", "AxiomCheck.lean"], cwd=LEAN,
                                text=True, capture_output=True, check=False)
        if result.returncode:
            errors.append(result.stdout + result.stderr)
        else:
            for line in result.stdout.splitlines():
                match = re.search(r"depends on axioms: \[(.*)\]", line)
                if match:
                    used = {x.strip() for x in match.group(1).split(",") if x.strip()}
                    if not used <= ALLOWED:
                        errors.append(line)
            print(result.stdout.rstrip())
    finally:
        probe.unlink(missing_ok=True)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Lean audit passed: {len(names)} declarations; no proof holes.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
