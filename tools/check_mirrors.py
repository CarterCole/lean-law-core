"""Check LawCore/Interop.lean's mirrors against the upstream libraries.

Each mirror in Interop.lean copies one inductive type from another project.
This script fetches the upstream file from the project's default branch,
reads the constructors of that type, and fails if they differ from the
mirror's: an upstream rename or a new constructor means the `Iso`, `Embed`
or `Classify` proofs no longer describe the real type.

    python3 tools/check_mirrors.py          # check all, exit 1 on drift
"""

import re
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INTEROP = ROOT / "LawCore" / "Interop.lean"

# (mirror namespace, mirror type, upstream repo, branch, path, upstream type)
MIRRORS = [
    ("Lexifina", "Norm", "lexifina/lean-us-law", "main", "Logic/Kernel/Norm.lean", "Norm"),
    ("Lexifina", "NKind", "lexifina/lean-us-law", "main", "UsLaw/Kernel/Norm.lean", "NKind"),
    ("Canada", "RuleKind", "richardsondx/lean-canadian-law", "main", "CaLaw/Rules.lean", "RuleKind"),
    ("Canada", "OverrideKind", "richardsondx/lean-canadian-law", "main", "CaLaw/Rules.lean", "OverrideKind"),
    ("Deontic", "DeonticOp", "Flecart/deontic", "main", "Deontic/Basic.lean", "DeonticOp"),
    ("LeanLex", "Belnap", "santiberis/lean-lex", "master", "LeanLex/Belnap.lean", "Belnap"),
    ("LeanLex", "NormRank", "santiberis/lean-lex", "master", "LeanLex/Bitemporal.lean", "NormRank"),
    ("LeanDRO", "PremiseKind", "franklinbaldo/leandro", "main", "LeanDRO/Audit/Premise.lean", "PremiseKind"),
    ("LeanDRO", "Stability", "franklinbaldo/leandro", "main", "LeanDRO/Audit/Premise.lean", "Stability"),
]


def constructors(src: str, name: str) -> list[str]:
    """Constructor names of `inductive name`, in order, comments removed."""
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    m = re.search(rf"^inductive {name}\b[^\n]*\n(.*?)(?=^\S|\Z)", src, flags=re.S | re.M)
    if not m:
        raise LookupError(f"inductive {name} not found")
    body = m.group(1).split("deriving")[0]
    return re.findall(r"\|\s*([A-Za-z_][A-Za-z0-9_']*)", body)


def mirror_source(ns: str) -> str:
    text = INTEROP.read_text()
    m = re.search(rf"^namespace {ns}\n(.*?)^end {ns}\n", text, flags=re.S | re.M)
    if not m:
        raise LookupError(f"namespace {ns} not in Interop.lean")
    return m.group(1)


def fetch(repo: str, branch: str, path: str) -> str:
    url = f"https://raw.githubusercontent.com/{repo}/{branch}/{path}"
    req = urllib.request.Request(url, headers={"User-Agent": "lean-law-core-check-mirrors"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return r.read().decode()


def main() -> int:
    cache: dict[str, str] = {}
    drift = 0
    for ns, mine, repo, branch, path, theirs in MIRRORS:
        key = f"{repo}/{branch}/{path}"
        try:
            if key not in cache:
                cache[key] = fetch(repo, branch, path)
            up = constructors(cache[key], theirs)
            here = constructors(mirror_source(ns), mine)
        except Exception as e:  # network or parse failure is drift too
            print(f"FAIL  {ns}.{mine}: {e}")
            drift += 1
            continue
        if up == here:
            print(f"ok    {ns}.{mine} = {repo} {theirs} ({len(up)} constructors)")
        else:
            drift += 1
            print(f"DRIFT {ns}.{mine} vs {repo} {theirs}")
            print(f"      upstream: {up}")
            print(f"      mirror:   {here}")
    return 1 if drift else 0


if __name__ == "__main__":
    sys.exit(main())
