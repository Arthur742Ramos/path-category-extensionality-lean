#!/usr/bin/env python3
"""Check that the statement file, the library, comparator.json and formalization.yaml agree."""
import json
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
errors = []


def check(condition, message):
    if not condition:
        errors.append(message)


def without_comments(text):
    """Drop line comments and nested block comments."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif not depth and text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def between(text, start, end):
    return text[text.index(start) : text.index(end)].rstrip()


config = json.loads((ROOT / "comparator.json").read_text())
metadata = yaml.safe_load((ROOT / "formalization.yaml").read_text())
challenge = (ROOT / "Challenge.lean").read_text()
definitions = (ROOT / "PathCategoryExtensionality" / "Definitions.lean").read_text()
names = config["theorem_names"]

# The definitions in Challenge.lean are those of the library, word for word.
check(
    between(challenge, "namespace PathCategories", "/-! ## The theorems -/")
    == between(definitions, "namespace PathCategories", "end PathCategories"),
    "Challenge.lean and Definitions.lean have different definitions",
)

# Challenge.lean imports only Mathlib, stays small, and leaves out exactly the selected proofs.
imports = re.findall(r"^(?:public )?import (\S+)", challenge, re.M)
check(imports and all(i.startswith("Mathlib.") for i in imports), "Challenge.lean imports more than Mathlib")
check(challenge.count("\n") <= 1000 and len(challenge.encode()) <= 100 * 1024, "Challenge.lean is too large")
holes = len(re.findall(r"\bsorry\b", without_comments(challenge)))
check(holes == len(names), f"Challenge.lean has {holes} holes for {len(names)} theorems")

# Nothing is left out or assumed elsewhere.
for path in [ROOT / "Solution.lean", *ROOT.glob("PathCategoryExtensionality*.lean"),
             *ROOT.glob("PathCategoryExtensionality/**/*.lean")]:
    found = re.search(r"\b(sorry|admit|native_decide|axiom)\b", without_comments(path.read_text()))
    check(not found, f"{path.relative_to(ROOT)} contains {found and found.group()}")

# The metadata describes the same theorems.
check(set(config["permitted_axioms"]) == AXIOMS, "comparator.json permits other axioms")
status = metadata["status"]
check([r["declaration"] for r in status["main_results"]] == names, "main_results differ from comparator.json")
check([s["lean"] for s in metadata["alignment"]["statements"]] == names, "alignment differs from comparator.json")
check(status["sorry_count"] == 0 and status["sorry_in_definitions"] == 0, "wrong sorry count")
check(set(status["axioms"]) == AXIOMS, "wrong axioms in formalization.yaml")
check(metadata["project"]["license"] == "MIT", "formalization.yaml and LICENSE differ")
check("Permission is hereby granted, free of charge" in (ROOT / "LICENSE").read_text(), "LICENSE is not MIT")

for error in errors:
    print(f"error: {error}", file=sys.stderr)
if errors:
    sys.exit(1)
print(f"{len(names)} theorems: statements, definitions and metadata agree")
