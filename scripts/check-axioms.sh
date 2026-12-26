#!/usr/bin/env bash
# Fail if a declaration of the library or of Solution.lean uses an axiom other than
# propext, Classical.choice and Quot.sound.  Run after `lake build`.
set -euo pipefail
cd "$(dirname "$0")/.."

names=$(python3 -c 'import json; print(" ".join(json.load(open("comparator.json"))["theorem_names"]))')
report=$(
  {
    echo 'import Solution'
    echo 'import Lean'
    cat <<'LEAN'
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[i.toNat]!
    unless module == `Solution || module.getRoot == `PathCategoryExtensionality do continue
    count := count + 1
    for a in ← collectAxioms name do
      unless allowed.contains a do throwError "{name} uses the axiom {a}"
  logInfo m!"{count} declarations checked"
LEAN
    for name in $names; do echo "#print axioms $name"; done
  } | lake env lean --stdin
) || { echo "$report"; exit 1; }
echo "$report"
if grep -q sorryAx <<<"$report"; then echo "error: a proof is missing" >&2; exit 1; fi
grep -Eq '[1-9][0-9]{2,} declarations checked' <<<"$report" ||
  { echo "error: the library was not read" >&2; exit 1; }
