#!/usr/bin/env bash
# Build the proof and replay both theorem closures without loading the Challenge.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Download only the Mathlib imports used by this project and their dependencies.
imports=()
while IFS= read -r name; do
  imports+=("$name")
done < <(sed -n 's/^public import \(Mathlib\..*\)/\1/p' Treewidth/*.lean | sort -u)
lake exe cache get "${imports[@]}"
lake build Challenge Solution
lake env lean Audit.lean | tee "$work/axioms"

for target in Labelling.theorem1 Labelling.theorem2; do
  grep -Fxq "'$target' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/axioms"
done

prefix=$(lean --print-prefix)
lake env leanexport Solution -- Labelling.theorem1 Labelling.theorem2 > "$work/solution.ndjson"
"$prefix/bin/leanchecker" --silent --from-export "$work/solution.ndjson"
"$prefix/bin/con-ron" "$work/solution.ndjson"
