#!/bin/sh
set -eu
cd "$(dirname "$0")"

template=Lakers/Extraction/ProofObligations.lean
config=.lake/comparator.json

mkdir -p .lake
awk '/^theorem( |$)/ { if (NF > 1) print $2; else want = 1; next } want && NF { print $1; want = 0 }' "$template" \
  | sed 's/^/lakers./' \
  | jq -R . | jq -s '{
      challenge_module: "Lakers.Extraction.ProofObligations",
      solution_module: "Lakers.Verification.ProofObligations",
      theorem_names: .,
      permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]
    }' > "$config"

(cd ../../../shared/proofs/lean && lake build LakersShared.Verification.ProofObligations)

COMPARATOR_BWRAP=$PWD/sandbox-with-shared.sh exec lake comparator --config="$config" "$@"
