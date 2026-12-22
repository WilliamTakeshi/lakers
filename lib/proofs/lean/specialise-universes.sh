#!/bin/sh
set -eu
cd "$(dirname "$0")"

perl -0pi -e 's/\bType(\s+)_(?![A-Za-z0-9_])/Type/g' \
  Lakers/Extraction/Types.lean Lakers/Extraction/Funs.lean \
  Lakers/Extraction/Specs.lean Lakers/Extraction/ProofObligations.lean
