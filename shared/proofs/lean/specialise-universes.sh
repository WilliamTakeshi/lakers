#!/bin/sh
set -eu
cd "$(dirname "$0")"

perl -0pi -e 's/\bType(\s+)_(?![A-Za-z0-9_])/Type/g' \
  LakersShared/Extraction/Types.lean LakersShared/Extraction/Funs.lean \
  LakersShared/Extraction/Specs.lean LakersShared/Extraction/ProofObligations.lean
