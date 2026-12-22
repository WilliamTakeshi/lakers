#!/bin/bash
set -eu
shared=$(realpath "$(dirname "$0")/../../../shared/proofs/lean")

args=()
for arg in "$@"; do
  if [ "$arg" = --unshare-all ]; then
    args+=(--ro-bind "$shared" "$shared")
  fi
  args+=("$arg")
done

exec bwrap "${args[@]}"
