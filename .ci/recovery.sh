#!/usr/bin/env bash
set -euo pipefail

for source in "$@"; do
  if [[ ! -s ${source%.lean}.olean ]]; then
    echo "Missing module output for $source" >&2
    exit 1
  fi
done
export LEAN_PATH="$PWD"
audit=$("${IZOM_LEAN:?}" --stdin <<'LEAN'
import Izom
#print axioms ISARecovery.Explorp.recover_florp
LEAN
)
printf '%s\n' "$audit"
if [[ "$audit" == *sorryAx* ]]; then
  echo "The recovery proof depends on sorryAx" >&2
  exit 1
fi
