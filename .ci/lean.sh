#!/usr/bin/env bash
set -euo pipefail

lean --version
lake build
lake env lean --stdin <<'LEAN'
import Izom
#print axioms ISARecovery.Explorp.recover_florp
LEAN
lake env lean checks/OracleAgreement.lean
