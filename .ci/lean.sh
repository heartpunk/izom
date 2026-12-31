#!/usr/bin/env bash
set -euo pipefail

root=${IFRL_CI_ROOT:-${IFRL_SRC:?run inside nix develop .#ci}}
test "$(cat lean-toolchain)" = leanprover/lean4:v4.34.0
test "$(${IZOM_LEAN:?} --githash)" = 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b
# The shared Lean worker is on v4.36 and cannot supply IZOM's pinned toolchain.
export IFRL_BUILDBUDDY_MODE=local
exec bash "$root/ci/bazel.sh" test --lockfile_mode=error --override_module="ifrl=$root" \
  --action_env=IZOM_LEAN --test_env=IZOM_LEAN --test_output=all //:recovery_test
