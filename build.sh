#!/bin/sh
# Build (or `./build.sh test`) and show only diagnostics; exits with lake's status. Fails if any
# file switches the heartbeat limit off: a proof that needs that is a performance bug, not a proof.
cd "$(dirname "$0")" || exit 1
if grep -rnE "set_option +maxHeartbeats +0" --include='*.lean' ACClassical ACClassicalTest; then
  echo "build.sh: \`maxHeartbeats 0\` is not allowed"; exit 1
fi
pkgs=.lake/packages
grep -q '^packagesDir = "\.\./ac-core/\.lake/packages"' lakefile.toml && pkgs=../ac-core/.lake/packages
if [ ! -f "$pkgs/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  lake exe cache get || echo "build.sh: warning: could not fetch Mathlib cache; building from source" >&2
fi
if [ "$1" = test ]; then shift; set -- test "$@"; else set -- build "$@"; fi
out=$(timeout 1800 lake "$@" 2>&1); status=$?
printf '%s\n' "$out" | grep -v "^✔\|^⣿\|^trace:\|Building\|^info: \[\|^ *\[apply\]\|^Hint\|^Note: This linter\|^$" |
  grep -v "^warning: \(VCVio\|ToMathlib\|PolyFun\)/\|Replayed" | head -"${LINES_MAX:-80}"
exit $status
