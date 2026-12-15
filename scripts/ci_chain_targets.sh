#!/bin/sh
# Prints the Lake targets that CI builds on `chain` (.github/workflows/ci.yml says why not all): FeProofs, and the modules of
# this package that the instance generator and the link-2 census import, which are the pass proofs an end-to-end instance
# rests on, without the kernel instances and the tests.
#
# Usage: scripts/ci_chain_targets.sh
set -eu
cd "$(dirname "$0")/.."
echo FeProofs
sed -n 's/^import \(Fe\.[^ ]*\).*/\1/p' scripts/GenInstance.lean scripts/Link2Census.lean | sort -u | while read -r m; do
  # A module of fe-spec, which builds with the modules that import it, is not a target of this package.
  if [ -f "$(echo "$m" | tr . /).lean" ]; then echo "$m"; fi
done
