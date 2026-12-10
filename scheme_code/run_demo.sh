#!/usr/bin/env bash
# Minimal end-to-end smoke run: 2 measured samples at N = 3 for both schemes.
set -euo pipefail
cd "$(dirname "$0")"
OUT="${1:-demo_output}"
mkdir -p "$OUT"

( cd pgus && cargo run --release --locked -- bench-online 2 3 3 1 \
    > "../$OUT/pgus_raw.csv" 2> "../$OUT/pgus.stderr" )
( cd proposed && cargo run --release --locked -- bench-online 2 3 3 1 \
    > "../$OUT/proposed_raw.csv" 2> "../$OUT/proposed.stderr" )

wc -l "$OUT/pgus_raw.csv" "$OUT/proposed_raw.csv"
grep -c '^detail_v1,' "$OUT/pgus.stderr" "$OUT/proposed.stderr"
echo "wrote $OUT"