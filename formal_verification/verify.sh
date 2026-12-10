#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
chmod +x models/oracle
exec python3 tools/verify_v5.py "$@"
