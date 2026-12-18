#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Supply the absolute directory of a built Lean 4.19 Mathlib project.}"
lake env lean "$here/Collision.lean" | diff -u "$here/Collision.log" -
echo "All 17 Lean axiom reports match."
