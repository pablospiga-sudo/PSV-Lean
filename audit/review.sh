#!/usr/bin/env bash
# Supplementary statements derived using the compiled library.
set -euo pipefail
cd "$(dirname "$0")/.."
for file in audit/Review*.lean; do
  echo "Checking $file"
  lake env lean -DwarningAsError=true "$file"
done
