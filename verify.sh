#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean -DwarningAsError=true Tests.lean
# Audit every source file, including private declarations hidden by module imports.
shopt -s globstar nullglob
{
  while IFS= read -r line; do
    if [[ "$line" == '-- verify.sh inserts'* ]]; then
      for path in ATSP/**/*.lean; do
        mod=${path%.lean}
        printf 'import all %s\n' "${mod//\//.}"
      done
    else
      printf '%s\n' "$line"
    fi
  done < Audit.lean
} | lake env lean -DwarningAsError=true --stdin
