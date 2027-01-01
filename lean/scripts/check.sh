#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ${1:-} == --test ]]; then
  test -s comparator.json && test -s RegistrySolution.lean && test -s RegistryChallenge.lean
  exit
fi
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
lake env lean PrintAxioms.lean
lake comparator
