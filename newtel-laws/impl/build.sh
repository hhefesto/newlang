#!/bin/sh
# Builds impl/bin/judge (from Judge.bend, the human's) and impl/bin/newtel
# (from impl/Main.bend), with the Bend and the C compiler flake.nix pins.
# A thin shim: everything else is Bend.
set -eu
NEWTEL_ROOT=$(cd "$(dirname "$0")/.." && pwd)
export NEWTEL_ROOT
. "$NEWTEL_ROOT/impl/env.sh"
cd "$NEWTEL_ROOT"
mkdir -p impl/bin
bend Judge.bend -o impl/bin/judge
bend impl/Main.bend -o impl/bin/newtel
