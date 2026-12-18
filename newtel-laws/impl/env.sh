# Sourced by build.sh and the test scripts: the pinned Bend and its C compiler.
export BEND_NO_TELEMETRY=1
export LC_ALL=C.UTF-8
BEND_HOME=$(nix build "$NEWTEL_ROOT#bend" --offline --no-link --print-out-paths 2>/dev/null)
CLANG_HOME=$(nix build "$NEWTEL_ROOT#clang" --offline --no-link --print-out-paths 2>/dev/null)
export PATH="$BEND_HOME/bin:$CLANG_HOME/bin:$PATH"
