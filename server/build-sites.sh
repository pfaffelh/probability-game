#!/usr/bin/env bash
# Builds the site of this checkout into <sites>/main, and writes beside it the Lean contexts of the
# game for the bridge: <sites>/allowed.txt (their SHA-256, `ALLOWED`) and <sites>/contexts (the
# contexts themselves, which the bridge elaborates ahead: `WARM`).
# With NOSWAP=1 the site stays in <sites>/main.new: server/deploy.sh puts it in place itself, when
# the bridge has the new contexts.
# Usage: server/build-sites.sh <sites>
set -euo pipefail
sites=$(realpath -m "$1")
repo=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$sites"
echo "== $(git -C "$repo" log -1 --format='%h %s' | cut -c1-70)"
(cd "$repo" && lake build > "$sites/build-main.log" 2>&1) || { grep -E '^error' "$sites/build-main.log" | head -20; exit 1; }
# (Verso does not empty its output: without this, pages of worlds that are gone would stay online)
rm -rf "$repo/_out/html-multi"
(cd "$repo" && lake exe probgame > /dev/null)
rm -rf "$sites/main.new" && cp -r "$repo/_out/html-multi" "$sites/main.new"
# (the portraits of the worlds' intros, which game.js loads from img/)
cp -r "$repo/ProbGame/img" "$sites/main.new/img"
(cd "$repo" && sha256sum Lean/Rules.lean Lean/World*.lean) | sort -u -k1,1 > "$sites/allowed.txt"
rm -rf "$sites/contexts.new" && mkdir -p "$sites/contexts.new"
for f in "$repo"/Lean/Rules.lean "$repo"/Lean/World*.lean; do cp "$f" "$sites/contexts.new/$(sha256sum "$f" | cut -c1-16).lean"; done
rm -rf "$sites/contexts" && mv "$sites/contexts.new" "$sites/contexts"
if [ -z "${NOSWAP:-}" ]; then
  rm -rf "$sites/main.old"
  if [ -d "$sites/main" ]; then mv "$sites/main" "$sites/main.old"; fi
  mv "$sites/main.new" "$sites/main" && rm -rf "$sites/main.old"
fi
echo "built into $sites"
