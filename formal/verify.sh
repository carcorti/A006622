#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mods=(Core622 Lower Seven Deficit Five Outside Anchor Audit)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp tool "$build/lean-toolchain"
cp "${mods[@]/%/.lean}" "$build/"
cd "$build"
export LEAN_PATH="$PWD"
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.36.0,'* && $version == *'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'* ]]
checker="$(lean --print-prefix)/bin/leanchecker"
sha256sum lean-toolchain *.lean
ulimit -s 65536
for m in "${mods[@]}"; do
  echo "Build $m"
  lean -s 65536 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
done
test "$(wc -l < Audit.log)" -eq 24
for th in mem_pick cap_iff lower12 lower13 lower14 lower15 lower16 repeated distinctFive obstruction deficitCut shape five_count positive six_empty small unique allowance incidence square rectangle floorSeven collisions anchor; do
  allowed='[propext, Classical.choice, Quot.sound]'
  case "$th" in repeated|distinctFive|five_count|positive|six_empty) allowed='[propext]' ;; esac
  grep -Fxq "'A006622.$th' depends on axioms: $allowed" Audit.log
done
echo 'PASS clean build and 24 axiom audits'
for m in "${mods[@]}"; do "$checker" -v "$m"; done
echo 'PASS sequential kernel replay'
if [[ ${1:-} == --fresh ]]; then
  "$checker" --fresh -v Audit
  echo 'PASS fresh kernel replay including imports'
fi
