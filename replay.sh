#!/bin/sh
# Build the proofs, then check axioms, sources, the kernel and the definitions. The build comes first;
# the checks after it run side by side.
set -eu
cd "$(dirname "$0")"
lake build Challenge Solution Examples
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
modules=$(for f in blank/*.lean window/*.lean word/*.lean Model.lean Bridge.lean Growth.lean Solution.lean Examples.lean; do basename "$f" .lean; done)
lake env lean Solution.lean > "$work/axioms.txt" 2>&1 & p1=$!
lake env lean scripts/Trace.lean > "$work/lean.txt" 2>&1 & p2=$!
python3 scripts/simulate.py --trace > "$work/python.txt" 2>&1 & p3=$!
echo $modules | xargs -n 7 | xargs -P 4 -I{} sh -c 'lake env leanchecker {} && for m in {}; do echo "$m"; done' > "$work/kernel.txt" 2>&1 & p4=$!
fail=0
wait $p1 || { cat "$work/axioms.txt"; fail=1; }
wait $p2 || { cat "$work/lean.txt"; fail=1; }
wait $p3 || { cat "$work/python.txt"; fail=1; }
wait $p4 || { cat "$work/kernel.txt"; fail=1; }
[ $fail = 0 ] || exit 1
cat "$work/axioms.txt"
for m in $modules; do grep -qx "$m" "$work/kernel.txt" || { echo "no kernel recheck of $m"; exit 1; }; done
echo "leanchecker replayed all $(echo $modules | wc -w | tr -d ' ') proof modules"
cmp "$work/lean.txt" "$work/python.txt"
echo "Lean and Python agree on $(wc -l < "$work/lean.txt" | tr -d ' ') lines (four starts, 300 moves each)"
python3 - "$work/axioms.txt" <<'P'
import json, re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
expected = set(json.loads(Path('comparator.json').read_text())['theorem_names'])
reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
assert {name for name, _ in reports} == expected and len(reports) == len(expected)
for name, axioms in reports:
    assert {a.strip() for a in axioms.split(',') if a.strip()} <= {'propext', 'Classical.choice', 'Quot.sound'}, name
files = [p for d in ('blank', 'window', 'word') for p in sorted(Path(d).glob('*.lean'))]
files += map(Path, ['Model.lean', 'Bridge.lean', 'Growth.lean', 'Solution.lean', 'Examples.lean'])
for path in files:
    code = re.sub(r'/-.*?-/|--[^\n]*', '', path.read_text(), flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b', code), path
print(f'All {len(expected)} axiom reports and {len(files)} proof sources passed')
P
