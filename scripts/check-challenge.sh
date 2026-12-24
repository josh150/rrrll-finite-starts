#!/bin/sh
# Reproduce Palomar's direct, dependency-only compile of the canonical Challenge.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/PalomarCanonicalLocal" "$work/home" "$work/tmp"
# Use only compiled libraries from packages listed in the manifest, plus Lean core.
# The package directory can point to an existing cache of the same pinned revisions.
lean_prefix=$(lean --print-prefix)
packages=${PALOMAR_DEPENDENCY_ROOT:-.lake/packages}
LEAN_PATH=$(python3 - "$lean_prefix" "$packages" <<'PY'
import json, os, subprocess, sys
from pathlib import Path
prefix, packages = map(Path, sys.argv[1:])
manifest = json.loads(Path('lake-manifest.json').read_text())
paths = [prefix / 'lib' / 'lean']
for package in manifest['packages']:
    checkout = packages / package['name']
    revision = subprocess.check_output(['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip()
    assert revision == package['rev'], f"dependency revision mismatch: {package['name']}"
    path = checkout / '.lake' / 'build' / 'lib' / 'lean'
    if path.is_dir():
        paths.append(path.resolve())
print(os.pathsep.join(map(str, paths)))
PY
)
export LEAN_PATH
LEAN_SRC_PATH=$(python3 - "$lean_prefix" "$packages" <<'PYTHON'
import json, os, sys
from pathlib import Path
prefix, packages = map(Path, sys.argv[1:])
manifest = json.loads(Path('lake-manifest.json').read_text())
paths = [Path.cwd(), prefix / 'src' / 'lean' / 'lake']
paths.extend((packages / package['name']).resolve() for package in manifest['packages'])
print(os.pathsep.join(str(path) for path in paths if path.is_dir()))
PYTHON
)
export LEAN_SRC_PATH
HOME="$work/home" TMPDIR="$work/tmp" lean -o "$work/PalomarCanonicalLocal/Challenge.olean" Challenge.lean > "$work/report.log" 2>&1 || { cat "$work/report.log"; exit 1; }
cat "$work/report.log"
python3 - "$work/report.log" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
assert len(re.findall(r'warning: declaration uses `sorry`', text)) == 10, 'expected exactly ten Challenge placeholders'
assert len(re.findall(r'warning:', text)) == 10, 'unexpected warnings'
assert 'error:' not in text
print('Dependency-only canonical Challenge compiled; ten intentional placeholders')
PY

# Inspect all transitive Lean sources. This project uses the pinned Mathlib closure.
HOME="$work/home" TMPDIR="$work/tmp" lean --src-deps Challenge.lean > "$work/dependencies.txt"
python3 - "$work/dependencies.txt" "$lean_prefix" "$packages" <<'PYTHON'
import json, sys
from pathlib import Path
file, prefix, packages = map(Path, sys.argv[1:])
roots = [prefix.resolve()]
manifest = json.loads(Path('lake-manifest.json').read_text())
roots.extend((packages / package['name']).resolve() for package in manifest['packages'])
deps = [Path(line).resolve() for line in file.read_text().splitlines() if line.strip()]
assert deps, 'no source dependencies reported'
for dep in deps:
    assert any(root in dep.parents for root in roots), f'project-local or untrusted import: {dep}'
print(f'{len(deps)} reported source dependencies belong to the pinned dependency closure or Lean core')
PYTHON

# The Challenge must begin with Model.lean and repeat the proved statements, verbatim.
python3 - <<'PYTHON'
import json, re
from pathlib import Path
challenge, model, growth, lower = (Path(f + '.lean').read_text() for f in
    ('Challenge', 'Model', 'Growth', 'word/WordLower'))
assert challenge.startswith(model.rstrip()), 'Challenge model differs from Model'
names = [n.split('.') for n in json.loads(Path('comparator.json').read_text())['theorem_names']]
def statement(text, name):
    return re.search(r'/-- (?:(?!-/).)*-/\ntheorem ' + name + r' .*? :=(?= by\n|\n)', text, re.S).group(0)
for space, name in names:
    source = growth if space == 'RRRLL' else lower
    assert statement(challenge, name) == statement(source, name), name
print(f'Challenge repeats Model.lean and the {len(names)} proved statements, byte for byte')
PYTHON
