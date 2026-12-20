"""Rebuild the proof from source. Run with Python 3.10+ and Lean from lean-toolchain."""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = 'c5ea00351c28e24afc9f0f84379aa41082b1188f'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def run(*cmd, capture=False, negative=False):
    p = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE if capture else None,
                       stderr=subprocess.STDOUT if capture else None, check=False)
    if negative:
        if p.returncode == 0 or 'error: linarith failed' not in p.stdout:
            raise RuntimeError('The negative control did not fail as expected.\n' + p.stdout)
    elif p.returncode:
        if capture:
            print(p.stdout, file=sys.stderr)
        raise SystemExit(p.returncode)
    return p.stdout


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def main():
    ver = run('lake', 'env', 'lean', '--version', capture=True).strip()
    print(ver, flush=True)
    require('version 4.30.0,' in ver or 'version 4.30.0 ' in ver, 'Unexpected Lean version')
    manifest = ROOT / 'lake-manifest.json'
    locked = manifest.read_bytes()
    packages = json.loads(locked)['packages']
    require(all(p['type'] == 'git' and re.fullmatch('[a-f0-9]{40}', p['rev'])
                for p in packages), 'Expected only pinned Git packages')
    sources = {}
    imports = set()
    declarations = set()
    for path in sorted((ROOT / 'Compatibility').glob('*.lean')):
        src = path.read_text(encoding='utf-8')
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b', src),
                'Unexpected proof bypass in ' + path.name)
        sources[path.stem] = re.findall(r'^import Compatibility\.(\w+)$', src, re.M)
        imports.update(re.findall(r'^import (Mathlib\.[\w.]+)$', src, re.M))
        ns = re.search(r'^namespace (\S+)$', src, re.M)[1]
        declarations.update(ns + '.' + n for n in re.findall(
            r'^(?:theorem|lemma|def) ([\w.]+)', src, re.M))
    run('lake', 'exe', 'cache', 'get', *sorted(imports))
    require(manifest.read_bytes() == locked, 'Lake lock file changed')
    for p in packages:
        got = run('git', '-C', '.lake/packages/' + p['name'], 'rev-parse', 'HEAD',
                  capture=True).strip()
        require(got == p['rev'], 'Unexpected dependency revision: ' + p['name'])
    require(any(p['name'] == 'mathlib' and p['rev'] == PIN for p in packages), 'Mathlib pin')
    print('MATHLIB', PIN, flush=True)

    out = ROOT / '.lake/build/lib/lean/Compatibility'
    out.mkdir(parents=True, exist_ok=True)
    completed = set()
    visiting = set()

    def build(name):
        if name in completed:
            return
        require(name not in visiting, 'Import cycle')
        visiting.add(name)
        for dep in sources[name]:
            build(dep)
        print('Checking', name, flush=True)
        run('lake', 'env', 'lean', '-DwarningAsError=true', '-o', str(out / (name + '.olean')),
            'Compatibility/' + name + '.lean')
        visiting.remove(name)
        completed.add(name)

    build('LatticeFejer')
    require(completed == set(sources), 'Unreachable proof modules')
    report = run('lake', 'env', 'lean', '-DwarningAsError=true', 'Check.lean', capture=True)
    print(report, flush=True)
    matches = re.findall(r"'(LEMA\.LL\.\w+(?:\.\w+)*)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report)
    require({n for n, _ in matches} == declarations and len(matches) == len(declarations),
            'Incomplete or duplicate audit')
    for name, entries in matches:
        used = {s.strip() for s in entries.split(',') if s.strip()}
        require(used <= ALLOWED, f'{name}: unexpected axioms {used - ALLOWED}')
    print('AUDIT_OK', len(completed), len(matches), flush=True)

    # In squareBound the data (a,u,v,w)=(1,1,1,4) rule out coefficient 1.
    src = (ROOT / 'Compatibility/LatticeMoment.lean').read_text(encoding='utf-8')
    require(src.count('≤ 8*a^2*(u^2+v^2)') == 1, 'Expected one target for the negative test')
    with tempfile.TemporaryDirectory() as tmp:
        broken = Path(tmp) / 'False.lean'
        broken.write_text(src.replace('≤ 8*a^2*(u^2+v^2)', '≤ 1*a^2*(u^2+v^2)'), encoding='utf-8')
        result = run('lake', 'env', 'lean', str(broken), capture=True, negative=True)
        print(next(l for l in result.splitlines() if 'error: linarith failed' in l))
    print('NEGATIVE_CONTROL_OK')


if __name__ == '__main__':
    main()
