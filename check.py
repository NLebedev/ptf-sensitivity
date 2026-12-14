#!/usr/bin/env python3
"""Run under the pinned 'lake env'. This checker makes no network calls."""
from hashlib import sha256
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import shutil
import subprocess

root = Path(__file__).resolve().parent
frozen_sha = '7bdf2589dc16ce832a81f9e59de61e8c277ee51ac38a361705dfd1cd4fecc14b'
manifest_sha = '02880b9f1fd3a01591e667712f05f270748a06cc0dd01e8f6dbfa63dd282e111'
value = '9382566679625894988601727508489965298031/4703721385552194481955471263168955961494'
def check(ok, message):
    if not ok:
        raise SystemExit(message)
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
def file(name):
    return (root / name).read_text(encoding='utf-8')

ap = argparse.ArgumentParser()
ap.add_argument('--receipt', type=Path, help='optional JSON output file')
args = ap.parse_args()
check(digest(root / 'VerifierStatement.lean') == frozen_sha, 'changed verifier statement')
check(digest(root / 'lake-manifest.json') == manifest_sha, 'changed dependency pins')
check(file('lean-toolchain').strip() == 'leanprover/lean4:v4.33.1', 'changed Lean pin')
check(str(Fraction(value)) == value and re.fullmatch(r'[1-9][0-9]{0,39}/[1-9][0-9]{0,39}', value),
      'noncanonical bound')
prior = Fraction(2897974596273751591829527916713147278065, 1210690843697024035061543980228025590093)
from rounding import best
check(Fraction(value) == best()[1] < prior * 5 / 6 < 2 < prior, 'coefficient sanity check failed')
source = file('Submission.lean')
marker1, marker2 = '/- BEGIN FROZEN MODEL -/\n', '/- END FROZEN MODEL -/\n'
check(source.count(marker1) == source.count(marker2) == 1, 'invalid model markers')
prefix, rest = source.split(marker1)
model, proof = rest.split(marker2)
frozen = file('VerifierStatement.lean')
check(model == frozen[frozen.index('namespace OAI'):], 'embedded model mismatch')
imports = re.findall(r'^import (\S+)\s*$', prefix, re.M)
check(imports and all(i.startswith('Mathlib.') for i in imports), 'unexpected import')
check(not re.search(r'^\s*import\s', proof, re.M), 'unexpected import after the frozen model')
controlled = 'import VerifierStatement\n' + prefix + proof
check(source.count('namespace Race') == 1 and value in source[source.index('namespace Race'):],
      'unexpected Race.bound coefficient')

# Exclude this project's object directory. Each build gets its own empty one.
external = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep)
            if p and Path(p).resolve() != (root/'.lake/build/lib/lean').resolve()
            and Path(p).resolve() != root]
check(any((Path(p)/'Mathlib').is_dir() for p in external),
      'No Mathlib path. Fetch the pinned dependencies and run via lake env.')
prefix_dir = Path(subprocess.check_output(['lean','--print-prefix'], text=True, cwd=root).strip()).resolve()
bin_dir = prefix_dir/'bin'
env = os.environ.copy()
env.update(LEAN_NUM_THREADS='1', LEAN_SYSROOT=str(prefix_dir),
           PATH=str(bin_dir)+os.pathsep+env.get('PATH',''))
lean = str(bin_dir/'lean')
replayer = str(bin_dir/'leanchecker')
ver = subprocess.check_output([lean,'--version'], text=True, env=env).strip()
check('version 4.33.1,' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver,
      'unexpected Lean compiler: '+ver)
print(ver, flush=True)
report = {'compiler':ver, 'rational':value, 'sha256':{}, 'runs':{}}
for path in sorted(root.glob('*.lean')):
    report['sha256'][path.name] = digest(path)
report['sha256']['lake-manifest.json'] = manifest_sha
report['sha256']['check.py'] = digest(root / 'check.py')
report['sha256']['rounding.py'] = digest(root / 'rounding.py')
report['sha256']['Controlled.lean (derived)'] = sha256(controlled.encode()).hexdigest()

def command(cmd, reject=False):
    result = subprocess.run(cmd, cwd=wd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    out = result.stdout
    if reject:
        check(result.returncode != 0 and 'type mismatch' in out.lower(),
              'wrong-bound test did not give the expected type mismatch: '+out[:1200])
    else:
        check(result.returncode == 0 and 'warning:' not in out.lower(),
              'failed command '+Path(cmd[0]).name+' '+str(cmd[1:])+'\n'+out[-2400:])
    return out

def build(name, replay=True):
    print('Compiling', name, flush=True)
    out = command([lean, '-j1', '-o', name+'.olean', name+'.lean'])
    record['compiled'].append(name)
    if replay:
        log = command([replayer, '-v', name])
        check(log.strip() == 'replaying '+name, 'unrecognized leanchecker output: '+log[:400])
        print(log.strip(), flush=True)
        record['replayed'].append(name)
    return out

def audit(out, expected, key):
    results = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out))
    check(len(results) == expected == out.count('depends on axioms:'),
          'unexpected axiom report: '+out[-1400:])
    check(all(a == 'propext, Classical.choice, Quot.sound' for a in results.values()),
          'unexpected axiom closure in '+key)
    check(key in results, 'missing endpoint axiom report')
    print(key, 'and', expected-1, 'other closures checked', flush=True)
    record['audits'].update(results)
    return out

for mode in ('controlled','standalone'):
    with TemporaryDirectory(prefix='average-sensitivity-') as temp:
        wd = Path(temp)
        env['LEAN_PATH'] = os.pathsep.join([str(wd), *external])
        record = {'compiled':[], 'replayed':[], 'audits':{}}
        report['runs'][mode] = record
        if mode == 'controlled':
            for name in ['VerifierStatement','Literal','ReviewProof']:
                shutil.copyfile(root/(name+'.lean'), wd/(name+'.lean'))
            build('VerifierStatement')
            build('Literal')
            (wd/'Controlled.lean').write_text(controlled, encoding='utf-8')
            build('Controlled')
            audit(build('ReviewProof'), 2, 'Independent.real_endpoint')
            check('Independent.rational_endpoint' in record['audits'], 'rational proof missing')
            bad = 'import Controlled\nexample : BigOSpeedrun.AverageSensitivity.Bound (1:ℚ) := Race.bound\n'
            (wd/'WrongBound.lean').write_text(bad, encoding='utf-8')
            command([lean,'-j1','WrongBound.lean'], reject=True)
            record['wrong_bound_rejected'] = True
            print('Wrong coefficient rejected by type checking', flush=True)
        else:
            for name in ['Submission','Audit']:
                shutil.copyfile(root/(name+'.lean'), wd/(name+'.lean'))
            build('Submission')
            record['audit_output'] = audit(build('Audit', replay=False),28,'Race.bound')
if args.receipt:
    args.receipt.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')
print('Both source builds and local Lean kernel replays passed.')
