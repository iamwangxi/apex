#!/usr/bin/env python3
"""Exercise the real verifier entry point in disposable source-only copies."""
import json, os
from pathlib import Path
import shutil, subprocess, sys, tempfile
sys.dont_write_bytecode = True
from lean_scan import check_source

NEGATIVES = [
    ('interpolated-s', 'def verifierNegative := s!"{(by sorry : Nat)}"\n', 'forbidden Lean token sorry'),
    ('interpolated-m', 'def verifierNegative := m!"{(by sorry : Nat)}"\n', 'forbidden Lean token sorry'),
    ('interpolated-f', 'def verifierNegative := f!"{(by sorry : Nat)}"\n', 'forbidden Lean token sorry'),
    ('nested-interpolation', 'def verifierNegative := s!"{s!"{(by sorry : Nat)}"}"\n', 'forbidden Lean token sorry'),
    ('interpolation-after-comment', 'def verifierNegative := s! /- gap -/\n"{(by sorry : Nat)}"\n', 'forbidden Lean token sorry'),
    ('quoted-kernel-option', 'set_option debug.«skipKernelTC» true\n', 'kernel-check override'),
    ('quoted-debug-prefix', 'set_option «debug».«skipKernelTC» true\n', 'kernel-check override'),
    ('any-debug-option', 'set_option debug.trace false\n', 'kernel-check override'),
    ('trust-level', 'set_option «trustLevel» 1\n', 'kernel-check override'),
]
# Conservatively inspect braces even in ordinary, unprefixed string data.
NEGATIVES += [
    ("literal-braced-forbidden", 'def verifierNegative := "{ by sorry }"\n', "forbidden Lean token sorry"),
    ("literal-braced-before-unmatched", 'def verifierNegative := "{ by sorry } {"\n', "forbidden Lean token sorry"),
]
for macro in ["throwError", "dbg_trace", "logInfo"]:
    for suffix,term,expected in [
        ("kernel", "(set_option debug.«skipKernelTC» true in (0 : Nat))", "kernel-check override"),
        ("proof-hole", "(by sorry : Nat)", "forbidden Lean token sorry"),
    ]:
        for commented in [False,True]:
            gap = "    /- intervening comment -/\n" if commented else ""
            body = "  "+macro+"\n"+gap+'    "{'+term+'}"\n'
            source = "import Lean\nopen Lean\ndef auditNegative : CoreM Unit :=\n"+body
            name = "multiline-"+macro+"-"+suffix+("-comment" if commented else "")
            NEGATIVES.append((name,source,expected))
CONTROLS = [
    '-- by sorry\ndef x := 1\n',
    '/- outer /- by sorry -/ comment -/\ndef x := 1\n',
    'def x := "by sorry; set_option debug.skipKernelTC true"\n',
    'def x := "{ by decide }"\n',
    'def x := s!"literal \\{by sorry}; {1 + 2}"\n',
    'def x := s!"{(fun _ => 2) \'}\'}"\n',
    'def x := s!"{s!"safe {1}"}"\n',
    'set_option pp.universes true\ndef x := 1\n',
]

CONTROLS += ['def x := "{unmatched"\n', 'def x := "{ safe }"\n', 'def x := r#"{safe}"#\n']

def copy_sources(root,target):
    for directory,dirs,files in os.walk(root,followlinks=False):
        dirs[:]=sorted(d for d in dirs if d not in {'.lake','.git','.agents','.codex','.aws','__pycache__'}
                      and Path(directory)/d != root/'verification/results'
                      and not (Path(directory)/d).is_symlink())
        for name in sorted(files):
            p=Path(directory)/name
            if p.is_symlink() or name.startswith('.env'):continue
            q=target/p.relative_to(root);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)

def run(root):
    results=root/'verification/results';results.mkdir(parents=True,exist_ok=True)
    for source in CONTROLS:check_source(source,'benign control')
    records=[]
    env=os.environ.copy();env['PYTHONDONTWRITEBYTECODE']='1'
    for name,source,expected in NEGATIVES:
        with tempfile.TemporaryDirectory(prefix='negative-',dir=results) as directory:
            target=Path(directory);copy_sources(root,target)
            (target/'Topo/VerifierNegative.lean').write_text('import Mathlib\n'+source)
            proc=subprocess.run([sys.executable,str(target/'verification/verify.py')],cwd=target,env=env,
                                text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            summary=json.loads((target/'verification/results/summary.json').read_text())
            if proc.returncode==0 or summary['status']!='FAIL' or expected not in summary.get('error',''):
                raise RuntimeError('Negative verifier regression failed: '+name)
            if 'lake_build' in summary['checks']:
                raise RuntimeError('Forbidden fixture reached the build step: '+name)
            records.append({'case':name,'verifier_exit_code':proc.returncode,'verifier_status':'FAIL',
                            'expected_rejection':expected,'rejected_before_build':True})
    record={'status':'PASS','entry_point':'verification/verify.py','negative_cases':records,
            'benign_controls_passed':len(CONTROLS),'disposable_source_copies':True}
    (results/'negative-regressions.json').write_text(json.dumps(record,indent=2)+'\n')
    print('PASS: '+str(len(records))+' real-verifier negative regressions and '+str(len(CONTROLS))+' lexical controls.')
    return record

if __name__=='__main__':
    run(Path(__file__).resolve().parents[1])
