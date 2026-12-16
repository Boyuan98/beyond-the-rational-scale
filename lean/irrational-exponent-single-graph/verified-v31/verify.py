#!/usr/bin/env python3
from pathlib import Path
import json, re, sys, collections, hashlib
root = Path(sys.argv[1])
entries=json.loads(Path('declarations.json').read_text())['declarations']
expected=[e['name'] for e in entries]
log=(root/'axioms.log').read_text()
build=(root/'build.log').read_text()
assert 'Build completed successfully' in build
for path,data in [('axioms',log),('build',build)]:
    assert not re.search(r'(?:warning|error):|sorryAx|admitAx',data),(path,'diagnostic')
rx=r"^'([^'\n]*(?:'[^\n]*)?)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
events=re.findall(rx,log,re.M)
assert [name for name,_ in events] == expected, (len(events),len(expected),set(expected)-set(n for n,_ in events))
cnt=collections.Counter()
for n,a in events:
    names=sorted(x.strip() for x in a.split(',') if x.strip())
    assert set(names) <= {'propext','Classical.choice','Quot.sound'},(n,names)
    cnt[','.join(names) if names else '(none)']+=1
print('Total modules:',len({x['file'] for x in entries}))
print('Audited source declarations:',len(entries))
print('Kinds:',dict(collections.Counter(e['kind'] for e in entries)))
print('Axiom dependencies:',dict(cnt))
print('All requested axiom reports present, no extra axioms or diagnostics.')
explicit=(root/'explicit.log').read_text()
assert not re.search(r'(?:warning|error):|sorryAx|admitAx',explicit)
for item in ['limit_explicit','Turaudit.Result.limit_explicit','Turaudit.Result.single','Turaudit.Result.weak','Turaudit.Result.irrational_limit','Turaudit.Result.no_rational','Turaudit.Result.family_limit','Turaudit.Projective.rigidity','Turaudit.Result.all']:
    assert "'"+item+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in explicit,item
sharp=(root/'sharp.log').read_text()
assert not re.search(r'(?:warning|error):|sorryAx|admitAx',sharp)
required=['StrongPNT','Turaudit.Aux.ordinary','Turaudit.Result.paper','Turaudit.Result.sharp','Turaudit.Result.theorem_1_1','Turaudit.Result.one_graph','independent_statement']
for item in required:
    assert "'"+item+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in sharp,item
hosts=(root/'hosts.log').read_text()
assert not re.search(r'(?:warning|error):|sorryAx|admitAx',hosts)
for item in ['ordinary_hosts','attained','alpha_limit','arbitrarily_close']:
    assert "'Turaudit.Result."+item+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in hosts,item
assert "'Turaudit.Result.copy_iff' does not depend on any axioms" in hosts
print('The arbitrary-host formulation, witness at every order and proximity to 3/2 have been checked.')
print('Both the explicit limit and the full two-sided theorem have been checked without analytic hypotheses.')
print('Checked in SharpCheck.lean:',*required)
for f in ['Audit.lean','AuditChecks.lean','declarations.json','lake-manifest.json']:
    print(hashlib.sha256(Path(f).read_bytes()).hexdigest(),f)
