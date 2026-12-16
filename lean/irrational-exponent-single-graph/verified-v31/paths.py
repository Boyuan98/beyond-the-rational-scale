#!/usr/bin/env python3
"""Summarise transitive references in Lean terms. Not a type checker."""
import json
from pathlib import Path
from collections import deque
import sys
pr=Path(__file__).resolve().parent
data=Path(sys.argv[1])
out=Path(sys.argv[2])
d={r['name']:r for r in map(json.loads,data.open())}
N={r['name']:r for r in json.loads((pr/'declarations.json').read_text())['declarations']}
main='Turaudit.Result.theorem_1_1'
targets=[main,'Turaudit.Result.one_graph','Turaudit.Result.limit_explicit']
targets.extend(['Turaudit.Result.ordinary_hosts','Turaudit.Result.arbitrarily_close'])
markers=[
    'StrongPNT','Aux.ordinary','Aux.automatic_degree','Aux.choose_power','Aux.close_loss',
    'LabBuilder.laboratory_power','Box.trace_code','Level.abundant','Separation.choose',
    'Projective.rigidity','RichLine.reads','Projective.sample','Projective.comparison',
    'Readout.arithmetic','Catalog.rejected','Catalog.applies','Plant.host','ForestFill.host',
    'Certificate.read','Mass.Law.draw','Mass.Law.upper_two','Glue.clean',
    'Mass.eventually_law','Small.impossible','Cubic.moment','CycleGroup.impossible',
    'Pairing.impossible','Pairing.critical_prune']
report=['# Project proof dependencies','',
    'Direct references are read from stored constant types and bodies, including generated auxiliary terms.',
    'A path is one shortest chain of references. This is a dependency index, not a second type checker.',
    'Edges stop at the first declaration outside Audit. The export used for kernel checking does not stop there.','']
for root in targets:
    assert root in d,root
    prev={root:None};todo=deque([root])
    while todo:
        n=todo.popleft()
        if n in d:
            for x in d[n]['dependencies']:
                if x not in prev:prev[x]=n;todo.append(x)
    def path(x):
        r=[]
        while x:r.append(x);x=prev[x]
        return list(reversed(r))
    own=prev.keys() & N.keys()
    modules={d[n]['module'] for n in prev.keys() & d.keys()}
    missing={'Audit.'+e['file'] for e in N.values()}-modules
    print(root, 'modules',len(modules),'named inventory entries',len(own),'project constants incl. generated',len(prev.keys()&d.keys()),'StrongPNT', 'StrongPNT' in prev)
    report.extend(['## '+root,'',str(len(modules))+' Audit modules, '+str(len(own))+' entries in the named inventory, '+str(len(prev.keys()&d.keys()))+' Audit constants including generated terms.','',
        'Modules outside this root’s closure: '+', '.join(sorted(missing))+'.',''])
    assert 'Turaudit.Aux.FKS28' not in prev and 'Turaudit.Analytic.SW3' not in prev
    assert ('StrongPNT' in prev)==(root!='Turaudit.Result.limit_explicit')
    if root!=main:continue
    for x in markers:
        q=x if x=='StrongPNT' else 'Turaudit.'+x
        assert q in prev,q
        report.extend(['### '+x,'',' → '.join(i.removeprefix("Turaudit.") for i in path(q)),''])
    assert 'Turaudit.Mass.cleaning' not in prev
    assert 'Turaudit.Aux.ordinary_of_FKS' not in prev
    assert 'Turaudit.Analytic.uniform' not in prev
    (out/'MainDeclarations.tsv').write_text('declaration\tfile\tline\tkind\n'+''.join(n+'\tAudit/'+N[n]['file']+'.lean\t'+str(N[n]['line'])+'\t'+N[n]['kind']+'\n' for n in sorted(own)))
    h={n:d[n] for n in sorted(prev.keys() & d.keys())}
    (out/'MainEdges.jsonl').write_text(''.join(json.dumps(v,ensure_ascii=False,separators=(',',':'))+'\n' for v in h.values()))
(out/'ProofPaths.md').write_text('\n'.join(report)+'\n')
print('Reference paths checked, including the two single-graph directions and critical pairing.')
