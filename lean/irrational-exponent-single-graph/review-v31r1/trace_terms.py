#!/usr/bin/env python3
"""Read Lean 4 export 3.1.0 directly. No Lean import, compiler or parser.

Usage: python3 trace_terms.py /unpacked/certificate-directory
Requires Python >= 3.10 and zstd. This is a structural check, not a kernel.
Read-only. No use of network, build cache, native project code or proof scripts.
"""
from array import array
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json, subprocess, sys
def require(t,msg):
    if not t:raise ValueError(msg)
if not __debug__ or len(sys.argv)!=2:sys.exit(__doc__)
dir=Path(sys.argv[1]).resolve()
src=dir/'Irrational-Turan-Lean4-Verified-v31-source.zip'
export=dir/'certificate.jsonl.zst'
require(sha256(src.read_bytes()).hexdigest()=='d5b5f8582cf2be1e07b291af7d5a50db95519e3ad0e24b5d4dc549405031d3a5','source checksum')
base='Irrational-Turan-Lean4-Verified-v31/'
with ZipFile(src) as z:
    edges={v['name']:set(v['dependencies']) for v in map(json.loads,z.read(base+'MainEdges.jsonl').splitlines())}
    inv={a['name']:a for a in json.loads(z.read(base+'declarations.json'))['declarations']}
require(len(edges)==8583 and len(inv)==5536,'index')
print('Selected index records',len(edges),'with',sum(map(len,edges.values())),'direct references.',flush=True)

# Three integer arrays and one byte per expression. Offset every expression
# by one. A strictly negative child denotes a Lean name, zero denotes none.
u=array('i',[0]); v=array('i',[0]); w=array('i',[0]); tag=bytearray([0])
names=[''];decl={};counts=Counter();digest=sha256()
def add_expr(o):
    idx=o['ie']+1
    assert idx==len(u)
    x=y=z=b=0
    if 'app' in o:
        d=o['app'];x=d['fn']+1;y=d['arg']+1
    elif 'const' in o:
        x=-o['const']['name']
    elif 'lam' in o:
        d=o['lam'];x=d['body']+1;z=d['type']+1
    elif 'forallE' in o:
        d=o['forallE'];x=d['body']+1;z=d['type']+1;b=1
    elif 'letE' in o:
        d=o['letE'];x=d['body']+1;y=d['value']+1;z=d['type']+1
    elif 'proj' in o:
        d=o['proj'];x=d['struct']+1;z=-d['typeName']
    else:
        assert len(o)==2 and ('bvar' in o or 'natVal' in o or 'strVal' in o or 'sort' in o),o
    assert -len(names)<x<idx and 0<=y<idx and -len(names)<z<idx
    u.append(x);v.append(y);w.append(z);tag.append(b)
def register(kind,o):
    nm=names[o['name']]
    assert nm not in decl,nm
    assert o.get('safety','safe')=='safe' and not o.get('isUnsafe',False)
    add=[]
    if kind=='types':add=[names[n] for n in o['ctors']]
    if kind=='ctors':add=[nm]
    if kind=='recs':add=[names[n] for n in o['all']]
    t=o['type']+1
    b=o.get('value',-1)+1
    assert 0<t<len(u) and 0<=b<len(u)
    assert bool(b)==(kind in ('def','thm','opaque'))
    decl[nm]=(kind,t,b,add)
    counts[kind]+=1
with subprocess.Popen(['zstd','-dc',str(export)],stdout=subprocess.PIPE) as proc:
    for k,line in enumerate(proc.stdout,1):
        digest.update(line)
        ob=json.loads(line)
        if 'ie' in ob:add_expr(ob)
        elif 'in' in ob:
            assert ob['in']==len(names)
            if 'str' in ob:d=ob['str'];last=d['str']
            else:d=ob['num'];last=str(d['i'])
            pred=names[d['pre']]
            names.append((pred+'.' if pred else '')+last)
        elif 'il' in ob:pass
        elif 'meta' in ob:
            assert k==1 and ob['meta']['format']['version']=='3.1.0'
            print('Lean',ob['meta']['lean'],flush=True)
        else:
            [(kind,ds)]=ob.items()
            if kind=='inductive':
                for j in ('types','ctors','recs'):
                    for row in ds[j]:register(j,row)
            else:
                assert kind in ('def','thm','opaque','axiom','quot')
                register(kind,ds)
    assert proc.wait()==0
require(digest.hexdigest()=='a1f7bc33c7a8e254eb1885418d21833e3852e5ff4198909346e44fff56104f77','proof digest')
print('Raw export SHA-256',digest.hexdigest(),flush=True)
print('Rows',k,'expressions',len(u)-1,'declarations',len(decl),'theorems',counts['thm'],flush=True)
require(k==15092403 and len(u)-1==14411934 and len(decl)==93067,'inventory')
require({n for n,d in decl.items() if d[0]=='axiom'}=={'propext','Classical.choice','Quot.sound'},'axiom list')
require(not (edges.keys()-decl.keys()),'unknown entries')
def refs(start,terms=False):
    """Union constants over the expression DAG, optionally skipping type positions."""
    if not start:return set()
    pending=[start];seen=set();out=set()
    while pending:
        j=pending.pop()
        if j<0:
            out.add(names[-j]);continue
        if j in seen:continue
        seen.add(j)
        if terms and tag[j]:continue
        if u[j]:pending.append(u[j])
        if v[j]:pending.append(v[j])
        if not terms and w[j]:pending.append(w[j])
    return out
def isthm(n):return decl[n][0]=='thm'
def name(n):return n if n=='StrongPNT' else 'Turaudit.'+n
def compact(n):return n.removeprefix('Turaudit.')
graph={}
diff=[]
for nm in sorted(edges):
    kind,t,b,add=decl[nm]
    typ=refs(t)
    body=refs(b)
    obs=typ|body|set(add)
    if obs!=edges[nm]:
        diff.append((nm,sorted(obs-edges[nm])[:4],sorted(edges[nm]-obs)[:4]))
    if kind=='thm':
        # Reject edges accounted for just by the theorem type. Also skip
        # lambda/let annotations and all forallE nodes within proof values.
        terms=refs(b,terms=True)-typ
        graph[nm]=sorted(i for i in terms if isthm(i))
if diff:print('Index differences (name, only in export, only in project)',len(diff),diff[:6],flush=True)
require(not diff,'index and export differ')
print('Every project dependency set matches the raw stream, including generated declarations.')
print('Theorem paths below use only thm.value, never the declaration type.')
print('Skipped forallE, lambda/let type annotations and projection type names.')
print('Every child theorem is also absent from its parent statement type.')
root=name('Result.theorem_1_1')
def bfs(adjacency):
    q=deque([root]);prev={root:None}
    while q:
        a=q.popleft()
        for nxt in adjacency.get(a,()):
            if nxt not in prev:prev[nxt]=a;q.append(nxt)
    return prev
allprev=bfs(edges)
require(set(edges)<=allprev.keys(),'unreachable records')
prev=bfs(graph)
print('Reachable through theorem values under this stricter rule:',len(prev.keys()&edges.keys()),'project theorems.')
def path(n):
    trace=[]
    while n is not None:trace.append(n);n=prev[n]
    return list(reversed(trace))
def display(n):
    nm=name(n)
    if nm not in prev:print('UNREACHED',n);return False
    chain=path(nm)
    print('['+str(len(chain)-1)+']',' -> '.join(map(compact,chain)))
    return True
tests=['Catalog.rejected','Catalog.applies','ForestFill.host','Plant.host','Certificate.read',
       'Mass.eventually_law','Small.impossible','CycleGroup.impossible','Cubic.moment',
       'Pairing.critical_prune','Pairing.use_moment','Pairing.moment_weight','Pairing.completion',
       'Boundary.four_positions','Pairing.local_count','Glue.clean','Mass.Law.draw','Mass.Law.upper_two',
       'Wire.after_two','Separation.choose','Level.abundant','Projective.rigidity',
       'LabBuilder.laboratory_power','Box.trace_code','Aux.automatic_degree','Aux.choose_power',
       'Aux.close_loss','StrongPNT']
tests+=['Steps.levels','Steps.classify','Steps.Whole.slice','Steps.Uniform.restrict','Steps.inject_link',
        'Steps.raw_card','Steps.baseline','Steps.weight','Steps.paired','Steps.guarded','Steps.survey',
        'Steps.impossible','Pick.output','Pick.palette','Switch.gate_product','Switch.inactive_value',
        'Plant.Distinct.payload_inj','Plant.copy','Certificate.fresh','Certificate.third','Certificate.incident',
        'Rect.uniform','Rect.small_set','Pairing.diagonal_limit','Pairing.critical_saving','Pairing.paired_walk',
        'Pairing.pruned_pairs','High.vanishes','Rich.concentrate','High.distinct_of_paint','Steps.leveled','Pairing.control']
ok=[display(n) for n in tests]
for a in ('Mass.cleaning','Aux.ordinary_of_FKS','Analytic.uniform','Aux.FKS28','Analytic.SW3'):
    assert name(a) not in allprev,a
print('Main closure omits Mass.cleaning, Aux.ordinary_of_FKS, Analytic.uniform, Aux.FKS28 and Analytic.SW3.')
for n in ('Colour.pairs','Colour.interval_weight','Switch.one_active'):
    assert name(n) in inv and name(n) not in allprev
    print(n,'is present in the project, outside the main dependency closure.')
print('Paths found',sum(ok),'of',len(ok))
require(all(ok),'a target path was not located')
print('PASS structural cross-check. Paths show occurrences in checked proof terms, not logical indispensability.')
