#!/usr/bin/env python3
"""Diagnostic inventory of leanexport JSONL. This is not a type checker."""
import sys, json, hashlib, collections
mode = sys.argv[1] if len(sys.argv)==2 else ""
if mode not in ("reference", "proof") or not __debug__:
    raise SystemExit("Use python3 inventory-export.py {reference|proof} < stream.jsonl")
H = hashlib.sha256()
meta = None
names = [""]
levels, exprs = 1, 0
records = collections.Counter()
kinds = collections.Counter()
seen = {}
unusual = []
ax = []
roots = ["theorem_1_1","one_graph","ordinary_hosts","limit_explicit","arbitrarily_close","same_graph_limits"] if mode=="proof" else ["GoalMain","GoalOne","GoalHosts","GoalLimit","GoalFamily","GoalRatios"]
prefix = "Turaudit.Result."
def register(category, x):
    nm = names[x["name"]]
    assert nm not in seen, ("duplicate",nm)
    assert 0 <= x["type"] < exprs
    if category in ("def","thm","opaque"):
        assert 0 <= x["value"] < exprs
    if x.get("isUnsafe",False) or x.get("safety","safe")!="safe":
        unusual.append(nm)
    if category == "axiom":
        ax.append(nm)
    kinds[category] += 1
    seen[nm] = category
size = 0
for i,line in enumerate(sys.stdin.buffer,1):
    H.update(line)
    size += len(line)
    o=json.loads(line)
    if "ie" in o:
        assert o["ie"]==exprs, ("expression",i)
        exprs += 1
    elif "in" in o:
        k=o["in"]
        assert k==len(names)
        if "str" in o: q=o["str"]; suffix=q["str"]
        else: q=o["num"]; suffix=str(q["i"])
        base=names[q["pre"]]
        names.append((base+"." if base else "")+suffix)
    elif "il" in o:
        assert o["il"]==levels
        levels+=1
    elif "meta" in o:
        assert i==1
        meta=o["meta"]
        assert meta["lean"]["githash"]=="611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
    else:
        [(kind,x)]=o.items()
        records[kind]+=1
        if kind=="inductive":
            for j in ("types","ctors","recs"):
                for t in x[j]:register(j,t)
        else:
            assert kind in ("axiom","quot","def","thm","opaque")
            register(kind,x)
assert meta
print(mode,meta)
print("bytes",size,"SHA-256",H.hexdigest())
print("rows",i,"expressions",exprs,"nonempty names",len(names)-1,"nonzero levels",levels-1)
print("declaration records",sum(records.values()),dict(records))
print("constants with inductive blocks expanded",len(seen),dict(kinds))
print("other safety markers",len(unusual),unusual[:20])
print("axioms",sorted(ax))
assert sorted(ax)==["Classical.choice","Quot.sound","propext"]
assert not unusual
for t in roots:
    assert seen.get(prefix+t)==("thm" if mode=="proof" else "def")
    print(seen[prefix+t],prefix+t)
assert seen.get(prefix+"OrdinaryProblem")=="def"
if mode=="proof":
    assert seen.get("StrongPNT")=="thm"
    for q in ["sorryAx","Lean.trustCompiler","Turaudit.Aux.FKS28","Turaudit.Analytic.SW3"]:
        assert q not in seen,q
    print("Verified names: StrongPNT is present. No sorryAx, Lean.trustCompiler, Turaudit.Aux.FKS28 or Turaudit.Analytic.SW3.")
if mode=="reference":
    aux = sorted(n for n,t in seen.items() if n.startswith("Turaudit.") and t=="thm")
    print("Elaborator-generated helpers in the target namespace:",aux)
    assert aux == sorted([prefix+"OrdinaryProblem._proof_"+str(i) for i in range(1,5)]+["Turaudit.xi._proof_1","Turaudit.den._proof_1"])
print("Diagnostic inventory complete. See separate type checks.")
