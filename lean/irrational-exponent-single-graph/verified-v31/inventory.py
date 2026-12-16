#!/usr/bin/env python3
"""Enumerate public declarations of this project, build the root and audit input files."""
import collections, json, pathlib, re, sys
root = pathlib.Path(__file__).resolve().parent
entries=[]; files=[]; mods=set(); imports={}
vendor=sorted((root/'PrimeNumberTheoremAnd').rglob('*.lean'))
assert len(vendor)==14
for source in vendor:
    s=source.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac|macro|elab)\b',s),source
    name=str(source.relative_to(root).with_suffix('')).replace('/','.')
    deps=re.findall(r'^(?:public )?import ([^\s]+)',s,re.M)
    imports[name]=deps
    mods.update(x for x in deps if x.startswith('Mathlib.'))
print(len(vendor),'upstream PNT modules, separate from the Audit declaration counts')
for source in sorted((root/'Audit').glob('*.lean')):
    name=source.stem
    files.append(name)
    ns=''
    s=source.read_text()
    forbidden=re.findall(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac|macro|elab)\b',s)
    if forbidden: raise ValueError((name,forbidden))
    deps=re.findall(r'^public import ((?:Mathlib|Audit|PrimeNumberTheoremAnd)\.[^\s]+)',s,re.M)
    mods.update(x for x in deps if x.startswith('Mathlib.'))
    imports[name]=deps
    for i,line in enumerate(s.splitlines(),start=1):
        if line.startswith('namespace '): ns=line.split()[1]
        m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive) +([^\s:(\[{]+)',line)
        if line.startswith('instance '):
            named=re.match(r'^instance +([A-Za-z_][A-Za-z_0-9]*) +',line)
            x=named.group(1) if named else {'Wire':'instFintypeFrame',
              'CatalogForms':'instFintypeScript','CatalogList':'instFintypeFailing'}[name]
            entries.append(dict(file=name,line=i,kind='instance',name=ns+'.'+x))
        if m:
            assert ns.startswith('Turaudit'), (ns,line)
            kind,x=m.groups()
            entries.append(dict(file=name,line=i,kind=kind,name=ns+'.'+x))
assert len(set(x['name'] for x in entries))==len(entries)
def put(file, data):
    dest=root/file
    if '--check' in sys.argv:
        assert dest.read_text()==data, file
    else:
        dest.write_text(data)
put('Audit.lean','module\n\n'+''.join('public import Audit.'+x+'\n' for x in files))
put('AuditChecks.lean','import Audit\n\nset_option format.width 104\nset_option pp.proofs false\n\n'+
    ''.join('-- '+x['file']+'.lean:'+str(x['line'])+'\n#check @'+x['name']+'\n#print axioms '+x['name']+'\n' for x in entries))
put('cache-modules.txt','\n'.join(sorted(mods))+'\n')
put('declarations.json',json.dumps(dict(imports=imports, declarations=entries),ensure_ascii=False,indent=2)+'\n')
print(len(files),'modules,',len(entries),'checked names,',dict(collections.Counter(e['kind'] for e in entries)))
print('No source occurrences of forbidden proof shortcuts')
