#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
import json, os, subprocess
p=Path('lake-manifest.json')
assert sha256(p.read_bytes()).hexdigest()=='ac5bee2c5a909e4208c9fac00bdba1a8389ab98db2ebd475a6adcc0dbbef3897'
data=json.loads(p.read_text())
assert len(data['packages'])==10
for line in data['packages']:
    assert line['type']=='git'
    name=line['name']
    d=Path(data['packagesDir'])/name
    def git(*args):
        return subprocess.check_output(['git','-C',str(d),*args],text=True,env={**os.environ,'GIT_OPTIONAL_LOCKS':'0'}).strip()
    rev=git('rev-parse','HEAD')
    assert rev==line['rev'],(name,rev,line['rev'])
    assert not git('status','--porcelain','--untracked-files=no'),(name,'tracked file changed')
    print(name,rev)
print('All ten dependency revisions and tracked trees match the lock file.')
