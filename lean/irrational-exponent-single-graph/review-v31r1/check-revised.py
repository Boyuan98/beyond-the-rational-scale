#!/usr/bin/env python3
"""Match batches of quoted Lean declarations against the actual project.
This cross-checks quotations only. The build and the kernel replays are independent.
"""
from pathlib import Path
import re, json, unicodedata, sys
if len(sys.argv)!=2 or not __debug__: sys.exit("Usage: python3 check-revised.py /path/to/main-source-directory")
root=Path(sys.argv[1]).resolve()
def clean(s):
    return re.sub(r"\s+","",unicodedata.normalize("NFC",s))
project={p.stem:clean(p.read_text()) for p in sorted((root/"Audit").glob("*.lean"))}
doc=(Path(__file__).resolve().parent/"Review-zh-v31r1.typ").read_text()
pages=doc.split("#pagebreak()")
assert len(pages)==49
total=0
for n,page in enumerate(pages,1):
    for line in page.splitlines():
        if not line.startswith('#code("'):
            continue
        block=json.loads(line[6:-1])
        if not re.match(r'^(theorem |def |lemma |(?:noncomputable )?(?:abbrev|class|structure) |instance |@\[)',block):
            continue
        for item in block.split("\n\n"):
            parts=clean(item)
            matches=[m for m,b in project.items() if parts in b]
            assert parts and matches,(n,item)
            print("Page",n,",".join(matches)," ".join(item.split()[:2]))
            total+=1
print("Matched",total,"blocks of quoted Lean declarations after whitespace and NFC normalization.")
assert total==34 and __debug__
