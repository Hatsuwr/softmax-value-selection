from pathlib import Path
import hashlib
base=Path(__file__).resolve().parent
lines=(base/'RELEASE_SHA256SUMS').read_text(encoding='utf8').splitlines()
seen=set()
for line in lines:
    digest,name=line.split('  ',1)
    p=(base/name).resolve()
    if base not in p.parents or p in seen or hashlib.sha256(p.read_bytes()).hexdigest()!=digest:
        raise SystemExit('Invalid or changed file: '+name)
    seen.add(p)
if not seen:raise SystemExit('Empty inventory')
print('Verified',len(seen),'files.')
