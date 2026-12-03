"""Independent group-order check on the whole vertex/list incidence graph (nauty/Traces)."""
from pathlib import Path
import runpy, re, subprocess

here=Path(__file__).resolve().parent
witness=here/'width_four_blockers.py'
if not witness.exists(): witness=here/'deliver/weighted-adjunction-sharpness/checks/width_four_blockers.py'
make=runpy.run_path(str(witness))['lists']
for d in (2,3,4):
    n=18+d
    edges=sorted(make(d)); order=n+len(edges)
    neighbors=[[] for _ in range(n)]
    for i,edge in enumerate(edges,n):
        for v in range(n):
            if edge & (1<<v): neighbors[v].append(i)
    lines=['At',f'n={order} g']
    lines.extend(f'{v}: '+ ' '.join(map(str,nbr))+';' for v,nbr in enumerate(neighbors))
    lines.extend(['.',f'f=[0:{n-1}|{n}:{order-1}]','x','q'])
    rr=subprocess.run(['dreadnaut'],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
    hit=re.search(r'grpsize=([^;\s]+)',rr.stdout)
    if hit is None: raise RuntimeError(rr.stdout[-1500:]+rr.stderr)
    assert hit.group(1)=='2', (d,hit.group(1))
    print(d,'vertices',n,'distinct old lists',len(edges),'incidence group order',hit.group(1))
