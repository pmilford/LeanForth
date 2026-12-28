#!/usr/bin/env python3
"""work.py TREE RUN[-MINUS] ... : each word's own work, of runs counted by calls-elab.sh.

The work of a word is the words of its body, each times how often its block ran (exact counts), words in place by their own
bodies; RUN-MINUS takes one run from another (a file less its import lines). No primitive is weighed, so it ranks words and
does not give instructions."""
import bisect, collections, importlib.util, pathlib, re, sys
sys.path.insert(0,sys.argv[1]+"/docs/development/measurements/words-in-place-2026-12-26/tools")
tree=pathlib.Path(sys.argv[1]); runs=sys.argv[2:]
s=importlib.util.spec_from_file_location("hw",sys.path[0]+"/hot-words.py"); hw=importlib.util.module_from_spec(s); s.loader.exec_module(hw)
def load(r):
    a,_,b=r.partition("-"); c=hw.counted(a)
    if b: c.subtract(hw.counted(b))
    return c
C=[load(r) for r in runs]
spec=importlib.util.spec_from_file_location("cd",tree/"scripts/check-duplicates.py"); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
blocks=[collections.defaultdict(list) for _ in C]
for i,c in enumerate(C):
    for (f,l,col),n in c.items(): blocks[i][f].append((l,col,n))
    for f in blocks[i]: blocks[i][f].sort()
D=[]; macro={}
for path in sorted((tree/"src").rglob("*.fs")):
    src=m.Source(tree,str(path.relative_to(tree))); f=str(path.relative_to(tree/"src"))
    starts=[0]+[x.end() for x in re.finditer("\n",src.text)]
    def pos(o):
        l=bisect.bisect_right(starts,o); return l,o-starts[l-1]+1
    for d in src.defs:
        toks=[(t[0],t[3]) for t in src.toks[d.colon+1:d.semi+1]]
        placed=src.toks[d.colon][0]!=":"
        D.append((f,d.name,[(t,pos(o)) for t,o in toks],placed))
        if placed: macro[d.name]=[t for t,_ in toks[1:-1]]
def size(t,seen=()):
    if t in macro and t not in seen: return sum(size(x,seen+(t,)) for x in macro[t])
    return 1
SZ={k:size(k) for k in macro}
W=[]; tot=[0]*len(C)
for f,name,toks,placed in D:
    w=[]; n=[]
    for i in range(len(C)):
        b=blocks[i].get(f,[]); keys=[x[:2] for x in b]; t0=0; call=0
        for k,(t,p) in enumerate(toks):
            j=bisect.bisect_right(keys,p)-1
            cnt=b[j][2] if j>=0 else 0
            if k==0: call=cnt; continue
            t0+=cnt*SZ.get(t,1)
        w.append(t0); n.append(call)
    if placed: continue
    for i in range(len(C)): tot[i]+=w[i]
    W.append((f,name,w,n))
print("work of all words, G:",*(f"{t/1e9:.2f}" for t in tot))
by=collections.defaultdict(lambda:[0]*len(C))
for f,name,w,n in W:
    for i in range(len(C)): by[f][i]+=w[i]
print("-- files"); 
for f,w in sorted(by.items(),key=lambda x:-max(a/t for a,t in zip(x[1],tot)))[:32]: print(" ".join(f"{100*a/t:5.2f}" for a,t in zip(w,tot)),f)
print("-- words (share of work; millions of calls)")
for f,name,w,n in sorted(W,key=lambda x:-max(a/t for a,t in zip(x[2],tot)))[:int(70)]: print(" ".join(f"{100*a/t:5.2f}" for a,t in zip(w,tot)),"|"," ".join(f"{x/1e6:8.1f}" for x in n),f,name)
