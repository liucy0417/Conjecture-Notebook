"""Scoring checks beyond the two exhaustive released runs."""
from itertools import combinations_with_replacement,combinations
from math import comb
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import favorable,by_threshold,evaluate
n=0
for p in combinations_with_replacement(range(7),16):
 assert favorable(p)==by_threshold(p)
 n+=1
assert n==comb(22,6)
print('threshold profiles',n)
U=list(range(1,8))
base=[list(row) for row in combinations(U,6)]
A=[1,8,9,10,11,12]
B=[1,13,14,15,16,17]
C=[1,18,19,20,21,22]
for mod in (0,1,2):
 rows=base+3*[A]+3*[B]+3*[C]
 if mod==1:
  rows[-3:]=3*[[1,2,18,19,20,21]]
 if mod==2:
  rows[-3:]=3*[[1,8,18,19,20,21]]
 score,hist=evaluate(rows)
 overcount=[0,comb(5,2)*comb(4,2),comb(4,2)*comb(4,2)][mod]
 print('overlap test',mod,score,dict(hist))
 assert score==451392-16*overcount
