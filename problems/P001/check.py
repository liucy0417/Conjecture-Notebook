"""P001. Exact evaluation of ONE indexed family, using Python 3.10+.

Usage: python check.py [candidate.json]
A candidate is a JSON list of 16 lists of six distinct integers in 1..33.
Rows may repeat. The row index is the distinguished label.
"""

from collections import Counter
from itertools import combinations
from math import comb
import argparse
import json
from pathlib import Path


def validate(rows):
    if not isinstance(rows, list) or len(rows) != 16:
        raise ValueError("expected an array of 16 blocks")
    for i, row in enumerate(rows, 1):
        if (not isinstance(row, list) or len(row) != 6
                or any(type(x) is not int or not 1 <= x <= 33 for x in row)
                or len(set(row)) != 6):
            raise ValueError(f"row {i} must contain six distinct integers in 1..33")
    return [sum(1 << (x-1) for x in row) for row in rows]


def favorable(hits):
    fours = hits.count(4)
    return 16 if max(hits) >= 5 or fours >= 3 else fours


def by_threshold(hits):
    # Replace every individual prize >32 by 33. This preserves only the test
    # of whether the total exceeds 32. Exactly one row matches the label.
    miss = (0, 0, 0, 0, 10, 33, 33)
    hit = (5, 5, 5, 10, 33, 33, 33)
    total = sum(miss[k] for k in hits)
    return sum(total - miss[k] + hit[k] > 32 for k in hits)


def evaluate(rows):
    # Enumerate the union of the sets of draws hitting a row in 4, 5 or 6
    # positions. All draws outside the union contribute zero by definition.
    masks = validate(rows)
    universe = [1 << i for i in range(33)]
    relevant = set()
    for mask in set(masks):
        inside = [x for x in universe if mask & x]
        outside = [x for x in universe if not mask & x]
        for k in (4, 5, 6):
            rest = [sum(t) for t in combinations(outside, 6-k)]
            for part in combinations(inside, k):
                first = sum(part)
                relevant.update(first | r for r in rest)
    histogram = Counter({0: comb(33, 6)-len(relevant)})
    for draw in relevant:
        hits = [(draw & m).bit_count() for m in masks]
        value = favorable(hits)
        if value != by_threshold(hits):
            raise ArithmeticError("the two scoring methods disagree")
        histogram[value] += 1
    return sum(i*n for i, n in histogram.items()), histogram


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", nargs="?", type=Path)
    args = parser.parse_args()
    path = args.candidate or Path(__file__).with_name("counterexample.json")
    try:
        rows = json.loads(path.read_text(encoding="utf-8"))
        score, hist = evaluate(rows)
    except (OSError, ValueError) as e:
        parser.error(str(e))
    a = 1 + 6*27
    b = comb(6, 4)*comb(27, 2)
    ceiling = 16*16*(3*a+b)//3
    original = 5*16*(a+b) + 16*a+b
    seven = sum(comb(7,k)*comb(26,6-k) for k in (4, 5, 6))
    target = 16*(seven + 3*(a+b))
    if score > ceiling or (args.candidate is None and score != target):
        raise ArithmeticError("unexpected result, check the data and the bound")
    print("Favorable index count -> number of draws:", dict(sorted(hist.items())))
    print(f"Score: {score:,} / {16*comb(33,6):,}")
    print(f"Proved maximum (v0.3): {target:,}    Earlier counting bound: {ceiling:,}")
    print("Refutes the original conjecture:", "YES" if score > original else "no")
    print("Exceeds the proved maximum (check for inconsistency):", "YES" if score > target else "no")


if __name__ == "__main__":
    main()
