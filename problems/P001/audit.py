"""Independent exhaustive audit. Uses all 1,107,568 draws, with no pruning."""

from itertools import combinations
from math import comb
import json
from pathlib import Path
import sys
from check import evaluate, validate


def exhaustive(rows):
    validate(rows)
    # Group equal rows, but count the possible labels with their multiplicity.
    distinct = {}
    for row in rows:
        block = frozenset(row)
        distinct[block] = distinct.get(block, 0) + 1
    no_blue = [0, 0, 0, 0, 10, 33, 33]
    blue = [5, 5, 5, 10, 33, 33, 33]
    total = 0
    for draw in combinations(range(1, 34), 6):
        profile = [(len(b.intersection(draw)), n) for b, n in distinct.items()]
        subtotal = sum(n*no_blue[h] for h, n in profile)
        total += sum(n for h, n in profile if subtotal + blue[h] - no_blue[h] > 32)
    return total


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("Usage: python audit.py [candidate.json]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("counterexample.json")
    rows = json.loads(path.read_text(encoding="utf-8"))
    exact = exhaustive(rows)
    fast, hist = evaluate(rows)
    if exact != fast or sum(hist.values()) != comb(33, 6):
        raise ArithmeticError("enumerators disagree")
    if len(sys.argv) == 1 and exact != 451392:
        raise ArithmeticError("witness score changed")
    print(f"Agreed on {exact:,} favorable pairs across {16*comb(33,6):,} outcomes.")
