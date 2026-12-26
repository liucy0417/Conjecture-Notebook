"""Run with python3 -B -m unittest -v test_counts inside this directory."""

import json
from math import comb
from pathlib import Path
import unittest
from check import evaluate, validate, by_threshold, favorable


class Counts(unittest.TestCase):
    def test_example(self):
        rows = json.loads(Path(__file__).with_name("witness.json").read_text())
        score, counts = evaluate(rows)
        self.assertEqual(score, 442113)
        self.assertEqual(counts, {0: 1075000, 1: 5265, 16: 27303})
        self.assertEqual(evaluate(rows[::-1]), (score, counts))

    def test_seven_points(self):
        rows = json.loads(Path(__file__).with_name("counterexample.json").read_text())
        score, counts = evaluate(rows)
        self.assertEqual(counts, {0: 1079356, 16: 28212})
        seven = sum(comb(7,i)*comb(26,6-i) for i in (4,5,6))
        six = sum(comb(6,i)*comb(27,6-i) for i in (4,5,6))
        self.assertEqual(score, 16*(seven+3*six))
        self.assertEqual(score-442113, 9279)

    def test_one_type(self):
        row = list(range(1, 7))
        self.assertEqual(evaluate([row]*16)[0], 16*(163+5265))

    def test_dense(self):
        # Sixteen sets share five points. Count draws by hits on the core
        # and the 16 possible extra points. Twelve points are unused.
        rows = [[1, 2, 3, 4, 5, k] for k in range(6, 22)]
        total = 0
        for core in range(6):
            for extra in range(7-core):
                ways = comb(5, core)*comb(16, extra)*comb(12, 6-core-extra)
                if core >= 4 or (core == 3 and extra >= 3):
                    total += 16*ways
                elif core == 3:
                    total += extra*ways
        self.assertEqual(evaluate(rows)[0], total)

    def test_equality_and_overlap(self):
        # Four underlying sets may share one point. One extra shared point
        # between the seven-set and a six-set costs exactly 60 full draws.
        from itertools import combinations
        seven = [list(b) for b in combinations(range(1, 8), 6)]
        x, y, z = [[1, *range(i, i + 5)] for i in (8, 13, 18)]
        self.assertEqual(evaluate(seven + [x, y, z] * 3)[0], 451392)
        z[1] = 2
        self.assertEqual(evaluate(seven + [x, y, z] * 3)[0], 451392 - 16*60)

    def test_threshold(self):
        for fours in range(17):
            for low in range(4):
                for high in [None, 5, 6]:
                    v = [4]*fours + [low]*(16-fours)
                    if high is not None:
                        v[-1] = high
                    self.assertEqual(by_threshold(v), favorable(v))

    def test_malformed(self):
        good = [list(range(1, 7))]*16
        for bad in [good[:-1], good*2, None, [1]*16,
                    *[[[1, 2, 3, 4, 5, x]]+good[1:] for x in (34, 0, 5, 6.0, True, "6")]]:
            with self.assertRaises(ValueError):
                validate(bad)


if __name__ == "__main__":
    unittest.main()
