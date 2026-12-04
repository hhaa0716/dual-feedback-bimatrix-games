"""Compare a shared upper envelope with direct pairwise linear inequalities."""
from fractions import Fraction as F
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pure_segments import pure_partners


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def gains(R, C, x, j):
    col = [dot(x, v) for v in zip(*C)]
    r = [v[j] for v in R]
    return [max(r)-dot(x, r)] + [v-col[j] for v in col]


def direct(R, C, left, right, j, target):
    lo, hi = F(0), F(1)
    for a, b in zip(gains(R,C,left,j), gains(R,C,right,j)):
        if a == b:
            if a > target:
                return None
        elif a < b:
            hi = min(hi, (target-a)/(b-a))
        else:
            lo = max(lo, (target-a)/(b-a))
    return (lo, hi) if lo <= hi else None


def check_random():
    rng = random.Random(319705)
    def distribution(size):
        counts = [rng.randrange(8) for _ in range(size)]
        counts[rng.randrange(size)] += 1
        return [F(v, sum(counts)) for v in counts]
    checked = total = 0
    for _ in range(168):
        m, n = rng.randrange(1,10), rng.randrange(1,15)
        R,C = [[[F(rng.randrange(5),4) for _ in range(n)] for _ in range(m)] for _ in range(2)]
        left, right = distribution(m), distribution(m)
        if rng.randrange(6) == 0:
            right = left[:]
        if rng.randrange(5) == 0:
            C = [[row[0]]*n for row in C]
        target = rng.choice((F(3967,20000), F(rng.randrange(10),10)))
        fast = {j:(z,r,c) for j,z,r,c in pure_partners(R,C,left,right,target)}
        for j in range(n):
            interval = direct(R,C,left,right,j,target)
            assert (interval is None) == (j not in fast)
            total += 1
            if interval is not None:
                z,r,c = fast[j]
                assert interval[0] <= z <= interval[1]
                true = gains(R,C,[(1-z)*a+z*b for a,b in zip(left,right)],j)
                assert true[0] == r and max(true[1:]) == c and max(r,c)<=target
                checked += 1
    print(f"Direct comparison: {total} column intervals, {checked} successful witnesses.")


if __name__=="__main__":
    check_random()
    from check import game, TARGET
    R,C,d = game()
    left,right=([int(i==j) for i in range(len(R))] for j in (2,3))
    results = list(pure_partners(R,C,left,right,TARGET))
    print("On the 11×10 cycle:",[(j,str(z),str(r),str(c)) for j,z,r,c in results])
    assert [(j,r) for j,_,r,_ in results]==[(8,F(0))]
