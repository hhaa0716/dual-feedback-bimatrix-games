"""Check eight exact physical LP certificates and all historical cross pairs."""
from fractions import Fraction as Q


def point(d, i):
    return tuple(Q(j == i) for j in range(d))


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), Q(0))


def mix(x, y, keep):
    return tuple(keep * a + (1 - keep) * b for a, b in zip(x, y))


def profile_payoffs(pay, x):
    return tuple(dot(col, x) for col in zip(*pay))


def physical(row, g, secure_row, guard):
    ordinary = [
        tuple(Q(row[(j-i) % 8], 100) for j in range(8)) + (Q(g), Q(0))
        for i in range(8)
    ]
    initial = tuple(Q(k, 255) for k in (128, 1, 2, 4, 8, 16, 32, 64))
    duplicate = profile_payoffs(ordinary, initial)
    return [duplicate, *ordinary, secure_row, guard]


def main():
    zero = point(11, 10)
    anchor = point(11, 9)
    R = physical((58, 0, 12, 30, 47, 72, 100, 95), 1,
                 (Q(21, 100),) * 10, (Q(0),) * 10)
    R[0] = R[0][:8] + (Q(4,5), R[0][9])
    C = physical((86, 100, 7, 0, 11, 0, 0, 43), Q(72, 100),
                 (Q(1),) * 8 + (Q(0),) * 2, (Q(0),) * 10)
    s = Q(3967, 20000)
    assert profile_payoffs(C, zero) == (0,) * 10
    assert min(profile_payoffs(R, anchor)) == Q(21, 100) > s
    assert [row[9] for row in R] == [a * Q(21, 100) for a in anchor]
    cutoff = (1-Q(1,5))*s/(1-s)
    branch = point(11, 0)
    feedback, columns = [], []
    for t in range(16):
        x = mix(anchor, branch, Q(1, 4))
        k, l = t % 8, (t+4) % 8
        i = 1 + (t+1) % 8
        q = point(11, i)
        col = profile_payoffs(C, x)
        assert col[k] > max(v for j, v in enumerate(col) if j != k)
        c = tuple(col[k]-v for v in col)
        a = tuple(v-base for v, base in zip(R[i], profile_payoffs(R, x)))
        mean = Q(5743, 8656)
        y = mix(point(10,k), point(10,l), Q(5503,10820))
        value = Q(15488421,73576000)
        assert s < mean < 1-s and dot(y, c) == dot(y, a) == value > s
        assert all(dot(y,R[i]) > dot(y,row) for h,row in enumerate(R) if h!=i)
        lower = mix(c, a, mean)
        assert lower[k] == lower[l] == value
        assert all(v > value for j,v in enumerate(lower) if j not in (k,l))
        assert (a[k]-c[k]) != (a[l]-c[l])
        assert dot(C[i],point(10,k))-dot(C[i],y) == Q(228631,1082000) > s
        jstar = 1 + (t+3) % 8
        ref = tuple((R[jstar][j]-R[i][j])/4 + 3*(max(C[i])-C[i][j])/4
                    for j in range(10))
        assert min(ref) == Q(21,100) > max(s,cutoff)
        ordinary = [Q(f,255) for f in (128,1,2,4,8,16,32,64)]
        dt = ordinary[-k:]+ordinary[:-k] if k else ordinary
        projection = tuple(branch[0]*ordinary[j] + branch[j+1] for j in range(8))
        assert projection == tuple(dt)
        feedback.append(q)
        columns.append(y)
        branch = mix(branch,q,Q(1,2))
    gains = [dot(q, [row[8]-dot(row,y) for row in C]) for q in feedback[:8] for y in columns[:8]]
    assert min(gains)==Q(11437,54100)>s
    # After five LPs two primary columns and only the first reference column are available.
    z0 = mix(point(10,1), point(10,8), Q(1,2))
    z1 = mix(point(10,2), point(10,8), Q(1,2))
    early = [dot(q, [row[2]-dot(row,y) for row in C])
             for q in feedback[:2] for y in [*columns[:2],z0]]
    assert min(early) == Q(21,100) > s
    x = mix(feedback[0], feedback[1], Q(1,2))
    y = mix(z0, z1, Q(5,8))
    r = [dot(row,y) for row in R]
    c = profile_payoffs(C, x)
    assert (max(r)-dot(x,r),max(c)-dot(y,c)) == (Q(631,3200),Q(621,3200))
    for i in range(8):
        x = mix(feedback[i],feedback[i+1],Q(1,4))
        rr,cc=profile_payoffs(R,x),profile_payoffs(C,x)
        assert rr[8] == max(row[8] for row in R) == 1
        assert max(cc) == Q(179,200) and max(cc)-cc[8] == Q(7,40)
    import json
    from pathlib import Path
    encoded = json.loads(Path(__file__).with_name("game.json").read_text(encoding="utf8"))
    for name, board in (("R",R), ("C",C)):
        assert board == [tuple(map(Q,row)) for row in encoded[name]]
    print("PASS: fixture, 16 physical updates, eight primary/reference phases, 64 cross pairs and eight guard escapes.")


if __name__ == "__main__":
    main()
