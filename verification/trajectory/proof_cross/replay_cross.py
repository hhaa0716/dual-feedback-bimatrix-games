"""Rebuild the two closed-box covers for the shortened moment chord."""
import argparse
import hashlib
import json
from math import factorial
import os
import re
import runpy
import subprocess
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE_HASHES = {
    'cube.cpp': 'ab4ad025e9e49d0b0c361bc8666740c384dba0dca50c8d43e86223bc1efd6a94',
    'binary.cpp': 'f8f5ce6bee1df3fbc897b6e8ce7cf25d1f6a8006e74780961e3ee3dd220abfcd',
    'design.json': 'de6158872359d948bc3e8281d1f769be63aee37c3d2f952110234e0c08b40488',
    'ledger.py': 'bf1fb215aeb5edc96687ecba712e9dce89a0f8eacf036398fbec8f737502f04f',
}


def settings(s, cut):
    # The cross-round estimate used by the paper is uniform on this interval.
    assert F(99, 500) <= s < F(1, 5) and 0 <= cut <= F(3, 20)
    assert max(abs(cut.numerator), cut.denominator) < 2**31
    native_min = s / (1 - s)
    kappa = F(7, 4) / (2 - native_min)
    b = F(4, 5) * native_min
    m = 1 / s - F(5, 4) - cut
    d = F(1, 5) - kappa * s
    clip = s * (F(1, 4) - native_min)
    rho = kappa * clip / (m - F(1, 4))
    a, beta = F(5, 4) * d + m * rho, d - rho
    assert F(1, 4) < m < 4 and 0 < beta < F(1, 5) and 0 < a < F(1, 4)
    assert a + beta / 4 == F(3, 2)*d + kappa*clip
    assert a + beta*m == (F(5, 4) + m)*d
    return m, a, beta, b, kappa


def transfer(base, design, s, cut, reserve, short):
    shared = runpy.run_path(str(base / 'ledger.py'))
    m, a, beta, b, kappa = settings(s, cut)
    coeffs = list(map(F, design['coeffs']))
    p, lp, lp2, q, lq, d2 = shared['potential_bounds'](
        coeffs, [F(i, 4) for i in range(4, 9)], F(1, 2), beta)
    assert d2 <= -2 * F(design['gamma'])
    # Both schedules are specified in the paper, before this slope refinement.
    log_steps, grid_bits, mu_bits, log_factor = (56, 30, 24, 15) if short else (72, 36, 30, 5)
    h, tau = F(1, 2**grid_bits), F(1, 64**20)
    mu, steps = F(1, 2**mu_bits), 3 * 2**log_steps
    assert sum(F(7, 10)**i / factorial(i) for i in range(4)) > 2
    assert sum(F(11, 10)**i / factorial(i) for i in range(6)) > 3
    assert (1+F(11,10)+log_steps*F(7,10))/steps < (log_factor*h)**2
    # The lag proof discards no more than the first ceil(8/p_H) source times,
    # with H <= 3K/16. Its integrated mass is at most 108*h*64**(H-K).
    assert F(13, 16)*steps >= 10
    assert 108*h/F(64**10) < F(1,10**20) < reserve
    base_error = (6*mu + 360*h + 450*tau + F(16600, steps) + 600*log_factor*h
                  + (12*a+24*beta)*(h+tau) + (16*p+12*q)*h + (48*lp+16*lq)*tau
                  + (180*lp2+48*q)*20/steps)
    print('s', s, 'cut', cut, 'M', m, 'A', a, 'B', beta, flush=True)
    print('curvature', d2, '=', float(d2), 'time error', base_error, '=', float(base_error),
          'extra allowance', reserve, 'sum', float(base_error+reserve), flush=True)
    return a, beta, b, kappa, base_error+reserve


def replace(source, before, after, count=1):
    assert source.count(before) == count, before
    return source.replace(before, after)


def ratio(x, constructor='cn'):
    assert abs(x.numerator) < 2**63 and x.denominator < 2**63
    return f'{constructor}({x.numerator}LL,{x.denominator}LL)'


def enclosure(x):
    # Obtain exact signed endpoints at the integer verifier's fixed scale.
    scaled = (1 << 40) * x
    lo = scaled.numerator // scaled.denominator
    hi = -((-scaled.numerator) // scaled.denominator)
    assert F(lo, 1 << 40) <= x <= F(hi, 1 << 40)
    return f'V({lo}LL,{hi}LL)'


def build_sources(base, out, s, cut, threshold, coeff, design):
    a, beta, b, kappa = coeff
    cube = (base / 'cube.cpp').read_text(encoding='utf-8')
    cube = replace(cube, 'for target 4963/25000.', 'for the selected cross-round target.')
    cube = replace(cube, 'c(526022324571,197245171360000)', f'D({enclosure(a)})')
    cube = replace(cube, 'c(397480624571,246556464200000)', f'D({enclosure(beta)})')
    cube = replace(cube, 'cn(397480624571,246556464200000)', enclosure(beta))
    cube = replace(cube, 'cn(19852,100185)', ratio(b), 2)
    cube = replace(cube, 'cn(140259,140444)', ratio(kappa), 2)
    cube = replace(cube, 'constexpr int target_den = 100000;', '// Use the exact outward-rounded target.')
    cube = replace(cube, 'fl(-W(S), target_den)', f'{enclosure(threshold)}.l')
    (out / 'cube.cpp').write_text(cube, encoding='utf-8')
    binary = (base / 'binary.cpp').read_text(encoding='utf-8')
    shift = f'q({cut.numerator},{cut.denominator})'
    binary = replace(binary, 'A M=1/s-A(q(5,4));', f'A M=1/s-A(q(5,4))-A({shift});')
    binary = replace(binary, 'end=recip(s)-q(5,4);', f'end=recip(s)-q(5,4)-{shift};')
    (out / 'binary.cpp').write_text(binary, encoding='utf-8')
    gate = [F(design[k]) for k in ('slope', 'mid', 'ending', 'cap')]
    config = [F(1, 5)-s, threshold, *gate, F(1, 2), F(design['gamma']), *map(F, design['coeffs'])]
    assert all(max(abs(x.numerator), x.denominator) < 2**31 for x in config)
    (out / 'binary.cfg').write_text(''.join(f'{x.numerator} {x.denominator}\n' for x in config), encoding='ascii')


def cover(directory, name, threshold):
    flags = ['-ftrapv'] if name == 'cube' else ['-fno-fast-math', '-ffp-contract=off', '-frounding-math']
    executable = directory / (name + ('.exe' if os.name == 'nt' else ''))
    subprocess.run(['g++', '-std=c++17', '-O2', *flags, str(directory / (name+'.cpp')),
                    '-o', str(executable)], check=True)
    args = [str(directory / 'binary.cfg')] if name == 'binary' else []
    run = subprocess.run([str(executable), *args], capture_output=True, text=True)
    print(name, run.stdout.strip(), run.stderr.strip(), flush=True)
    run.check_returncode()
    if name == 'cube':
        record = re.search(r'processed=(\d+) certified_leaves=(\d+).*remaining=0 '
                           r'max_certified_bound=(-?\d+)/(\d+)', run.stdout)
        assert record
        worst = F(int(record[3]), int(record[4]))
    else:
        record = re.search(r'binary64-nextafter, N=24 nodes=(\d+) leaves=(\d+) worst=(\S+)', run.stdout)
        assert record
        worst = F.from_float(float(record[3]))
    assert int(record[1]) == 2*int(record[2])-5 and int(record[2]) >= 5
    assert worst <= threshold


def main():
    if not __debug__:
        raise SystemExit('Run without Python -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base', type=Path, default=HERE.parent / 'proof198520')
    parser.add_argument('--s', type=F, default=F('0.198515'))
    parser.add_argument('--cut', type=F, default=F('0.15'))
    parser.add_argument('--threshold', type=F, default=F('-0.000001'))
    parser.add_argument('--short', action='store_true', help='Use the original shorter schedule.')
    parser.add_argument('--mode', choices=['both', 'cube', 'binary', 'ledger'], default='both')
    args = parser.parse_args()
    for name, digest in BASE_HASHES.items():
        assert hashlib.sha256((args.base / name).read_bytes()).hexdigest() == digest, name
    design = json.loads((args.base / 'design.json').read_text(encoding='utf-8'))
    params = transfer(args.base, design, args.s, args.cut, F(1, 10**10), args.short)
    assert params[-1] < -args.threshold
    if args.mode != 'ledger':
        with TemporaryDirectory() as temp:
            directory = Path(temp)
            build_sources(args.base, directory, args.s, args.cut, args.threshold, params[:4], design)
            names = ['cube', 'binary'] if args.mode == 'both' else [args.mode]
            with ThreadPoolExecutor(max_workers=len(names)) as pool:
                list(pool.map(lambda name: cover(directory, name, args.threshold), names))


if __name__ == '__main__':
    main()
