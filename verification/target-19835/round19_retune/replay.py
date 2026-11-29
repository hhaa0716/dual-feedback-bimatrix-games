"""Verified replay for all 22 coefficients of the two published potentials."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory


def load_cross(repo):
    path=repo/'verification/trajectory/proof_cross/replay_cross.py'
    assert sha256(path.read_bytes()).hexdigest()=='0187f5b4ecc65dc3c747f989918bf67c6a3f59f851a3860faf279a32d2332e63'
    module={'__name__':'published_replay','__file__':str(path)}
    # All targets below use the original, weaker 0.15 cut if requested.
    code=path.read_text(encoding='utf8')
    old='0 <= cut <= F(3, 20)'
    assert code.count(old)==1
    exec(compile(code.replace(old,"0 <= cut <= F('.15922')"),str(path),'exec'),module)
    return module


def check_cut(s,cut):
    assert F('.19845') <= s < F('.2') and 0 <= cut <= F('.15922')
    if cut <= F('.15'): return
    sig=F('.19845'); w=F(3,2)/sig; a=F(5,4); ell=sig/(1-sig); m=1/sig-a
    size=3*2**56; rnd=F(1,200*2**24); beta=F(1,7*size)+rnd
    assert (1+a/m)/w < F(3,16)
    j=(a+ell/2+a*a/(2*m))/w
    prev=F(0)
    for lower in map(F,('.1567','.15914','.15922')):
        bound=F(3,4)*(F(2499,2500)*(j+prev*prev/w-(a+ell+prev)*(F(1,size)+beta))-3*rnd/(16*sig))
        assert lower < bound
        prev=lower


def rational(q):
    assert abs(q.numerator)<2**31 and q.denominator<2**31
    return f'c({q.numerator},{q.denominator})'


def fixed_coeffs(source,coeff,gamma):
    # The binary64 evaluator interprets design.json directly. Independently
    # spell out the same P/Q basis for the checked fixed-point arithmetic.
    begin=source.index('  lam=lam+c(-85497,2000000)')
    end=source.index('  return F - lam * (a - z)',begin)
    lines=['  D tail_multiplier=c(1,8)-b*c(1,80);']
    knots=[rational(F(i,4)) for i in range(4,9)]
    p=['(z-b)','c(1)','(z-c(1))','c(1)','(b-c(1))']
    p += [f'pos(z-{k})' for k in knots]
    p += [f'pos(b-{k})' for k in knots]
    p += ['pos(b-z)','mn(c(1),c(4)*pos(b-z))']
    p += [f'(sq(pos(b-{k}+c(1,4)))-sq(pos(b-{k}-c(1,4))))' for k in knots]
    assert len(p)==len(coeff)==22
    for idx,(q,term) in enumerate(zip(coeff,p)):
        target='tail_multiplier' if idx in [3,4] or idx>=17 else 'lam'
        if q:lines.append(f'  {target}={target}+{rational(q)}*{term};')
    source=source[:begin]+'\n'.join(lines)+'\n'+source[end:]
    assert source.count('c(25000,49497)')==1
    return source.replace('c(25000,49497)',rational(1/(12*gamma)))


def main():
    p=argparse.ArgumentParser()
    p.add_argument('record',type=Path)
    p.add_argument('--iteration',type=int,default=-1)
    p.add_argument('--cut',type=F,default=F('.15922'))
    p.add_argument('--repo',type=Path,default=Path.home()/'Desktop/dual-feedback-bimatrix-games')
    p.add_argument('--mode',choices=('binary','cube','both'),default='both')
    args=p.parse_args()
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    record=json.loads(args.record.read_text(encoding='utf8'))
    item=record[args.iteration] if isinstance(record,list) else record
    s,gamma=F(item['s']),F(item['gamma'])
    check_cut(s,args.cut)
    assert gamma>F(5,48)
    mod=load_cross(args.repo)
    base=args.repo/'verification/trajectory/proof198520'
    for name,digest in mod['BASE_HASHES'].items():
        assert sha256((base/name).read_bytes()).hexdigest()==digest
    design=json.loads((base/'design.json').read_text())
    shifts=item['shifts']; assert len(shifts)==22 and all(type(v) is int for v in shifts)
    coeff=[F(x)+F(d,10**7) for x,d in zip(design['coeffs'],shifts)]
    design['coeffs']=list(map(str,coeff)); design['gamma']=str(gamma)
    error=mod['transfer'](base,design,s,args.cut,F(1,10**10),False)
    threshold=F(-8,10**8)
    assert error[-1] < -threshold
    print('target',s,'gamma',gamma,'all scaled shifts',shifts,flush=True)
    with TemporaryDirectory() as d:
        out=Path(d)
        mod['build_sources'](base,out,s,args.cut,threshold,error[:4],design)
        source=out/'cube.cpp'
        source.write_text(fixed_coeffs(source.read_text(encoding='utf8'),coeff,gamma),encoding='utf8')
        names=['cube','binary'] if args.mode=='both' else [args.mode]
        with ThreadPoolExecutor(max_workers=len(names)) as pool:
            list(pool.map(lambda n:mod['cover'](out,n,threshold),names))

if __name__=='__main__':main()
