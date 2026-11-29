"""Rebuild the published interval covers for an explicitly specified tail range."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'round19_retune'))
import replay

def replace_one(s,a,b):
    if s.count(a)!=1: raise ValueError(a)
    return s.replace(a,b)

def cut_ledger(s,cut):
    w=F(3,2)/s; a=F(5,4); ell=s/(1-s); m=1/s-a
    size=3*2**56; rnd=F(1,200*2**24); beta=F(1,7*size)+rnd
    j=(a+ell/2+a*a/(2*m))/w
    assert (1+a/m)/w < F(3,16)
    prev=F(0)
    for lower in map(F,('.15660','.15902','.1591')):
        bound=F(3,4)*(F(2499,2500)*(j+prev*prev/w-(a+ell+prev)*(F(1,size)+beta))-3*rnd/(16*s))
        assert lower<bound
        prev=lower
    assert cut<=prev

def main():
    p=argparse.ArgumentParser()
    p.add_argument('record',type=Path)
    p.add_argument('--iter',type=int,default=-1)
    p.add_argument('--vmin',type=F,required=True)
    p.add_argument('--mean',type=F,default=F('.266'))
    p.add_argument('--cut',type=F,default=F('.1591'))
    p.add_argument('--mode',choices=['binary','cube','both'],default='both')
    p.add_argument('--name',default=None)
    p.add_argument('--shards',type=int,default=0)
    args=p.parse_args()
    if not __debug__:raise RuntimeError('Run without -O')
    raw=json.loads(args.record.read_text()); row=raw[args.iter] if isinstance(raw,list) else raw
    s=F(row['s']);gamma=F(row['gamma']);cut=args.cut
    gate=[F(str(round(x,5))) for x in row['gate']]
    coeff=row['shifts']; lam=F(str(round(row['lambda0'],8)))
    assert F('.19835')<=s < F('.2') and 0<=lam<1
    assert F(1,4)<=args.vmin<=F('.27') and F('.25')<=args.mean<=F('.28')
    assert gamma>F(5,48) and 0 <= gate[0] <= 1 and 0<= gate[2] <=1 and F(7,8)<gate[1]<=4
    cut_ledger(s,cut)
    repo=HERE.parent / 'base-03A'
    base=repo/'verification/trajectory/proof198520'
    mod=replay.load_cross(repo)
    for name,digest in mod['BASE_HASHES'].items():assert sha256((base/name).read_bytes()).hexdigest()==digest
    design=json.loads((base/'design.json').read_text())
    shifts=[F(x)+F(y,10**7) for x,y in zip(design['coeffs'],coeff)]
    assert len(shifts)==len(coeff)==22 and all(type(i) is int for i in coeff)
    design.update(dict(zip(['slope','mid','ending'],map(str,gate))))
    design['coeffs']=list(map(str,shifts));design['gamma']=str(gamma)
    threshold=F(-8,10**8)
    err=mod['transfer'](base,design,s,cut,F('1e-10'),False)
    assert err[-1]<-threshold
    print('s, vmin (required), gate, lambda, lower mean',s,args.vmin,gate,lam,args.mean,flush=True)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        mod['build_sources'](base,work,s,cut,threshold,err[:4],design)
        cpp=work/'cube.cpp'
        src=replay.fixed_coeffs(cpp.read_text(),shifts,gamma)
        for t,oldone in [('c','c(1,1)+c(1,1)*'),('cn','cn(1,1)+cn(1,1)*'),('cn','one+')]:
            old=oldone+f'pos(z-{t}(7,8))+{t}(-7,20)*pos(z-{t}(11,10))'
            rat=lambda x:f'{t}({x.numerator},{x.denominator})'
            new=''+t+'(1,1)+'+rat(gate[0])+f'*pos(z-{t}(7,8))+'+rat(gate[2]-gate[0])+'*pos(z-'+rat(gate[1])+')'
            src=replace_one(src,old,new)
        src=replace_one(src,'V(S / 4, 4 * S), V(S / 4, 4 * S)','V(S / 4, 4 * S), V('+mod['enclosure'](args.vmin)+'.l, 4 * S)')
        if lam:
            src=replace_one(src,'return F - lam * (a - z)',f'return F + {replay.rational(lam)}*(z-{replay.rational(args.mean)}) - lam * (a - z)')
        src=replace_one(src,'(yc.v-gain(center)).l>target &&','(yc.v-gain(center)).l>target && (yc.v-fallback_gain(center)).l>target &&')
        cpp.write_text(src)
        cpp=work/'binary.cpp';src=cpp.read_text()
        rat=lambda x:f'q({x.numerator},{x.denominator})'
        src=replace_one(src,'I(.25, 4), I(.25, 4)','I(.25, 4), I('+rat(args.vmin)+'.lo, 4)')
        if lam:
            src=replace_one(src,'return F - (Lambda + head)',f'return F + A({rat(lam)})*(z-A({rat(args.mean)})) - (Lambda + head)')
        src=replace_one(src,'(value-common_gain(center,c)).lo > c.threshold.hi &&','(value-common_gain(center,c)).lo > c.threshold.hi && (value-fallback_gain(center,c)).lo > c.threshold.hi &&')
        cpp.write_text(src)
        if args.name:
            (HERE/args.name).write_text(json.dumps(dict(s=str(s),gamma=str(gamma),shifts=coeff,gate=[float(x) for x in gate],lambda0=float(lam),vmin=str(args.vmin),mean=str(args.mean)),indent=2))
        if args.shards:
            import sharded
            assert args.mode=='cube' and 2<=args.shards<=32
            sharded.cover(work,threshold,args.shards)
            return
        names=['binary','cube'] if args.mode=='both' else [args.mode]
        with ThreadPoolExecutor(max_workers=len(names)) as pool:list(pool.map(lambda n:mod['cover'](work,n,threshold),names))

if __name__=='__main__': main()
