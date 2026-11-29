"""Full-cube cap, exact initial fraction and margin for the official .19835 fit."""
from fractions import Fraction as F
import json
from pathlib import Path
import runpy
from hashlib import sha256

ROOT = Path(__file__).resolve().parent
repo = ROOT / 'base-03A'
base = repo / 'verification/trajectory/proof198520'
item = json.loads((ROOT / 'candidate.json').read_text())
s = F(3967,20000)
cut = F(1591,10000)
assert F(item['s']) == s and F(item['gamma']) == F(23,200)
assert list(map(lambda x:F(str(x)),item['gate'])) == [F(47,50),F(53,50),F(7,10)]
assert F(str(item['lambda0'])) == 0
assert F(item['vmin']) == F(53,200) < F(26639,100000)
design = json.loads((base/'design.json').read_text())
assert F(design['cap']) == F(43,25) < F(9,5)
coeff = [F(x)+F(y,10**7) for x,y in zip(design['coeffs'],item['shifts'],strict=True)]
design['coeffs']=list(map(str,coeff))
design['gamma']=item['gamma']
replay=runpy.run_path(str(ROOT/'round19_retune/replay.py'))['load_cross'](repo)
assert all(sha256((base/n).read_bytes()).hexdigest()==h for n,h in replay['BASE_HASHES'].items())
A,B,_,_,error=replay['transfer'](base,design,s,cut,F(1,10**10),False)
assert A==F(1435154129475,482614048102016) and B==F(540085375423869,301633780063760000)
pot=runpy.run_path(str(base/'ledger.py'))['potential_bounds']
mp,lp,lp2,mq,lq,d2=pot(coeff,[F(i,4) for i in range(4,9)],F(1,2),B)
assert d2<=-2*F(design['gamma']) and mp<2 and mq<2 and 0<B<F(1,10)
# See proof in official35.md. All bounds in the raw head inequalities
# below deliberately dominate both variance-panel and unconditional forms.
Hupper=1+9+1+2+(5+mp)*4+(F(1,8)+mq)*4+F(1,100)+6*A+24*B
signed=F(4,9)*2*F(9,2)**2+F(9,5)
panel_norm=F(8,3)*5
common_gain=max(panel_norm,signed)+F(8,3)*F(5,4)*5
Hlower=-6-(5+mp)*4-(F(1,8)+mq)*4-common_gain
assert -100<Hlower<Hupper<37
bad=F(2*(10**16+1),2**36*64**32)
assert bad<F(2,10**52)
# The raw observed binary maximum is strictly below -8/10^8.
threshold=F(8,10**8)
corrected=error+(100+threshold)*bad
margin=threshold-corrected
assert corrected<F(5474,10**11) and margin>F(25260,10**12)
print('MP',mp,'MQ',mq,'curvature',d2)
print('H lower',Hlower,float(Hlower),'H upper',Hupper,float(Hupper))
print('burn fraction <=',bad,'time margin by -8e-8',float(margin))
