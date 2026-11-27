"""Check the two boxed programs against an independent rational scalar transcription."""
from pathlib import Path
from fractions import Fraction as F
import random
import itertools
import subprocess
import shutil
import tempfile

HERE=Path(__file__).resolve().parent
SRC=HERE/"cert-19874"

def formula(z,h,t,panels):
    p=lambda u:max(F(0),u)
    f=min(F(43,25),1+p(z-F(7,8))-F(7,20)*p(z-F(21,20)))
    P=(t+f*h-2*f)/2
    Q=(t-f*h)/2
    # The alternatives provide both the closed-form exact integral and the
    # specified trapezoidal surrogate, independently of AD or interval code.
    if panels:
        jt=(p(P)/2+p(Q)/2+sum(p((P*(panels-j)+Q*j)/panels) for j in range(1,panels)))/(8*panels)
    elif P==Q:
        jt=p(P)/8
    else:
        jt=(p(Q)**2-p(P)**2)/(16*(Q-P))
    d=p(t-h)
    x=d/(4*t)
    k=x*(2-3*x)/(12*F(33,200))
    tail=d*d*((1+x)**2+(1-4*x)*(1+k))/(64*((1-x)**2-x*x*k))
    ff=((f*h-t)/8+(3*(t+f*h)**2+p(t+f*h-2*f)**2-4*p(t-f*h)**2)/(64*f)
        +jt+tail-(f*h*h+t*t)/10)
    lm=(f/8+(3*(t+f*z)+p(t+f*z-2*f)+4*p(t-f*z))/32-p(t-z)/8-f*z/5
        +f*min(1,8*p(z-F(7,8)))*(1+min(1,4*p(t-z)))/128)
    P0=(F(51227,10**7)+F(14483,10**7)*(z-1)+F(61271,5*10**6)*p(z-1)+F(69119,10**7)*p(t-1))
    spl=lambda w:p(t-w+F(1,4))**2-p(t-w-F(1,4))**2
    Q0=(F(143149,10**7)+F(53317,5*10**6)*(t-1)-F(3247,5*10**6)*spl(F(1))
        -F(11177,2*10**6)*spl(F(5,4))-F(23507,10**7)*spl(F(3,2)))
    ev=F(5,1536) if z<=F(7,8) else f*F(5,6144)
    if z<=F(3,4) and h+t<=2:
        ev=min(ev,F(5,162)*p((h+t)/2-F(1,4))**3)
    s=F(9937,50000)
    b=s*(1-F(1,5))/(1-s)
    sc=F(7,4)/(2-s/(1-s))
    B=F(1,5)-sc*b
    A=B+(F(1,5)-sc*s)/4
    return ff-(lm+P0)*(h-z)-(F(1,8)-t/80+Q0)*(z-t)+ev/(1-5*B)+(A*(f*h+t)+B*(f*h*h+t*t))/2

def prog(temp, source, body):
    shutil.copyfile(SRC/source, temp/source)
    with_src = '#define main original_main\n#include "' + source + '"\n#undef main\n'
    cpp=temp/("point_"+source)
    cpp.write_text(with_src+body,encoding="utf-8")
    exe=cpp.with_suffix(".exe")
    subprocess.run(["g++","-std=c++17","-O2","-ftrapv","-fno-fast-math","-ffp-contract=off","-frounding-math","-msse2","-mfpmath=sse",str(cpp),"-o",str(exe)],check=True)
    return exe

def test_points(temp):
    fprog=prog(temp,"cube_19874.cpp",r"""
int main() {int a,b,c; while(cin>>a>>b>>c){
 std::array<V,3> x{cn(a,80),cn(b,80),cn(c,80)};
 int slab=a<=60?0:a<=70?1:a<=80?2:a<=150?3:4;
 auto v=calc(x,slab,12,slab==0 && b+c<=160).v;
 cout<<v.l<<" "<<v.h<<"\n";
}}
""")
    dprog=prog(temp,"binary_19874.cpp",r"""
int main(int argc,char* argv[]) {int a,b,c;auto cf=read_config(argv[1]);
 while(scanf("%d%d%d",&a,&b,&c)==3){
 std::array<I,3> x{q(a,80),q(b,80),q(c,80)};
 int slab=a<=60?0:a<=70?1:a<=80?2:a<=160?3:4;
 auto v=evaluate(x,slab,slab==0 && b+c<=160,cf).f;
 printf("%.17g %.17g\n",v.lo,v.hi);
}}
""")
    rng=random.Random(37)
    vals=[20,60,69,70,71,79,80,84,85,100,150,160,200,320]
    pts=list(itertools.product(vals,[20,60,80,100,320],[20,60,80,100,320]))
    pts+= [(rng.randint(20,320),rng.randint(20,320),rng.randint(20,320)) for i in range(1200)]
    data="".join(f"{z} {h} {t}\n" for z,h,t in pts)
    raw=[]
    shutil.copyfile(SRC/"binary_19874.txt",temp/"binary_19874.txt")
    for exe,args in [(fprog,[]),(dprog,["binary_19874.txt"])]:
        completed=subprocess.run([str(exe),*args],cwd=temp,input=data,text=True,capture_output=True,check=True)
        raw.append(completed.stdout.splitlines())
    exactmax=None
    for i,point in enumerate(pts):
        xyz=[F(v,80) for v in point]
        jt0=formula(*xyz,0)
        exactmax=max(exactmax,jt0) if exactmax is not None else jt0
        for j,panels in enumerate([12,24]):
            value=formula(*xyz,panels)
            if j==0:
                lo,hi=(F(int(a),1<<40) for a in raw[j][i].split())
            else:
                lo,hi=(F.from_float(float(a)) for a in raw[j][i].split())
            assert lo<=value<=hi and jt0<=value and hi<=-F(1,40000),(xyz,panels,lo,value,hi,jt0)
    print(len(pts),"exact points; rational analytic and both trapezoidal forms compared; max true scalar",float(exactmax))
if __name__=="__main__":
    with tempfile.TemporaryDirectory() as temp:
        test_points(Path(temp))
