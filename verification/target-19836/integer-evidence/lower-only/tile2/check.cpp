// Rigorous single-threshold joint-tail cube certificate for target 4963/25000.
// The gate, tail FTC estimate and two telescoping multipliers are described
// in the accompanying manuscript; x[0], x[1], x[2] denote z, u, v.
// GCC/Clang C++17; use signed-overflow/undefined-behavior sanitizer when
// replaying. All acceptance arithmetic is outward-rounded fixed-point integer
// interval arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using W = __int128_t;
using I = int64_t;
constexpr I S = I(1) << 40;
I checked_narrow(W value) {
  if (value < INT64_MIN || value > INT64_MAX)
    std::abort();
  return static_cast<I>(value);
}
I fl(W a, W b) {
  assert(b > 0);
  W q = a / b, r = a % b;
  if (r < 0)
    --q;
  return checked_narrow(q);
}
I ce(W a, W b) { return checked_narrow(-W(fl(-a, b))); }
struct V {
  I l, h;
  V() : l(0), h(0) {}
  V(I a, I b) : l(a), h(b) { assert(a <= b); }
};
V cn(I a, I b = 1) { return V(fl(W(a) * S, b), ce(W(a) * S, b)); }
V operator+(V a, V b) {
  return V(checked_narrow(W(a.l) + b.l), checked_narrow(W(a.h) + b.h));
}
V operator-(V a, V b) {
  return V(checked_narrow(W(a.l) - b.h), checked_narrow(W(a.h) - b.l));
}
V operator-(V a) { return V(checked_narrow(-W(a.h)), checked_narrow(-W(a.l))); }
V operator*(V a, V b) {
  W v[] = {W(a.l) * b.l, W(a.l) * b.h, W(a.h) * b.l, W(a.h) * b.h};
  return V(fl(*min_element(v, v + 4), S), ce(*max_element(v, v + 4), S));
}
V operator/(V a, V b) {
  assert(b.l > 0);
  I lo = INT64_MAX, hi = INT64_MIN;
  for (I x : {a.l, a.h})
    for (I y : {b.l, b.h}) {
      lo = min(lo, fl(W(x) * S, y));
      hi = max(hi, ce(W(x) * S, y));
    }
  return V(lo, hi);
}
V sq(V a) {
  W x = W(a.l) * a.l, y = W(a.h) * a.h;
  return V(a.l <= 0 && a.h >= 0 ? 0 : fl(min(x, y), S), ce(max(x, y), S));
}
V pos(V a) { return V(max(I(0), a.l), max(I(0), a.h)); }
V mn(V a, V b) { return V(min(a.l, b.l), min(a.h, b.h)); }
V hull(V a, V b) { return V(min(a.l, b.l), max(a.h, b.h)); }
struct D {
  V v;
  array<V, 3> d;
  D() {}
  D(V x) : v(x) {}
};
D c(I a, I b = 1) { return D(cn(a, b)); }
D var(V a, int i) {
  D x(a);
  x.d[i] = cn(1);
  return x;
}
D operator+(D a, D b) {
  D z(a.v + b.v);
  for (int i = 0; i < 3; i++)
    z.d[i] = a.d[i] + b.d[i];
  return z;
}
D operator-(D a, D b) {
  D z(a.v - b.v);
  for (int i = 0; i < 3; i++)
    z.d[i] = a.d[i] - b.d[i];
  return z;
}
D operator*(D a, D b) {
  D z(a.v * b.v);
  for (int i = 0; i < 3; i++)
    z.d[i] = a.d[i] * b.v + a.v * b.d[i];
  return z;
}
D operator/(D a, D b) {
  D z(a.v / b.v);
  for (int i = 0; i < 3; i++)
    z.d[i] = (a.d[i] - z.v * b.d[i]) / b.v;
  return z;
}
D sq(D a) {
  D z(sq(a.v));
  for (int i = 0; i < 3; i++)
    z.d[i] = cn(2) * a.v * a.d[i];
  return z;
}
D pos(D a) {
  if (a.v.l >= 0)
    return a;
  if (a.v.h <= 0)
    return c(0);
  D z(pos(a.v));
  for (int i = 0; i < 3; i++)
    z.d[i] = hull(cn(0), a.d[i]);
  return z;
}
D mn(D a, D b) {
  if (a.v.h <= b.v.l)
    return a;
  if (b.v.h <= a.v.l)
    return b;
  D z(mn(a.v, b.v));
  for (int i = 0; i < 3; i++)
    z.d[i] = hull(a.d[i], b.d[i]);
  return z;
}
// Explicit upper approximation: composite trapezoidal upper bound on the
// positive part of an affine function. z branches use their continuous
// extension on the closed box; variance handled separately.
D calc(array<V, 3> x, int branch, int N, bool smallVar) {
  D z = var(x[0], 0), a = var(x[1], 1), b = var(x[2], 2);
  D f=mn(c(43,25),c(1,1)+c(1,1)*pos(z-c(7,8))+c(-7,20)*pos(z-c(11,10)));
  D A = (b + f * a - c(2) * f) * c(1, 2), B = (b - f * a) * c(1, 2);
  D J;
  if (A.v.l >= 0 && B.v.l >= 0)
    J = (A + B) * c(1, 16);
  else if (A.v.h <= 0 && B.v.h <= 0)
    J = c(0);
  else {
    // The convex positive-part integrand has a composite trapezoidal upper
    // bound. The fixed-sign shortcuts above equal that same trapezoidal
    // expression.
    J = (pos(A) + pos(B)) * c(1, 16 * N);
    for (int i = 1; i < N; i++)
      J = J + pos(A * c(N - i, N) + B * c(i, N)) * c(1, 8 * N);
  }
  D tail_difference = pos(b - a);
  D w=mn(c(1,4),tail_difference/(c(4)*b));
  D k=w*(c(2)-c(3)*w)*c(50,69);
  D tail_FTC=sq(tail_difference)*(sq(c(1)+w)+(c(1)-c(4)*w)*(c(1)+k))
             /(c(64)*(sq(c(1)-w)-sq(w)*k));
  D F = f * a * c(1, 8) - b * c(1, 8) +
        (c(3) * sq(b + f * a) + sq(pos(b + f * a - c(2) * f)) -
         c(4) * sq(pos(b - f * a))) /
            (c(64) * f) +
        J + D(cn(19836LL,20041LL)) * tail_FTC - f * sq(a) * c(1, 10) - sq(b) * c(1, 10);
  D lam =
      f * c(1, 8) +
      (c(3) * (b + f * z) + pos(b + f * z - c(2) * f) + c(4) * pos(b - f * z)) *
          c(1, 32) -
      pos(b - z) * c(1, 8) - f * z * c(1, 5);
  if (branch >= 2)
    lam = lam + f * c(1, 128) * mn(c(1), c(8) * pos(z - c(7, 8))) *
                    (c(1) + mn(c(1), c(4) * pos(b - z)));
  D ev = branch <= 1 ? c(5, 1536) : f * c(5, 6144);
  if(branch==1) ev=ev*sq(c(1)-mn(c(1,2),c(4)*pos(z-c(3,4))));
  if (smallVar) {
    D p = pos((a + b) * c(1, 2) - c(1, 4));
    ev = mn(ev, c(5, 162) * sq(p) * p);
  }
  // Two-moment transfer: cost of gate-weighted mean and second moment; the same
  // head variance is weakened by a factor 1-5*qb.
  D qa=D(cn(41LL,20000LL)), qb=D(cn(459569LL,125256250LL));
  D tail_multiplier=c(1,8)-b*c(1,80);
  lam=lam+c(-85497,2000000)*(z-b);
  lam=lam+c(-779,500000)*c(1);
  lam=lam+c(-42543,10000000)*(z-c(1));
  tail_multiplier=tail_multiplier+c(96277,5000000)*c(1);
  tail_multiplier=tail_multiplier+c(13473,1000000)*(b-c(1));
  lam=lam+c(227179,5000000)*pos(z-c(1,1));
  lam=lam+c(39973,2500000)*pos(z-c(5,4));
  lam=lam+c(69119,10000000)*pos(b-c(1,1));
  lam=lam+c(-543551,10000000)*pos(b-c(5,4));
  lam=lam+c(-11523,2000000)*mn(c(1),c(4)*pos(b-z));
  tail_multiplier=tail_multiplier+c(-122129,10000000)*(sq(pos(b-c(1,1)+c(1,4)))-sq(pos(b-c(1,1)-c(1,4))));
  tail_multiplier=tail_multiplier+c(-7633,2500000)*(sq(pos(b-c(5,4)+c(1,4)))-sq(pos(b-c(5,4)-c(1,4))));
  tail_multiplier=tail_multiplier+c(-40941,2500000)*(sq(pos(b-c(3,2)+c(1,4)))-sq(pos(b-c(3,2)-c(1,4))));
lam=lam+D(cn(2731LL,5000000LL))*pos(mn((z-D(cn(1LL,2LL)))*D(cn(16LL,3LL)),(D(cn(13LL,16LL))-z)*D(cn(8LL,1LL))))*pos(mn((b-D(cn(1LL,2LL)))*D(cn(16LL,3LL)),(D(cn(13LL,16LL))-b)*D(cn(8LL,1LL))));
lam=lam+D(cn(1301LL,250000LL))*pos(mn((z-D(cn(17LL,16LL)))*D(cn(16LL,3LL)),(D(cn(3LL,2LL))-z)*D(cn(4LL,1LL))))*pos(mn((b-D(cn(5LL,4LL)))*D(cn(4LL,1LL)),(D(cn(2LL,1LL))-b)*D(cn(2LL,1LL))));
  return F - lam * (a - z) - tail_multiplier * (z - b) +
         ev / (c(1) - c(5) * qb) + qa * (f * a + b) * c(1, 2) +
         qb * (f * sq(a) + sq(b)) * c(1, 2);
}
// Head scales in reverse cumulative-mass coordinates x. A=eta, B=(3/4)B_t.
// Everything below is fixed-point interval arithmetic. Upper bounds on gains
// are used only in optional early rejection, never in branch acceptance.
V interval_max(V a,V b){return {max(a.l,b.l),max(a.h,b.h)};}
V root_v(V x) {
    // Initial floating estimate is only a hint; exact squared comparisons
    // prove both integer endpoints at the 2^40 scale.
    auto down = [](I a) -> I {
        if (a <= 0) return 0;
        W val = W(a)*S; I k = static_cast<I>(sqrt((long double)val));
        while (W(k)*k>val) --k;
        while (W(k+1)*(k+1)<=val) ++k;
        return k;
    };
    I lo=down(x.l), hi=down(x.h);
    return {lo,hi+(W(hi)*hi < W(x.h)*S)};
}
V gain(const array<V,3>& box) {
    const V one=cn(1),zero=cn(0),u=box[1],v=box[2],z=box[0];
    const V f=mn(cn(43,25),one+pos(z-cn(7,8))+cn(-7,20)*pos(z-cn(11,10)));
    const V b=cn(19836LL,100205LL), k=cn(19836LL,20041LL), beta=cn(459569LL,125256250LL), d0=cn(8258835LL,1606566724LL), d1=cn(8174785LL,1606566724LL);
    const V peak=cn(3,4)*f, span=peak*u, start=cn(3,8)*(v-f*u);
    V phi=mn(cn(1,2),cn(4)*pos(z-cn(3,4)));
    V var=cn(5,1536)*f*sq(one-phi);
    if (z.h<=3*S/4 && (u+v).h<=2*S) {
        V shifted=pos((u+v)*cn(1,2)-cn(1,4));
        var=mn(var,cn(5,162)*sq(shifted)*shifted);
    }
    V varmean=cn(2,3)*pos(u-cn(1,4))*pos(cn(4)-u);
    V curvature=cn(3,4)*f*(cn(1,5)-beta);
    V oldvar=var/(one-cn(5)*beta);
    V integral=cn(4,9)*(sq(start+span)-sq(pos(start)))/f-cn(1,4)*f*u;
    const V total=integral+cn(1,4)*f*u;
    const int denominator[]={256,128,64,32,16};

      auto L=[](I a,I b) -> I {assert(a>=0&&b>=0);return checked_narrow((W(a)*b)>>40);};
      struct Panel {V minrow,maxrow,depth,top,cl,cu;};
      array<Panel,32> panel;
      for(int i=0;i<32;++i){
          V l=cn(i,32),h=cn(i+1,32);
          panel[i]={interval_max(zero,interval_max(cn(1,4)*l*span,peak-cn(4)*(one-l)*span)),
                    mn(peak,mn(cn(4)*h*span,peak-cn(1,4)*(one-h)*span)),
                    l*peak,h*peak,pos(start+l*span),pos(start+h*span)};
      }
      const I t0=max(I(0),total.l);
      const I bc=215426559424LL, be=217652937962LL, ve=272066172453LL;
      const I coef=1088264689814LL, comp=11246937961LL;
      const I cup=1088264689815LL;
      const I alpha[8]={0LL,142178227729LL,317166815704LL,537804600542LL,824633720832LL,1212696648282LL,1767072258925LL,2623834566283LL};
      const I beta8[8]={2623834566283LL,1767072258925LL,1212696648282LL,824633720832LL,537804600542LL,317166815704LL,142178227729LL,0LL};
      const I factor=L(u.l,S/48);
    
    V result;
    for(int bin=0;bin<6;bin++) {
        V min_v=bin==0?zero:cn(1,denominator[bin-1]);
        if (min_v.l>varmean.h) continue;
        V max_v=bin==5?varmean:mn(varmean,cn(1,denominator[bin]));
        V radius=cn(9,8)*f/u*root_v(max_v*cn(1,6));
        V credit=sq(pos(root_v(curvature*min_v)-root_v(oldvar)));

        I mg=0,extra=0,low=0,high=0,es[8]{};
        for(int j=0;j<32;j++){
            const auto &p=panel[j];
            const I al=max(I(0),max(p.minrow.l,p.depth.l-radius.h));
            const I ar=min(p.maxrow.h,p.top.h+radius.h);
            const I cl=p.cl.l,ch=p.cu.h;
            const I plus=max(I(0),al-ch),minus=max(I(0),cl-ar);
            const I kl=L(coef,cl),kh=checked_narrow((W(cup)*ch+S-1)>>40);
            const I up=L(5*S/4,max(I(0),al-kh)),dn=L(5*S/4,max(I(0),kl-ar));
            mg+=minus;
            extra+=min(L(comp,al),L(coef,minus));
            low+=min(L(3*S/4,cl),L(5*S/4,plus));
            high+=min(L(3*S/4,al),L(5*S/4,minus));
            for(int h=0;h<8;h++)
                es[h]+=min(L(alpha[h],al)+up,L(beta8[h],kl)+dn);
        }
        I esum=*min_element(es,es+8);
        I gs=max(L(bc,min(low,high)),L(be,esum)+L(ve,extra));
        I corr=pos(integral-f*root_v(max_v*cn(1,32))).l;
        I fast=credit.l+L(factor,gs)+L(5652230298LL,t0)+L(5594707663LL,max(L(factor,mg),corr));
        V contrib(fast,fast);
            result=(bin==0)?contrib:mn(result,contrib);
    }
    return result;
}


struct Box {
  array<V, 3> x;
  int br, dep;
};
int main(int argc,char** argv) {
  constexpr int N = 24;
  constexpr long long cap = 3000000;
  vector<Box> q;
  vector<array<I, 2>> zs = {{S / 4, 3 * S / 4},
                            {3 * S / 4, 7 * S / 8},
                            {7 * S / 8, S},
                            {S, 15 * S / 8},
                            {15 * S / 8, 4 * S}};

  if(argc!=2) return 4;
  int index=std::stoi(argv[1]);

      const int div=2, tilecount=div*div*div;
      if(index<0 || index>=80*tilecount) return 4;
      const int tile=index%tilecount;
      index/=tilecount;
      int b=index/16, j=(index/4)%4, k=index%4;
      const I step=15*(S/16);
      auto subtile=[&](I l,I h,int n) {assert((h-l)%div==0);
          return V(l+(h-l)/div*n,l+(h-l)/div*(n+1));};
      q.push_back({{subtile(zs[b][0],zs[b][1],tile/(div*div)),
                      subtile(S/4+j*step,S/4+(j+1)*step,(tile/div)%div),
                      subtile(S/4+k*step,S/4+(k+1)*step,tile%div)},b,0});
          I target=fl(-W(8)*S,100000000);
      long long count = 0, leaves = 0, mon = 0;
  int maxd = 0;
  I worst = INT64_MIN;
  auto start = chrono::steady_clock::now();
  while (!q.empty() && count < cap) {
    Box box = q.back();
    q.pop_back();
    auto x = box.x;
    int br = box.br;
    count++;
    maxd = max(maxd, box.dep);
    bool sm = br == 0 && x[1].h + x[2].h <= 2 * S;
    D y = calc(x, br, N, sm);
    I upper = y.v.h;
    array<V, 3> center;
    for (int i = 0; i < 3; i++) {
      I m = x[i].l + (x[i].h - x[i].l) / 2;
      center[i] = V(m, m);
    }
    D yc = calc(center, br, N, sm);
    V t = yc.v;
    for (int i = 0; i < 3; i++)
      t = t + y.d[i] * (x[i] - center[i]);
    upper = min(upper, t.h);
    if(upper>target) upper=(V(upper,upper)-gain(x)).h;
    if (upper <= target) {
      leaves++;
      worst = max(worst, upper);
      continue;
    }
    // No monotonicity pruning: both closed child boxes are retained.
    // Floating point is used only to choose the split coordinate, not for
    // acceptance.
    int ix = -1;
    long double best = -1;
    for (int i = 0; i < 3; i++) {
      if (x[i].h - x[i].l < 2)
        continue;
      long double score =
          (long double)(x[i].h - x[i].l) *
          max(abs((long double)y.d[i].l), abs((long double)y.d[i].h));
      if (score > best) {
        best = score;
        ix = i;
      }
    }
    if (ix < 0) {
      cerr << "FAIL point " << br << " " << double(upper) / S << " "
           << double(x[0].l) / S << " " << double(x[1].l) / S << " "
           << double(x[2].l) / S << "\n";
      return 1;
    }
    I m = x[ix].l + (x[ix].h - x[ix].l) / 2;
    auto x2 = x;
    x[ix].h = m;
    x2[ix].l = m;
    q.push_back({x, br, box.dep + 1});
    q.push_back({x2, br, box.dep + 1});
    if (count % 100000 == 0)
      cerr << count << " q=" << q.size() << " d=" << maxd << " time="
           << chrono::duration<double>(chrono::steady_clock::now() - start)
                  .count()
           << "\n";
  }
  cout << "N=" << N << " processed=" << count << " certified_leaves=" << leaves
       << " monotone=" << mon << " maxdepth=" << maxd
       << " remaining=" << q.size() << " max_certified_bound=" << worst << "/"
       << S << " target_floor=" << target << " time="
       << chrono::duration<double>(chrono::steady_clock::now() - start).count()
       << "\n";
  if (!q.empty())
    return 2;
  assert(count == 2 * leaves - 1 && worst <= target);
  return 0;
}
