// Directed binary64 replay of the separated-tail threshold certificate.
// Compile with C++17, -O2 -fno-fast-math -ffp-contract=off -frounding-math.
// Every accepted box uses a closed interval or a mean-value enclosure.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <string>
#include <vector>
using namespace std;
struct I {
  double lo, hi;
  I() : lo(0), hi(0) {}
  I(double x) : lo(x), hi(x) {}
  I(double a, double b) : lo(a), hi(b) { assert(a <= b); }
};
double lower(double x) {
  assert(isfinite(x));
  return nextafter(x, -numeric_limits<double>::infinity());
}
double upper(double x) {
  assert(isfinite(x));
  return nextafter(x, numeric_limits<double>::infinity());
}
I range(I a, I b) { return {min(a.lo, b.lo), max(a.hi, b.hi)}; }
I operator+(I a, I b) { return {lower(a.lo + b.lo), upper(a.hi + b.hi)}; }
I operator-(I a, I b) { return {lower(a.lo - b.hi), upper(a.hi - b.lo)}; }
I operator*(I a, I b) {
  double p[] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
  auto bounds = minmax_element(p, p + 4);
  return {lower(*bounds.first), upper(*bounds.second)};
}
I recip(I a) {
  assert(a.lo > 0);
  return {lower(1 / a.hi), upper(1 / a.lo)};
}
I q(long long a, long long b) { return I(a) * recip(I(b)); }

// Forward-mode enclosures of the three partial derivatives.
struct A {
  I f;
  array<I, 3> g;
  A() : f(0) {}
  A(I r) : f(r) {}
  A(int n) : f(double(n)) {}
};
A parameter(I r, int i) {
  A v(r);
  v.g[i] = 1;
  return v;
}
A operator+(A x, A y) {
  A v(x.f + y.f);
  for (int i = 0; i < 3; i++)
    v.g[i] = x.g[i] + y.g[i];
  return v;
}
A operator-(A x, A y) {
  A v(x.f - y.f);
  for (int i = 0; i < 3; i++)
    v.g[i] = x.g[i] - y.g[i];
  return v;
}
A operator*(A x, A y) {
  A v(x.f * y.f);
  for (int i = 0; i < 3; i++)
    v.g[i] = x.g[i] * y.f + y.g[i] * x.f;
  return v;
}
A operator/(A x, A y) {
  I inv = recip(y.f);
  A v(x.f * inv);
  for (int i = 0; i < 3; i++)
    v.g[i] = (x.g[i] - v.f * y.g[i]) * inv;
  return v;
}
A positive(A x) {
  if (x.f.hi <= 0)
    return A(0);
  if (x.f.lo >= 0)
    return x;
  A v(I(0, x.f.hi));
  for (int i = 0; i < 3; i++)
    v.g[i] = range(0, x.g[i]);
  return v;
}
A minof(A x, A y) {
  if (x.f.hi <= y.f.lo)
    return x;
  if (y.f.hi <= x.f.lo)
    return y;
  A v(I(min(x.f.lo, y.f.lo), min(x.f.hi, y.f.hi)));
  for (int i = 0; i < 3; i++)
    v.g[i] = range(x.g[i], y.g[i]);
  return v;
}
A square(A x) {
  double a = x.f.lo * x.f.lo, b = x.f.hi * x.f.hi;
  A v(I((x.f.lo <= 0 && x.f.hi >= 0) ? 0 : lower(min(a, b)), upper(max(a, b))));
  for (int i = 0; i < 3; i++)
    v.g[i] = I(2) * x.f * x.g[i];
  return v;
}

struct Config {
  I delta, threshold, first_slope, gate_knot, final_slope, cap, huber_width, gamma;
  array<I,22> c;
  array<bool,22> use;
};

Config read_config(const char *path) {
  ifstream in(path);
  if (!in) { fprintf(stderr, "Cannot open %s\n", path); exit(1); }
  Config c;
  int n, d;
  auto next = [&]() -> I {
    if (!(in >> n >> d) || d <= 0) { fprintf(stderr, "Malformed rational\n"); exit(1); }
    return n ? q(n,d) : I(0);
  };
  c.delta=next(); c.threshold=next();
  c.first_slope=next(); c.gate_knot=next(); c.final_slope=next(); c.cap=next();
  c.huber_width=next(); c.gamma=next(); assert(c.gamma.lo>1.0/48);
  assert(c.huber_width.lo>0 && c.first_slope.lo>=0 && c.final_slope.lo>=0 &&
         c.gate_knot.lo>.875 && c.cap.lo>1);
  for (int i=0;i<22;i++) { c.c[i]=next(); c.use[i]=n!=0; }
  string extra;
  if(in >> extra) { fprintf(stderr, "Trailing argument %s\n",extra.c_str()); exit(1); }
  return c;
}
#ifndef HINGE_PANELS
#define HINGE_PANELS 24
#endif
const int divisions = HINGE_PANELS;
A evaluate(const array<I,3>& X, int slab, bool refined, const Config& c) {
  A z=parameter(X[0],0), h=parameter(X[1],1), t=parameter(X[2],2);
  A gate_from(I(0x1.c000000000000p-1,0x1.c000000000000p-1)), gate_knot(c.gate_knot);
  A lower_segment=minof(positive(z-gate_from),gate_knot-gate_from);
  A f=minof(A(c.cap),1+A(c.first_slope)*lower_segment+A(c.final_slope)*positive(z-gate_knot));
  A P = t + f * h - 2 * f, Q = t - f * h;
  // Eight times J is the integral of a convex hinge. Retain the original
  // normalization of (4.4), and combine the factors of 1/2 only at the end.
  A sum;
  if (P.f.hi <= 0 && Q.f.hi <= 0)
    sum = 0;
  else if (P.f.lo >= 0 && Q.f.lo >= 0)
    sum = (P + Q) / 32;
  else {
    sum = (positive(P) + positive(Q)) / 2;
    for (int j = 1; j < divisions; j++)
      sum = sum + positive(((divisions - j) * P + j * Q) / divisions);
    sum = sum / (16 * divisions);
  }
  A difference = positive(t - h);
  A w=minof(A(I(0x1.0000000000000p-2,0x1.0000000000000p-2)),difference/(4*t)), k=w*(2-3*w)/(12*A(c.gamma));
  A tail_charge=square(difference)*(square(1+w)+(1-4*w)*(1+k))/(64*(square(1-w)-square(w)*k));
  A F =
      (f * h - t) / 8 +
      (3 * square(t + f * h) + square(positive(P)) - 4 * square(positive(Q))) /
          (64 * f) +
      sum + A(I(0x1.fac342b12c3c5p-1,0x1.fac342b12c3c6p-1))*tail_charge - (f * square(h) + square(t)) / 10;
  A kink = f * minof(1, 8 * positive(z - A(I(0x1.c000000000000p-1,0x1.c000000000000p-1)))) *
           (1 + minof(1, 4 * positive(t - z))) / 128;
  A Lambda = f / 8 +
             (3 * (t + f * z) + positive(t + f * z - 2 * f) +
              4 * positive(t - f * z)) /
                 32 -
             positive(t - z) / 8 - f * z / 5 + kink;
  A W = slab <= 1 ? A(I(0x1.aaaaaaaaaaaaap-9,0x1.aaaaaaaaaaaabp-9)) : 5 * f / 6144;
  if (slab==1) W=W*square(1-minof(A(I(0x1.0000000000000p-1,0x1.0000000000000p-1)),4*positive(z-A(I(0x1.8000000000000p-1,0x1.8000000000000p-1)))));
  if (refined) {
    A d = positive((h + t) / 2 - A(I(0x1.0000000000000p-2,0x1.0000000000000p-2)));
    W = minof(W, 5 * square(d) * d / 162);
  }
  A d(c.delta);
  A s=A(I(0x1.9999999999999p-3,0x1.999999999999ap-3))-d;
  A r1(I(0x1.0cb295e9e1b08p-9,0x1.0cb295e9e1b09p-9)),r2(I(0x1.e0e83be78fcb2p-9,0x1.e0e83be78fcb3p-9));
  A head(c.c[1]), tail(c.c[3]);
  if(c.use[0]) head=head+A(c.c[0])*(z-t);
  if(c.use[2]) head=head+A(c.c[2])*(z-1);
  if(c.use[4]) tail=tail+A(c.c[4])*(t-1);
  for(int j=0;j<5;j++) {
    A knot(q(4+j,4));
    if(c.use[5+j]) head=head+A(c.c[5+j])*positive(z-knot);
    if(c.use[10+j]) head=head+A(c.c[10+j])*positive(t-knot);
    if(c.use[17+j]) {
      A width(c.huber_width), gap=t-knot;
      A spline=(square(positive(gap+width/2))-square(positive(gap-width/2)))/(2*width);
      tail=tail+A(c.c[17+j])*spline;
    }
  }
  if(c.use[15]) head=head+A(c.c[15])*positive(t-z);
  if(c.use[16]) head=head+A(c.c[16])*minof(1,4*positive(t-z));
  head=head+A(I(0x1.1e5db918bae1ep-11,0x1.1e5db918bae1fp-11))*positive(minof((z-A(I(0x1.0000000000000p-1,0x1.0000000000000p-1)))/A(I(0x1.8000000000000p-3,0x1.8000000000000p-3)),(A(I(0x1.a000000000000p-1,0x1.a000000000000p-1))-z)/A(I(0x1.0000000000000p-3,0x1.0000000000000p-3))))*positive(minof((t-A(I(0x1.0000000000000p-1,0x1.0000000000000p-1)))/A(I(0x1.8000000000000p-3,0x1.8000000000000p-3)),(A(I(0x1.a000000000000p-1,0x1.a000000000000p-1))-t)/A(I(0x1.0000000000000p-3,0x1.0000000000000p-3))));
  head=head+A(I(0x1.550ca1cef240fp-8,0x1.550ca1cef2410p-8))*positive(minof((z-A(I(0x1.1000000000000p+0,0x1.1000000000000p+0)))/A(I(0x1.8000000000000p-3,0x1.8000000000000p-3)),(A(I(0x1.8000000000000p+0,0x1.8000000000000p+0))-z)/A(I(0x1.0000000000000p-2,0x1.0000000000000p-2))))*positive(minof((t-A(I(0x1.4000000000000p+0,0x1.4000000000000p+0)))/A(I(0x1.0000000000000p-2,0x1.0000000000000p-2)),(A(I(0x1.0000000000000p+1,0x1.0000000000000p+1))-t)/A(I(0x1.0000000000000p-1,0x1.0000000000000p-1))));
  return F - (Lambda + head) * (h - z) -
         (A(I(0x1.0000000000000p-3,0x1.0000000000000p-3)) - t / 80 + tail) * (z - t) + W / (1 - 5 * r2) +
         (r1 * (f * h + t) + r2 * (f * square(h) + square(t))) / 2;
}

I pmax(I a,I b) {return I(max(a.lo,b.lo),max(a.hi,b.hi));}
I pmin(I a,I b) {return I(min(a.lo,b.lo),min(a.hi,b.hi));}

// The returned interval encloses a certified lower surrogate for the true gain.
I fallback_gain(const array<I,3>& X,const Config& c) {
  return I(0);

}

I root_i(I a) {
  return I(a.lo<=0?0:lower(sqrt(a.lo)),a.hi<=0?0:upper(sqrt(a.hi)));
}
I squared(I a) {
  return square(A(a)).f;
}
I common_gain(const array<I,3>& X, const Config& c) {
  I z=X[0],u=X[1],v=X[2], zero(0),one(1);
  I f=pmin(c.cap,one+c.first_slope*pmin(pmax(zero,z-I(0x1.c000000000000p-1,0x1.c000000000000p-1)),c.gate_knot-I(0x1.c000000000000p-1,0x1.c000000000000p-1))
                 +c.final_slope*pmax(zero,z-c.gate_knot));
  I s=I(0x1.9999999999999p-3,0x1.999999999999ap-3)-c.delta;
  I scale=I(0x1.0000000000000p+0,0x1.0000000000000p+0),col=I(0x1.fac342b12c3c5p-1,0x1.fac342b12c3c6p-1), b=I(0x1.956902275696ap-3,0x1.956902275696bp-3), beta=I(0x1.e0e83be78fcb2p-9,0x1.e0e83be78fcb3p-9);
  I m=I(0x1.8000000000000p-1,0x1.8000000000000p-1)*f,L=m*u,t0=I(0x1.8000000000000p-2,0x1.8000000000000p-2)*(v-f*u);
  I shape=pmin(I(0x1.0000000000000p-1,0x1.0000000000000p-1),I(4)*pmax(zero,z-I(0x1.8000000000000p-1,0x1.8000000000000p-1)));
  I oldvar=I(0x1.aaaaaaaaaaaaap-9,0x1.aaaaaaaaaaaabp-9)*f*squared(one-shape);
  if (z.hi<=.75 && (u+v).hi<=2) {
    I d=pmax(zero,(u+v)*I(0x1.0000000000000p-1,0x1.0000000000000p-1)-I(0x1.0000000000000p-2,0x1.0000000000000p-2));
    oldvar=pmin(oldvar,I(0x1.f9add3c0ca458p-6,0x1.f9add3c0ca459p-6)*d*d*d);
  }
  oldvar=oldvar*recip(one-I(5)*beta);
  I varcap=I(0x1.5555555555555p-1,0x1.5555555555556p-1)*pmax(zero,u-I(0x1.0000000000000p-2,0x1.0000000000000p-2))*pmax(zero,I(4)-u);
  I penalty=I(0x1.8000000000000p-1,0x1.8000000000000p-1)*f*(I(0x1.9999999999999p-3,0x1.999999999999ap-3)-beta);
  I signedsum=I(0x1.c71c71c71c71cp-2,0x1.c71c71c71c71dp-2)*recip(f)*(squared(t0+L)-squared(pmax(zero,t0)))-I(0x1.0000000000000p-2,0x1.0000000000000p-2)*f*u;
  I signedneg=pmax(zero,signedsum);
  I vtotal=signedsum+I(0x1.0000000000000p-2,0x1.0000000000000p-2)*f*u;
  signedsum=pmax(signedsum,zero-signedsum);
  I final;
  for(int k=0;k<6;++k) {
    I a=k?q(1,512>>k):zero;
    if(a.lo>varcap.hi)continue;
    I bnd=k<5?pmin(varcap,q(1,256>>k)):varcap;
    I radius=I(0x1.2000000000000p+0,0x1.2000000000000p+0)*f*recip(u)*root_i(I(0x1.5555555555555p-3,0x1.5555555555556p-3)*bnd);
    I rms=squared(pmax(zero,root_i(penalty*a)-root_i(oldvar)));
    I etaSum[8],lsum,rsum,mag,minus,extra;
    for(int i=0;i<32;i++) {
      I l=q(i,32),r=q(i+1,32),dl=pmax(zero,t0+l*L),dr=pmax(zero,t0+r*L);
      I left=pmax(pmax(zero,m*r*I(0)+I(0x1.0000000000000p-2,0x1.0000000000000p-2)*l*L),pmax(m-I(4)*(one-l)*L,m*l-radius));
      I right=pmin(pmin(m,I(4)*r*L),pmin(m-I(0x1.0000000000000p-2,0x1.0000000000000p-2)*(one-r)*L,m*r+radius));
      I e=pmax(zero,left-dr),d=pmax(zero,dl-right);
      mag=mag+pmax(e,d); minus=minus+d;
I pl=scale*left,ph=scale*right,ql=col*dl,qh=col*dr;
      I dplus=pmax(zero,pl-qh),dminus=pmax(zero,ql-ph);
      extra=extra+pmin((scale-col)*left,col*d);
 etaSum[0]=etaSum[0]+pmin(I(0x0.0p+0,0x0.0p+0)*pl+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dplus,I(0x1.31745d1745d17p+1,0x1.31745d1745d18p+1)*ql+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dminus);
 etaSum[1]=etaSum[1]+pmin(I(0x1.08d3dcb08d3dcp-3,0x1.08d3dcb08d3ddp-3)*pl+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dplus,I(0x1.9b6db6db6db6dp+0,0x1.9b6db6db6db6ep+0)*ql+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dminus);
 etaSum[2]=etaSum[2]+pmin(I(0x1.2762762762762p-2,0x1.2762762762763p-2)*pl+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dplus,I(0x1.1a5a5a5a5a5a5p+0,0x1.1a5a5a5a5a5a6p+0)*ql+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dminus);
 etaSum[3]=etaSum[3]+pmin(I(0x1.f4de9bd37a6f4p-2,0x1.f4de9bd37a6f5p-2)*pl+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dplus,I(0x1.8000000000000p-1,0x1.8000000000000p-1)*ql+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dminus);
 etaSum[4]=etaSum[4]+pmin(I(0x1.8000000000000p-1,0x1.8000000000000p-1)*pl+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dplus,I(0x1.f4de9bd37a6f4p-2,0x1.f4de9bd37a6f5p-2)*ql+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dminus);
 etaSum[5]=etaSum[5]+pmin(I(0x1.1a5a5a5a5a5a5p+0,0x1.1a5a5a5a5a5a6p+0)*pl+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dplus,I(0x1.2762762762762p-2,0x1.2762762762763p-2)*ql+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dminus);
 etaSum[6]=etaSum[6]+pmin(I(0x1.9b6db6db6db6dp+0,0x1.9b6db6db6db6ep+0)*pl+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dplus,I(0x1.08d3dcb08d3dcp-3,0x1.08d3dcb08d3ddp-3)*ql+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dminus);
 etaSum[7]=etaSum[7]+pmin(I(0x1.31745d1745d17p+1,0x1.31745d1745d18p+1)*pl+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dplus,I(0x0.0p+0,0x0.0p+0)*ql+I(0x1.4000000000000p+0,0x1.4000000000000p+0)*dminus);
      lsum=lsum+pmin(I(0x1.8000000000000p-1,0x1.8000000000000p-1)*dl,I(0x1.4000000000000p+0,0x1.4000000000000p+0)*e);
      rsum=rsum+pmin(I(0x1.8000000000000p-1,0x1.8000000000000p-1)*left,I(0x1.4000000000000p+0,0x1.4000000000000p+0)*d);
    }
    I mult=I(0x1.5555555555555p-6,0x1.5555555555556p-6)*u,clip=pmax(zero,signedsum-f*root_i(I(0x1.0000000000000p-5,0x1.0000000000000p-5)*bnd));
    I g=rms+(one-scale)*pmax(mult*mag,clip)+mult*pmax(b*col*pmin(lsum,rsum),b*pmin(pmin(pmin(pmin(pmin(pmin(pmin(etaSum[0],etaSum[1]),etaSum[2]),etaSum[3]),etaSum[4]),etaSum[5]),etaSum[6]),etaSum[7])+I(0x1.fac342b12c3c5p-3,0x1.fac342b12c3c6p-3)*extra)+I(0x1.50e6309ac4505p-8,0x1.50e6309ac4506p-8)*vtotal+I(0x1.4d7876cf1d83bp-8,0x1.4d7876cf1d83cp-8)*pmax(mult*minus,pmax(zero,signedneg-f*root_i(I(0x1.0000000000000p-5,0x1.0000000000000p-5)*bnd)));
    final=k?pmin(final,g):g;
  }
  return final;
}


struct Box {
  array<I, 3> x;
  int slab;
};
int main(int argc, char **argv) {
  static_assert(numeric_limits<double>::is_iec559 &&
                numeric_limits<double>::digits == 53);
  static_assert(FLT_RADIX == 2 && FLT_EVAL_METHOD == 0);
  assert(fegetround() == FE_TONEAREST);
  volatile double tiniest = nextafter(0.0, 1.0);
  volatile double twice = tiniest + tiniest;
  assert(tiniest > 0 && twice > tiniest && twice / 2 == tiniest);
  if(argc!=3) { fprintf(stderr,"Usage: binary_separated cfg.txt\n"); return 1; }
  const Config c=read_config(argv[1]);
  vector<Box> remaining;
  double separators[] = {.25, .75, .875, 1, 2, 4};

  int job=atoi(argv[2]); assert(0<=job && job<80);
  const int slab=job/16, u=(job%16)/4, v=job%4;
  double grid[]={.25,.75,1.125,1.625,4.};
  remaining.push_back({{I(separators[slab],separators[slab+1]), I(grid[u],grid[u+1]),I(grid[v],grid[v+1])},slab});
  uint64_t leaves = 0, visited = 0;
  double worst = -1e10;
  while (!remaining.empty()) {
    Box b = remaining.back();
    remaining.pop_back();
    if (++visited > 3000000) {
      fprintf(stderr, "Box limit exhausted\n");
      return 2;
    }
    bool refined = b.slab == 0 && (b.x[1] + b.x[2]).hi <= 2;
    A v = evaluate(b.x, b.slab, refined, c);
    array<I, 3> center;
    for (int j = 0; j < 3; j++)
      center[j] = (b.x[j].lo + b.x[j].hi) / 2;
    I value = evaluate(center, b.slab, refined, c).f;
    bool point_refined=b.slab==0 && (center[1]+center[2]).hi <= 2;
    if(value.lo > c.threshold.hi && (value-common_gain(center,c)).lo > c.threshold.hi && point_refined==refined &&
       center[0].lo > separators[b.slab] && center[0].hi < separators[b.slab+1]) {
      fprintf(stderr,"Trapezoidal surrogate above bound at (%.16g,%.16g,%.16g), lower %.16g\n",
              center[0].lo, center[1].lo, center[2].lo, value.lo);
      return 7;
    }
    int split = 0;
    double priority = -1;
    for (int j = 0; j < 3; j++) {
      value = value + v.g[j] * (b.x[j] - center[j]);
      double width = b.x[j].hi - b.x[j].lo;
      double score = width * (0.025 + max(abs(v.g[j].lo), abs(v.g[j].hi)));
      if (score > priority) {
        priority = score;
        split = j;
      }
    }
    double endpoint = min(v.f.hi, value.hi);
    if(endpoint>c.threshold.lo){double base=endpoint; endpoint=(I(base)-fallback_gain(b.x,c)).hi; if(endpoint>c.threshold.lo) endpoint=(I(base)-common_gain(b.x,c)).hi;}
    if (endpoint <= c.threshold.lo) {
      leaves++;
      worst = max(worst, endpoint);
      continue;
    }
    double cut = center[split].lo;
    if (!(b.x[split].lo < cut && cut < b.x[split].hi)) {
      fprintf(stderr, "Uncertified precision-limited box centered at (%.17g, %.17g, %.17g), upper %.17g, slab %d, refined %d\n",center[0].lo,center[1].lo,center[2].lo,endpoint,b.slab,refined);
      return 3;
    }
    Box other = b;
    other.x[split].lo = cut;
    b.x[split].hi = cut;
    remaining.push_back(other);
    remaining.push_back(b);
  }
  assert(visited == 2 * leaves - 1);
  printf("binary64-nextafter, N=%d nodes=%llu leaves=%llu worst=%.17g "
         "target=%.17g\n",
         divisions, (unsigned long long)visited, (unsigned long long)leaves,
         worst, c.threshold.lo);
  return 0;
}


