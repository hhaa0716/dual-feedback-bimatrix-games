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
I q(int a, int b) { return I(a) * recip(I(b)); }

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
  A gate_from(q(7,8)), gate_knot(c.gate_knot);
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
  A w=minof(A(q(1,4)),difference/(4*t)), k=w*(2-3*w)/(12*A(c.gamma));
  A tail_charge=square(difference)*(square(1+w)+(1-4*w)*(1+k))/(64*(square(1-w)-square(w)*k));
  A F =
      (f * h - t) / 8 +
      (3 * square(t + f * h) + square(positive(P)) - 4 * square(positive(Q))) /
          (64 * f) +
      sum + tail_charge - (f * square(h) + square(t)) / 10;
  A kink = f * minof(1, 8 * positive(z - A(q(7, 8)))) *
           (1 + minof(1, 4 * positive(t - z))) / 128;
  A Lambda = f / 8 +
             (3 * (t + f * z) + positive(t + f * z - 2 * f) +
              4 * positive(t - f * z)) /
                 32 -
             positive(t - z) / 8 - f * z / 5 + kink;
  A W = slab <= 1 ? A(q(5, 1536)) : 5 * f / 6144;
  if (slab==1) W=W*square(1-minof(A(q(1,2)),4*positive(z-A(q(3,4)))));
  if (refined) {
    A d = positive((h + t) / 2 - A(q(1, 4)));
    W = minof(W, 5 * square(d) * d / 162);
  }
  A d(c.delta);
  A s=A(q(1,5))-d;
  A lo=s/(1-s), deficit=s*(A(q(1,4))-lo);
  A scale=A(q(7,4))/(2-lo), delta=A(q(1,5))-scale*s;
  A M=1/s-A(q(5,4)); A charge=scale*deficit/(M-A(q(1,4))); A r1=A(q(5,4))*delta+M*charge;
  A r2=delta-charge;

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
  return F - (Lambda + head) * (h - z) -
         (A(q(1, 8)) - t / 80 + tail) * (z - t) + W / (1 - 5 * r2) +
         (r1 * (f * h + t) + r2 * (f * square(h) + square(t))) / 2;
}

I pmax(I a,I b) {return I(max(a.lo,b.lo),max(a.hi,b.hi));}
I pmin(I a,I b) {return I(min(a.lo,b.lo),min(a.hi,b.hi));}

// The returned interval encloses a certified lower surrogate for the true gain.
I fallback_gain(const array<I,3>& X,const Config& c) {
  I z=X[0],h=X[1],t=X[2], knot=q(7,8), v=q(3,4), d=c.delta;
  I f=pmin(c.cap,I(1)+c.first_slope*pmin(pmax(I(0),z-knot),c.gate_knot-knot)
           +c.final_slope*pmax(I(0),z-c.gate_knot));
  I low=q(3,8)*(t-f*h), span=v*f*h, amax=v*f;
  I b=q(4,5)*(q(1,5)-d)*recip(q(4,5)+d);
  I scale= q(7,4)*recip(I(2)-q(5,4)*b);
  I small(0),large(0),normal(0);
  constexpr int n=32;
  for(int k=0;k<n;k++){
    I l=q(k,n),r=q(k+1,n);
    I bl=pmax(I(0),low+l*span),br=pmax(I(0),low+r*span);
    I al=pmax(I(0),pmax(q(1,4)*l*span,amax-4*(I(1)-l)*span));
    I ar=pmin(amax,pmin(4*r*span,amax-q(1,4)*(I(1)-r)*span));
    I ab=pmax(I(0),al-br), ba=pmax(I(0),bl-ar);
    small=small+pmin(v*bl,q(5,4)*ab);
    large=large+pmin(v*al,q(5,4)*ba);
    normal=normal+pmax(ab,ba);
  }
  return q(2,3*n)*h*((I(1)-scale)*normal+b*scale*pmin(small,large));
}

I root_i(I a) {
  return I(a.lo<=0?0:lower(sqrt(a.lo)),a.hi<=0?0:upper(sqrt(a.hi)));
}
I squared(I a) {
  return square(A(a)).f;
}
I common_gain(const array<I,3>& X, const Config& c) {
  I z=X[0],u=X[1],v=X[2], zero(0),one(1);
  I f=pmin(c.cap,one+c.first_slope*pmin(pmax(zero,z-q(7,8)),c.gate_knot-q(7,8))
                 +c.final_slope*pmax(zero,z-c.gate_knot));
  I s=q(1,5)-c.delta;
  I scale=q(7,4)*recip(I(2)-s*recip(one-s)), b=q(4,5)*s*recip(one-s);
  I clipped=s*(q(1,4)-s*recip(one-s)), end=recip(s)-q(5,4);
  I beta=q(1,5)-scale*s-scale*clipped*recip(end-q(1,4));
  I m=q(3,4)*f,L=m*u,t0=q(3,8)*(v-f*u);
  I shape=pmin(q(1,2),I(4)*pmax(zero,z-q(3,4)));
  I oldvar=q(5,1536)*f*squared(one-shape);
  if (z.hi<=.75 && (u+v).hi<=2) {
    I d=pmax(zero,(u+v)*q(1,2)-q(1,4));
    oldvar=pmin(oldvar,q(5,162)*d*d*d);
  }
  oldvar=oldvar*recip(one-I(5)*beta);
  I varcap=q(2,3)*pmax(zero,u-q(1,4))*pmax(zero,I(4)-u);
  I penalty=q(3,4)*f*(q(1,5)-beta);
  I signedsum=q(4,9)*recip(f)*(squared(t0+L)-squared(pmax(zero,t0)))-q(1,4)*f*u;
  signedsum=pmax(signedsum,zero-signedsum);
  I final;
  for(int k=0;k<6;++k) {
    I a=k?q(1,512>>k):zero;
    if(a.lo>varcap.hi)continue;
    I bnd=k<5?pmin(varcap,q(1,256>>k)):varcap;
    I radius=q(9,8)*f*recip(u)*root_i(q(1,6)*bnd);
    I rms=squared(pmax(zero,root_i(penalty*a)-root_i(oldvar)));
    I lsum,rsum,mag;
    for(int i=0;i<32;i++) {
      I l=q(i,32),r=q(i+1,32),dl=pmax(zero,t0+l*L),dr=pmax(zero,t0+r*L);
      I left=pmax(pmax(zero,m*r*I(0)+q(1,4)*l*L),pmax(m-I(4)*(one-l)*L,m*l-radius));
      I right=pmin(pmin(m,I(4)*r*L),pmin(m-q(1,4)*(one-r)*L,m*r+radius));
      I e=pmax(zero,left-dr),d=pmax(zero,dl-right);
      mag=mag+pmax(e,d);
      lsum=lsum+pmin(q(3,4)*dl,q(5,4)*e);
      rsum=rsum+pmin(q(3,4)*left,q(5,4)*d);
    }
    I mult=q(1,48)*u,clip=pmax(zero,signedsum-f*root_i(q(1,32)*bnd));
    I g=rms+(one-scale)*pmax(mult*mag,clip)+mult*b*scale*pmin(lsum,rsum);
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
  if(argc!=2) { fprintf(stderr,"Usage: binary_separated cfg.txt\n"); return 1; }
  const Config c=read_config(argv[1]);
  vector<Box> remaining;
  double separators[] = {.25, .75, .875, 1, 2, 4};
  for (int i = 0; i < 5; i++)
    remaining.push_back(
        {{I(separators[i], separators[i + 1]), I(.25, 4), I(.25, 4)}, i});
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
  assert(visited == 2 * leaves - 5);
  printf("binary64-nextafter, N=%d nodes=%llu leaves=%llu worst=%.17g "
         "target=%.17g\n",
         divisions, (unsigned long long)visited, (unsigned long long)leaves,
         worst, c.threshold.lo);
  return 0;
}


