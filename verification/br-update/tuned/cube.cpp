// Rigorous single-threshold joint-tail cube certificate for target 19853/100000.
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
  D k=w*(c(2)-c(3)*w)*c(50,99);
  D tail_FTC=sq(tail_difference)*(sq(c(1)+w)+(c(1)-c(4)*w)*(c(1)+k))
             /(c(64)*(sq(c(1)-w)-sq(w)*k));
  D F = f * a * c(1, 8) - b * c(1, 8) +
        (c(3) * sq(b + f * a) + sq(pos(b + f * a - c(2) * f)) -
         c(4) * sq(pos(b - f * a))) /
            (c(64) * f) +
        J + tail_FTC - f * sq(a) * c(1, 10) - sq(b) * c(1, 10);
  D lam =
      f * c(1, 8) +
      (c(3) * (b + f * z) + pos(b + f * z - c(2) * f) + c(4) * pos(b - f * z)) *
          c(1, 32) -
      pos(b - z) * c(1, 8) - f * z * c(1, 5);
  if (branch >= 2)
    lam = lam + f * c(1, 128) * mn(c(1), c(8) * pos(z - c(7, 8))) *
                    (c(1) + mn(c(1), c(4) * pos(b - z)));
  D ev = branch <= 1 ? c(5, 1536) : f * c(5, 6144);
  if (smallVar) {
    D p = pos((a + b) * c(1, 2) - c(1, 4));
    ev = mn(ev, c(5, 162) * sq(p) * p);
  }
  // Two-moment transfer: cost of gate-weighted mean and second moment; the same
  // head variance is weakened by a factor 1-5*qb.
  D qa = c(682393773789,257615340160000), qb=c(515628573789,322019175200000);
  lam=lam+c(-85497,2000000)*(z-b);
  lam=lam+c(-13913,10000000)*c(1);
  lam=lam+c(-31323,10000000)*(z-c(1));
  lam=lam+c(227179,5000000)*pos(z-c(1,1));
  lam=lam+c(39973,2500000)*pos(z-c(5,4));
  lam=lam+c(69119,10000000)*pos(b-c(1,1));
  lam=lam+c(-543551,10000000)*pos(b-c(5,4));
  D tail_multiplier=c(1,8)-b*c(1,80);
  tail_multiplier=tail_multiplier+c(42093,2500000)*c(1);
  tail_multiplier=tail_multiplier+c(120799,10000000)*(b-c(1));
  tail_multiplier=tail_multiplier+c(-2633,500000)*(sq(pos(b-c(1,1)+c(1,4)))-sq(pos(b-c(1,1)-c(1,4))));
  tail_multiplier=tail_multiplier+c(-2633,2000000)*(sq(pos(b-c(5,4)+c(1,4)))-sq(pos(b-c(5,4)-c(1,4))));
  tail_multiplier=tail_multiplier+c(-17653,2500000)*(sq(pos(b-c(3,2)+c(1,4)))-sq(pos(b-c(3,2)-c(1,4))));
  return F - lam * (a - z) - tail_multiplier * (z - b) +
         ev / (c(1) - c(5) * qb) + qa * (f * a + b) * c(1, 2) +
         qb * (f * sq(a) + sq(b)) * c(1, 2);
}
// Head scales in reverse cumulative-mass coordinates x. A=eta, B=(3/4)B_t.
// Everything below is fixed-point interval arithmetic. Upper bounds on gains
// are used only in optional early rejection, never in branch acceptance.
V interval_max(V a,V b){return {max(a.l,b.l),max(a.h,b.h)};}
V gain(const array<V,3>& box){
    const V one=cn(1), zero=cn(0), upper=cn(4,5), v=cn(3,4);
    const V h=box[1], tail=box[2], z=box[0];
    const V f=mn(cn(43,25),cn(1,1)+cn(1,1)*pos(z-cn(7,8))+cn(-7,20)*pos(z-cn(11,10)));
    const V b=cn(79412,400735), kk=cn(80147,80252);
    const V span=v*f*h, start=cn(3,8)*(tail-f*h), eta_max=v*f;
    V low_half{}, high_half{};
    array<V,6> losses{};
    array<V,6> il{},ir{};
    for (int j=0;j<6;j++){
        il[j]=cn(5*6,6+3*(j+1));
        ir[j]=cn(5*6,4*6-3*j);
    }
    V scale_loss{};
    for (int i=0;i<32;i++){
        const V left=cn(i,32), right=cn(i+1,32);
        const V alo=interval_max(zero,interval_max(cn(1,4)*left*span,eta_max-cn(4)*(one-left)*span));
        const V ahi=mn(eta_max,mn(cn(4)*right*span,eta_max-cn(1,4)*(one-right)*span));
        const V blo=pos(start+left*span), bhi=pos(start+right*span);
        const V aminus=pos(alo-bhi),bminus=pos(blo-ahi), common=mn(alo,blo);
        low_half=low_half+mn(cn(3,4)*blo,cn(5,4)*aminus);
        high_half=high_half+mn(cn(3,4)*alo,cn(5,4)*bminus);
        scale_loss=scale_loss+interval_max(aminus,bminus);
        for(int j=0;j<6;j++){
            const V row=common*pos(il[j]-cn(5,4))+il[j]*aminus;
            const V col=common*pos(ir[j]-cn(5,4))+ir[j]*bminus;
            losses[j]=losses[j]+mn(row,col);
        }
    }
    V uniform=losses[0];for(int j=1;j<6;j++)uniform=mn(uniform,losses[j]);
    return cn(2,3*32)*h*((one-kk)*scale_loss+kk*b*mn(low_half,high_half));
}

struct Box {
  array<V, 3> x;
  int br, dep;
};
int main() {
  constexpr int N = 24;
  constexpr long long cap = 3000000;
  vector<Box> q;
  vector<array<I, 2>> zs = {{S / 4, 3 * S / 4},
                            {3 * S / 4, 7 * S / 8},
                            {7 * S / 8, S},
                            {S, 15 * S / 8},
                            {15 * S / 8, 4 * S}};
  for (int b = 0; b < 5; b++)
    q.push_back(
        {{V(zs[b][0], zs[b][1]), V(S / 4, 4 * S), V(S / 4, 4 * S)}, b, 0});
  constexpr int target_den = 100000;
  I target = fl(-W(S), target_den);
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
    if(yc.v.l>target && (yc.v-gain(center)).l>target && (sm==(br==0 && center[1].h+center[2].h<=2*S))){
       cerr<<"rejected center "<<double(center[0].l)/S<<" "<<double(center[1].l)/S<<" "<<double(center[2].l)/S<<" "<<double(yc.v.l)/S<<" slab "<<br<<" refined "<<sm<<"\n";return 3;
    }
    V t = yc.v;
    for (int i = 0; i < 3; i++)
      t = t + y.d[i] * (x[i] - center[i]);
    upper = min(upper, t.h);
    if(upper>target)upper=(V(upper,upper)-gain(x)).h;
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
  assert(count == 2 * leaves - 5 && worst <= target);
  return 0;
}
