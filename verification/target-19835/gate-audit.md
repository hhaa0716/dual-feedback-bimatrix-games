# Gate and finite-horizon audit at 0.19836

Set the reference target to \(r=1/5\), the true target to \(s=4959/25000\), and use the published long schedule. The three-variable function has a modified gate

\[
 f(z)=\min\{43/25,\;1+(9/10)(z-7/8)_+-(1/5)(z-269/250)_+\}.
\]

The slopes on its nonconstant pieces are \(9/10\) and \(7/10\). Thus \(1\le f\le9/5\), its Lipschitz constant is at most one, and \(f=1\) throughout \(z\le7/8\). These are exactly the gate properties used in the proof of the finite-horizon reduction in the published `paper-en/cross-round/certificate.tex`. In particular \(\operatorname{Lip}(zf)\le29/5\); writing \((z-2)f=zf-2f\) gives the stated \(39/5\) bound. The piecewise variance coefficient \(\theta=\min(1/2,4(z-3/4)_+)\) changes only where \(f=1\), so \(\operatorname{Lip}(\theta f)\le4\). The formula for \(\Lambda_0\) and its termwise norm/Lipschitz bounds remain valid with the new gate. Its two-coordinate bounds depend only on these gate properties and the domain. On the fast scales the coefficient in parentheses in \(H_i^{(1)}\) has magnitude at most \(1/2\), so the new coefficient is at most \(3/8\)-Lipschitz. No differentiability at the breakpoints is used. The public Lean development proves the original concrete gate.

The post-warm-up raw-slope improvement in the replay here is the published \(3/20\), valid uniformly for \(s\ge.198\). The later .15922 improvement was derived using the lower bound \(s\ge .19845\) and cannot simply be substituted. The selected potential coefficients are those in `parameters.json` added to the public 22 coefficients in units of \(10^{-7}\). The exploratory curvature parameter .115 was lowered by \(10^{-6}\) for this replay. The recomputed curvature is \(-27171515863121943/118137264190000000<-2(0.114999)\). The potential curvature is checked over the original full interval; a pointwise lower bound on the tail aggregate does not constrain the individual tail branch states used in the Jensen step.

By the separate time-local ancestry estimate, after an initial fraction less than \(2\times10^{-52}\) we have (v>.26639). Therefore it suffices to certify \(v\ge17/64=.265625\) at the last, pointwise step. On the early interval use the crude upper bound \(\mathcal H<100\), without restricting the state. To see it, the first and second positive terms of \(F\) are at most (1) and (9), respectively, since (f u+v<12). The trapezoidal term is below (1), and the tail expression is below (2) since \(d<4,\ w\le1/4,\ k<1/4\). The absolute multipliers for the head and tail differences are bounded by \(5+M_P\) and \(1/8+M_Q\), with each difference less than (4) in absolute value. The variance correction is below .01 because (B<.1). The two positive moment terms are bounded by \(6A+24B\). All remaining corrections only reduce this upper bound. The parameter audit verifies \(M_P,M_Q<2\) and directly sums these estimates to less than (37). Against a certified post-warm-up ceiling of \(-8\times10^{-8}\), the time cost of this early fraction, including the lost negative margin, is at most \((100+8\times10^{-8})2\times10^{-52}\). The combined finite-horizon and initialization allowance rounds to \(5.47217\times10^{-8}\).

The following command checks all these scalar conditions, regenerates the three fixed-point gate formulas independently of the configurable binary64 source, replaces the third coordinate's lower endpoint of each initial box by the exact dyadic number (17/64), and replays both covers. A successful cover must reach all its closed leaves. Counts and maxima are read back from each process. Whole-cover status is recorded in `run36.log`.

    python -B cross29_gateverify/check.py cross29_gateverify/parameters.json --mode both

The public sources used by the two engines and the auxiliary time/curvature ledger are hash-checked at launch. The ancestry proof and its rational constant checks are in [cross29_occup](../cross29_occup/README.md).

### Computation on the neighborhood of the original obstruction

For the configuration in `parameters.json`, both engines completed the restricted cover over \(1/4\le z,u\le13/32\) and \(17/64\le v\le13/32\). The dyadic endpoints are represented exactly. The fixed-point engine closed 1,254 leaves with a largest upper bound of \(-104629/2^{40}\). The binary64 engine closed 1,299 leaves with a largest upper bound of \(-9.9322686392573891\times10^{-8}\). This controls the entire low-slope region reached after warm-up. The same configuration fails the full post-warm-up cover. Floating-point discovery finds a positive point on the separate face \(z=v=1.25,\ u\approx0.834\). The two programs' outputs are in [low36.log](low36.log) and [run36.log](run36.log), respectively.

    python -B cross29_gateverify/check.py cross29_gateverify/parameters.json --mode both --low-box

### Independent replays of the revised global candidates

The revised candidates [correct35.json](../cross29_tune/correct35.json) and [correct36b.json](../cross29_tune/correct36b.json) both use slopes \(47/50\) and \(7/10\), with middle knot \(53/50\) and the same cap \(43/25\). The preceding gate argument applies with these revised constants. The cut and curvature parameter in this independent implementation remain \(3/20\) and \(0.114999\). For \(s=.19836\) we obtain \(\sup\Phi''=-13585763838424181/59068632095000000\), a finite and initialization allowance below \(5.471946\times10^{-8}\), and \(\mathcal H<37\) during warm-up. For \(s=.19835\) the corresponding quantities are \(-17390544541465721/75611318110000000\), \(5.473949\times10^{-8}\), and \(37\). Both exact curvatures are strictly below \(-2\gamma\).

    python -B cross29_gateverify/check.py cross29_tune/correct35.json --s .19835 --mode both
    python -B cross29_gateverify/check.py cross29_tune/correct36b.json --s .19836 --mode both

See the independent whole-domain replay logs for [0.19835](correct35.log) and [0.19836](correct36b.log). The positive margin in each case requires including the localized ancestry argument; these replay programs certify the entire final three-variable domain \(z,u\in[1/4,4]\), \(v\in[17/64,4]\).
