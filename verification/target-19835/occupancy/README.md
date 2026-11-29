# Three time-local constraints on the slow filters of 03A

On the long 03A schedule, suppose the actual first LP and pure-column tests fail at every round for either fixed target `s=.19835` or `.19836`. Let `u,z,v` denote the head mean, buffer slope, and tail mean of the *continuous* filters used by the published reduction. Outside an initial time interval shorter than `2e-52` of the horizon, all of

    v > .26639,     u + v > .52918,     z + v > .52918

hold at each instant, on the actual common pair of matrices. In particular the corner (.25,.25,.25) fails the realizability test under these hypotheses; the point (.25,.25007,.28779) satisfies all three displayed restrictions. The cut alone has no global Nash-regret conclusion.

### Localizing the half-space estimates

Use the notation and 64-step recursion of the [uniform-time ancestry proof](../round19_profile/真实轨迹.md). Fix an observation time t after the warm-up and sample an outer lag D from a branch mixture M. Its scale probabilities μ are the normalized slow-tail weights, or an equal mixture of those weights with the head uniform measure, or an equal mixture with the buffer atom. Write E for the conditional average at times t−D, and W for the usual uniform mixture of backward branch lags. Events and bounds in this note are for a fixed deterministic trajectory; averaging only introduces these auxiliary random lags.

For b_v=(c_v−1/4)_+, put B=E b_v. Let ρ=1/4, g=3/4, ℓ=s/(1−s), Δ_v=c_v−ℓ, and η_v=1−max_j x_v C_j. Before time zero take b=Δ=0 and extend rows and best columns from the fixed initial center. The distribution of M*W^k differs from the lag drawn on its largest (slowest) sampled scale by at most binom(k+1,2)65/(63K) in total variation. Indeed, conditioning on all scale indices, removing every other geometric delay shifts the slowest law with expected total-variation cost bounded by the sum over all unordered pairs of their smaller-to-larger rate ratios. When one rate is fixed and the other uniform, the conditional expectation is at most 65/(63K) as for two uniform draws. The exact maximum-index law is bounded above on each index by (1+βk+k/K)μ, where β=1/6 for the pure tail and 1/3 in the other two cases. See [the exact density argument and the discrete-time/continuous-time transfer](second-review.md).

In particular g M*W is dominated by M up to one-step total excess at most 2/K; this is the reason for the specific outer distributions. Let d_v=r−q_v R y_R≥0 using the fixed row security opponent y_R and row security value r>s. The filter identity x_v=ρa+g(W*q)_v up to total variation ν=1e-9 implies (q_v−x_v)R y_R ≤ g(W*d)_v−d_v+ν. Applying the failed first LP to y_R, then averaging using M, gives

    ℓ Eη ≤ (1−s) EΔ + 4τ,       EΔ ≤ 1/4−ℓ+B.

The second inequality also holds on the chosen negative-time extensions. Here τ can be taken to be 1.1e-9, including the chance of an invalid earlier time. The important point is retaining the sign of the security deficit before smoothing; an unrestricted TV distance between M*W and M need not be small.

For each source time v=t−D, test all earlier first-LP separations on the same best column j_v of x_v. Write Q_k=E E_{W^k} q_{v-d} R_{j_v}. As before, the pure tests imply Q_1 ≤ 1−ℓ+e/g+boundary, with e=Eη+ν. The earlier separation at w=v−d gives q_w R_{j_v} ≥ x_w R_{j_v}+ℓ−(1−x_w C_{j_v})/4−b_w, having discarded the nonnegative term sΔ_w. Insert the anchor/filter representation of x_w, average and iterate k=1,...,64 with weights g^{k−1}. The b term now costs at most (4+16β)B plus the coupling errors (the convergent infinite weighted sums are 4 and 16). This replacement is needed because local averages of b are not translation invariant.

For completeness, the sum of the C-payoff deficits is at most H(e)=g[4−(1−e/g)^2/(1−g+e)] plus coupling and rounding costs when e≤1/4. At each v, keep the slowest of k+1 independent *inner* W-lags, holding v,j_v fixed. If the mean column deficit over their individual branches is m, the mean at the winning index is at most 1−(1−m)^{k+1}, by filling the highest indices first. This is concave in m, so Jensen applies also under the arbitrary outer average M. The anchor contribution has mean deficit a, with ρa+gm≤e. The summed expression 4ρa+g[4−(1−m)^2/(1−g(1−m))] is largest at m=e/g in this range, yielding H. Thus localization does not require j_v to be fixed across outer times.

Combining the two bounds on Q_1 and taking the most favorable e gives the necessary condition

    s+5ℓ−1 ≤ e/g + H(e)/4 + (4+16β) B + 1e−5,
    e = ((1−s)(1/4−ℓ+B)+4τ)/ℓ + ν,

whenever this upper bound for e is at most 1/4. The right-hand side increases with B. For the cap B=.0164 on the tail, or B=.0146 on either mixture, it is strictly too small. The surplus before the final 1e−5 error exceeds .00153 and .00085 respectively at s=.19835. The same caps give larger surpluses at .19836. By contradiction these are strict lower bounds on B.

### Error ledger and reproducibility

Take P=ceil(10^16/p_{K−32}) and t≥2P. Across any combination of at most 66 inner lags and the outer lag, the probability of a negative time or of reaching before the published start of the slope cap is at most 134/10^16+32(66+6)/K. This follows by excluding the top 32 branch labels, then using Markov's inequality on the remaining expected lag. Each relevant maximum-index coupling costs at most binom(66,2)65/(63K). Each ancestry step incurs at most 3ν in rounding the inner updated center and smoothing, 5τ from smoothing the bounded excess (b<4 and k≤64), 4 times the invalid-time probability, plus one additional inner-kernel error; the weights sum to at most four. The lost end of the geometric recursion costs at most g^64(1+4ℓ). The initial pure-test comparison and anchor costs are less than 8τ. Their sum is below 1e−5. The minimax correction has already been charged inside e. The loss from the clipped-raw conversion on exceptional times is less than five times their probability. Filtering at cell boundaries and moving to a point inside a cell costs less than 1.4e−10 in the long schedule. These give the three stated rounded-down bounds, and the excluded fraction 2P/T<2e−52. A cube certificate using the faces still needs to pay its own upper bound on the functional over the excluded times.

Run both rational checks from the repository root with the Python standard library.

    python -B verification/target-19835/occupancy/ledger.py
    python -B verification/target-19835/occupancy/check_faces.py
