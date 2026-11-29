# Finite prefix and uniform cap for the official 0.19835 certificate

The configuration [correct35.json](../cross29_tune/correct35.json) uses \(s=3967/20000,\ r=1/5,\ \gamma=23/200\), the published cap \(43/25\), and gate slopes \(47/50,7/10\) with middle knot \(53/50\). Its mean multiplier is zero. The raw-slope cut is \(1591/10000\). The post-warm-up cube uses \(v\ge53/200=0.265\). The necessary local constraint gives \(v>0.26639\). Throughout the time interval the three coordinates are at least \(1/4\) and at most \(4\).

Write \(f\) for the gate and \(M_P,M_Q\) for the absolute bounds on the potentials. Both are less than two. The head and tail term multipliers in absolute value are at most \(5+M_P\) and \(1/8+M_Q\). The coordinate differences have magnitude below four. For the upper bound on \(F\), the signed linear term is below 1, the positive squared part is at most 9 because \(v+fu<12\), the convex trapezoid is below 1, and the tail term is below 2 by \(d<4,\ w,k\le1/4\). Dropping negative payoff credits, the complete function has the upper bound

\[
  13+4(5+M_P)+4(1/8+M_Q)+1/100+6A+24B<37.
\]

For an absolute cap as well, \(F>-6\) by dropping its positive terms and bounding the other three using \(f\le9/5\). The common-weight and unconditional improvement terms are nonnegative. In every panel \(0\le a^\pm\le3f/4<2\), \(0\le d^\pm\le(3/8)(v+fu)<9/2\). Thus the magnitude per panel is at most 5 and each half-weight alternative is at most \(5\cdot5/4\). The variance refinement takes a minimum across variance bins. Its first bin is always present, with zero lower variance endpoint and zero quadratic credit. The additional absolute signed normalization term is at most \((4/9)2(9/2)^2+9/5\), directly by the signed-sum formula and \(f\ge1\). The weight of all panels is \(2u/3\le8/3\). Therefore either subtracted credit is at most

\[
 C=\max\big\{(8/3)5,\ (4/9)2(9/2)^2+9/5\big\}+(8/3)(5/4)5 .
\]

Including the remaining terms gives \(-100<-6-4(5+M_P)-4(1/8+M_Q)-C\le\mathcal H<37\) even before warm-up. The raw bad-time fraction is bounded by \(h=2(10^{16}+1)/(2^{36}64^{32})<2\cdot10^{-52}\). For a restricted-cube bound \(\mathcal H\le-8\cdot10^{-8}\), the additional loss in averaging is at most \((100+8\cdot10^{-8})h\). Including this loss and the published long-schedule time/burn ledger leaves a strict positive margin exceeding \(2.5260\cdot10^{-8}\). The margin statement assumes completion of the restricted-cube cover and the separate local ancestry theorem.

Run the arithmetic check from the workspace root.

    python -B cross29_gateverify/official35.py
