# Original first-round control for the dual-feedback algorithm

This experiment runs the two security LPs and at most one complete round of Section 2. All filter branches are equal before the first update, so its input is exactly one quarter of the security strategy plus three quarters of the first pure row. Ties of the two security values retain the original row player. The calculation does not shorten or approximate a filter bank.

The primary and feedback LPs and the pure-column exit use the shared paper implementation. We classify each game by the earliest successful exit, with a final category for still open after the full first round. An extra success means exclusively that the second LP at the same dual feedback succeeded after both the primary and pure-column exits failed.

Predeclared synthetic control uses row payoffs ((0,0),(1,0),(0,1)) and column payoffs ((1/4,1/4),(0,1/4),(1/2,1/4)). This game was intentionally constructed to reach the new exit. We also measure how this example responds to 80 independent additive uniform integer perturbations drawn in [-50,50], divided by 1000 and clipped entrywise to [0,1].

For separate general-purpose stress tests, use dimensions 3 by 2, 4 by 4 and 8 by 8. For each dimension use 80 independent pairs of matrices per distribution, with entries either uniform on the 1001-point grid in [0,1] or independent binary fair coin flips. There are 480 such games. A single NumPy PCG64 stream with seed 198530 first generates the perturbations, then the grid and binary games in the above dimension order. No instance is screened. Report both the number that reach the second LP and the number it solves.

Wall-clock times describe a single machine's local HiGHS run and exclude Python start-up/import. Median control timing uses 20 repeats after priming the solver. The hand-checkable result is independent of floating point. None of the synthetic distributions represents deployed applications.
