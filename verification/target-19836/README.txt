03A. Asymmetric scaling for additive Nash regret 0.19836

This directory contains the full-cube interval certificate for asymmetric payoff scaling. The algorithm uses the original payoffs. The analysis rescales the column payoffs, proves a support bound, and checks the resulting objective on 80 closed root boxes. The parameters for this certificate are in candidate.json. The 0.19835 example in proof.md and scaling.md evaluates a single corner.

From verification/target-19836 in a checkout, run the following with Python 3.10+ and GNU C++17:

  python -B time_ledger.py candidate.json
  python -B replay_frozen.py integer --jobs 4
  python -B replay_frozen.py binary --jobs 4

The frozen checks reached all 80 roots in both arithmetics. totals.txt records their maximum upper endpoints. Some integer roots were originally split into smaller dyadic tiles and checked with the lower-only implementation in integer-evidence. Replaying them as whole roots can give different leaf counts.

The proof of this asymmetric-scaling certificate uses the paper and interval checks. The end-to-end Lean theorem at 0.19835 uses a separate slow-filter argument (../../formalization-19835/src/New35/AllGames.lean). See ../../REPRODUCING.md for its scope.

For the documentation and SHA256SUMS as first published, see the same paths at commit ba05a145d9687ea17cb8003a52f15bfe9277184f.
