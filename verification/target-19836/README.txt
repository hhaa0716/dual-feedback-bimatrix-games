03A. General additive Nash regret 0.19836

This archive replays the new numerical certificate and finite-time ledger. The analytic reduction uses the original 03A paper and the changes in proof.md. The new end-to-end statement has not been checked in Lean.

Unzip into an empty directory. With Python 3 and GNU C++17, run
  python time_ledger.py candidate.json
  python replay_frozen.py integer --jobs 4
  python replay_frozen.py binary --jobs 4
Each C++ run covers all 80 closed root boxes. Integer units use 2^-40. See totals.txt for the completed run reported here. For some expensive roots the archived integer evidence can use smaller dyadic tiles with a lower-only implementation. Each source and each selected report is included in integer-evidence. An unpartitioned replay may give different leaf counts.
