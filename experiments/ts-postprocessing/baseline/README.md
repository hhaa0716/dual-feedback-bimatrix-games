# Rebuild the TS001 starting strategies

The paper's four TS001 baselines use the descent implementation of John Fearnley, Tobenna P. Igwe and Rahul Savani. The exact revision used is `9bf494e173d7dee8214b7c943164057fe97dece6`. To start from the archived baselines, run `replay_saved.py` in the parent directory. [Upstream source](https://github.com/bimatrix-games/eps-nash-algos/tree/9bf494e173d7dee8214b7c943164057fe97dece6) · [Upstream BSD 3-Clause notice](UPSTREAM-LICENSE.txt)

Rebuilding the original baseline uses 64-bit Windows, MinGW GCC, Git, Python 3.12 and access to the CPLEX 22.2.0.0 native callable library. The experiment adapter in this directory calls the upstream C source. Its headers declare the small set of CPLEX symbols used by the adapter. CPLEX is provided separately by IBM. [IBM CPLEX Python package](https://pypi.org/project/cplex/22.2.0.0/)

Run from this directory.

```sh
git clone https://github.com/bimatrix-games/eps-nash-algos.git fis-original
git -C fis-original checkout --detach 9bf494e173d7dee8214b7c943164057fe97dece6
uv run --python 3.12 --with cplex==22.2.0.0 python build_ts.py
```

The build writes `fis_ts.dll` and `cplex_path.local` locally. To reproduce the main four records and then the four sets of nine starts, change to the parent experiment directory and run

```sh
cd ..
uv run --python 3.12 --with numpy==2.5.5 --with scipy==1.18.1 python compare.py --published-four --seeds 1 --baseline-repeats 7 --repeats 15 --label fis_ts001
uv run --python 3.12 --with numpy==2.5.5 --with scipy==1.18.1 python compare.py --seeds 8 --baseline-repeats 1 --repeats 3 --label fis_starts
```

`recomputed/fis_ts001/` and `recomputed/fis_starts/` contain the new results. The adapter reconstructs normalized starting strategies using the glibc random-number sequence. It selects from the five final TS candidates in the upstream order and checks that each reported strategy is finite. Negative coordinates within the CPLEX primal feasibility tolerance are clipped to zero before renormalization. The adapter rejects larger violations.

For glibc seed 1, the recorded baseline regrets for A–D are 0.3385136358, 0.3189129373, 0.3254323649 and 0.3253439927. Timings are machine-dependent.
