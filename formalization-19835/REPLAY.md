# Reproducing the selected Lean statements

`closure.json` records the requested module roots, declarations, complete project import closure, file hashes and source provenance. A `staged` module belongs to this experiment. Other entries name their path at public commit `50a6a66bae58f6dbec8d72217c06b461c23e6b97` of `hhaa0716/dual-feedback-bimatrix-games`. Every imported module from these two groups is included in `src/`. Only the Lean distribution and the packages pinned by `lake-manifest.json` are external.

## Prepare the pinned dependencies

Install Git, Python 3.9+ and elan. From `formalization-19835/`, run these commands once before choosing either replay method below.

```sh
lean --version
lake exe cache get
```

The expected compiler is Lean 4.33.1, commit `819816b2e0a3`. Lake uses the pinned dependency revisions to prepare mathlib and its dependencies under `.lake/packages`.

## Replay the proof and check the axiom lists

Choose one of the following methods. Both compile the project in import order with warnings treated as errors and write the statements and transitive axiom lists to `theorems.txt`. Use a new output directory on each run.

**Default evaluator**

```sh
python replay.py --run replay-output
python ../scripts/check_replay_axioms.py replay-output/theorems.txt
```

**Optional Lean-derived integer evaluator**

```sh
python optional-native/build_plugin.py --bundle . --out native-build
python replay.py --run replay-fast --native-receipt native-build/native-build.json
python ../scripts/check_replay_axioms.py replay-fast/theorems.txt
```

The comparison reads the frozen declaration log identified by its published SHA-256. For each of the three declarations, it compares every axiom name and rejects missing, extra or duplicate names or declaration records. Both `all_games` and `restricted_cube_upper` use three logical axioms and the 902 named piece decisions. The corner obstruction uses the three logical axioms. For an additional kernel check of the two root modules, add `--kernel` to the chosen `replay.py` command. [Frozen declaration log](audit/theorems.txt)

The optional builder compiles the frozen `src/FastCubeMachine.lean` through Lean's C backend, links a library with the associated `leanc`, and exercises the resulting native library. The replay checks the receipt against the frozen source, compiler, operating system, processor architecture and binary hash. Of the 131 forest group modules, only the 130 that import `Leaf35FastPass` receive the `--plugin` argument. `report.json` records their names. The remaining group, the final theorems, axiom inspection and kernel checks run using the normal pinned Lean invocation. [Optional build details](optional-native/README.md)

By default all listed project modules are freshly compiled. For a quicker local check, `--public-cache formalization /path/to/verified/src /path/to/verified/lib/lean` permits reusing a trusted old build. The driver compares each published source against its pinned hash and retains the object hash in the report. It recompiles every staged file and every published consumer of a changed module. This mode assumes that the supplied cached objects were compiled from the accompanying sources. Staged compilation caches are never accepted.

`report.json` records each check. The transitive axiom audit lists any named native boolean evaluation separately from the usual logical axioms. Native decisions depend on Lean's compiler and runtime. Merely importing a module containing a decision does not establish that a chosen theorem depends on it. A theorem with assumptions proves the implication in its printed signature.
