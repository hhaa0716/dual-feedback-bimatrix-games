# Reproducing the selected Lean statements

`closure.json` records the requested module roots, declarations, complete project import closure, file hashes and source provenance. A `staged` module belongs to this experiment. Other entries name their path at public commit `50a6a66bae58f6dbec8d72217c06b461c23e6b97` of `hhaa0716/dual-feedback-bimatrix-games`. Every imported module from these two groups is included in `src/`. Only the Lean distribution and the packages pinned by `lake-manifest.json` are external.

Install Git, Python 3.9+ and elan. In this directory, run:

```sh
lean --version
lake exe cache get
python replay.py --run replay-output
```

The expected compiler is Lean 4.33.1, commit `819816b2e0a3`. The Lake configuration and lock are copied from the pinned formalization. Lake supplies the mathlib dependency cache. The Python driver builds the selected project modules in import order, applies warning-as-error checking, and prints the full statements and transitive axiom lists to `replay-output/theorems.txt`. Each replay needs a new output directory. An optional additional `--kernel` pass checks the resulting root modules with `leanchecker`. A complete kernel replay over mathlib can consume substantial time and memory.

For the full 0.19835 certificate, the release also provides an optional Lean-derived integer evaluator. With the pinned toolchain on PATH, run both commands from this directory:

```sh
python optional-native/build_plugin.py --bundle . --out native-build
python replay.py --run replay-fast --native-receipt native-build/native-build.json
```

The builder compiles the frozen `src/FastCubeMachine.lean` through Lean's C backend, links a library with the associated `leanc`, and exercises the resulting native library. The replay checks the receipt against the frozen source, compiler, operating system, processor architecture and binary hash. Of the 131 forest group modules, only the 130 that import `Leaf35FastPass` receive the `--plugin` argument. `report.json` records their names. The remaining group, the final theorems, axiom inspection and kernel checks run using the normal pinned Lean invocation. Compare the exact same final theorem and piece-axiom scope in either mode. See [optional build details](optional-native/README.md).

By default all listed project modules are freshly compiled. For a quicker local check, `--public-cache formalization /path/to/verified/src /path/to/verified/lib/lean` permits reusing a trusted old build. The driver compares each published source against its pinned hash and retains the object hash in the report. It recompiles every staged file and every published consumer of a changed module. This mode assumes that the supplied cached objects were compiled from the accompanying sources. Staged compilation caches are never accepted.

`report.json` records each check. The transitive axiom audit lists any named native boolean evaluation separately from the usual logical axioms. Native decisions depend on Lean's compiler and runtime. Merely importing a module containing a decision does not establish that a chosen theorem depends on it. A theorem with assumptions proves the implication in its printed signature.
