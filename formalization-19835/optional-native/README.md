# Optional native evaluation of the forest certificate

The released `src/FastCubeMachine.lean` defines the integer interval evaluator. This builder translates that source to C with the pinned Lean compiler and links it using the `leanc` from the same installation. It requires Python, Git and the project's Lean 4.33.1 toolchain. Building the library uses only Lean's bundled `Init` modules.

From the directory containing `closure.json`, run:

```sh
python optional-native/build_plugin.py --bundle . --out native-local
lake exe cache get
python replay.py --run replay-with-native --native-receipt native-local/native-build.json
```

The build directory must be new. The builder checks the frozen Lean source against its manifest and expected SHA-256, checks the complete Lean commit, emits `FastCubeMachine.c`, and invokes the toolchain's C driver with `-O3 -DLEAN_EXPORTING -shared`. Position-independent code is selected on Linux and macOS. The library is named `FastCubeMachine.dll` on Windows, `FastCubeMachine.so` on Linux, and `FastCubeMachine.dylib` on macOS. Each machine builds its own binary.

The final build step loads the library with `--plugin` and asks Lean to check two small programs. One computes the exact interval for \(\sqrt{4}/1\), and one rejects division by zero. A successful `native-build.json` records both the source and generated library hashes, the toolchain version, platform and build commands. The forest replay passes the library to generated group modules that directly import `Leaf35FastPass`. The grouping, leaf tests and target threshold come from the frozen Lean sources. The theorem `Feedback.Cube.New35.fastPass_eq` relates this checker to the stated predicate for every input.

For the interpreter path, run `python replay.py --run replay-interpreted` after fetching the mathlib cache. Both paths use Lean's `native_decide` rule at the certificate pieces; its compiler-evaluation assumptions are reported by the final declaration-level axiom audit.

The Windows audit rebuilt and loaded the generated DLL. The Linux and macOS recipes follow the shared-library build and runtime search paths in the pinned release of Lake. They were reviewed against the toolchain sources and still need platform-specific execution tests.
