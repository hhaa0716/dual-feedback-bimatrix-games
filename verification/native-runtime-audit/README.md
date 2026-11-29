# Checking the 902 numerical obligations

This snapshot records the completed comparison of the two numerical environments. The 131 original groups had compiled successfully. A separate second direct evaluation of all 902 pieces in the frozen environment was still running when this snapshot was sealed.

The 131 group files define 902 pieces. A piece specifies a branch, six integer box endpoints and a postorder subdivision tree. Its native decision checks the verifier on that specific tree. The verifier checks 619,425 leaf boxes across the forest.

The actual kernel types of all 902 compiled native axioms matched the frozen source inputs on all these fields. Across the four project checker roots the IR traversal visited 26,052 project definitions and 30 external targets. Direct name matching encountered nine differences in the generic DAG module. Pairing the corresponding global calls resolved all nine, including six renamed internal labels. Both environments also produced identical canonical and accelerated instruction tables for all 40 programs. The per-piece, per-table and module-provider records are in `evidence/`.

## Direct replay from the public sources

Run these commands from the published `formalization-19835` directory after installing the pinned Lean version and the dependencies described in `REPLAY.md`. Set `AUDIT` to the path to this directory.

```sh
python "$AUDIT/direct/build_foundation.py" --bundle . --out boolean-foundation
python optional-native/build_plugin.py --bundle . --out boolean-runtime
python "$AUDIT/direct/run_direct.py" --bundle . --foundation boolean-foundation --packages .lake/packages --native-receipt boolean-runtime/native-build.json --chunks 48 --workers 2 --out boolean-result
```

The first command builds the 47 project modules needed by the checker. The second builds its optional accelerator from Lean source. The third hashes the group sources, extracts each concrete goal, reconstitutes the same box and tree, and evaluates its Boolean. The command imports the checker and tree parser. The proof objects for the groups are outside its import graph. For the 894 accelerated pieces, the evaluated predicate is `fastPass`; for eight it is `pass`. Their relation is proved by `fastPass_eq`. Output includes per-piece results, input and object digests, the plugin provenance, and process exit status.

## Comparison of the production environments

The original group compiler used an earlier build of some imported modules. The release rebuild used the frozen source graph. To compare the two compiled checkers we extracted Lean IR from their project modules and the actual constants in all 902 native axiom types. The comparison follows full applications, partial applications, boxed functions, and closed constants. Constructor layouts, literal strings and integers, operand indices, branch bodies, and instruction order are included in structural comparisons. A second check pairs callees position by position and can recognize changes in compiler-generated labels. Runtime names outside the project are resolved through Lean's own module index in each environment. The audit reports the file hashes of their providers.

The inspection tools use the compiled-module representation of Lean 4.33.1. They decode its IR extension entries with `unsafeCast` and reject split-format project modules. This operation belongs to the optional diagnostic reader. The separate direct replay calls the compiled checker on the decoded inputs through Lean's standard runtime.

Readers who have *both* build artifact collections can reproduce the comparison with the commands below. The old collection may occupy multiple object roots; repeat `--old-root` as necessary. The historical object hashes are provided for audit. The direct replay above requires only the published sources.

```sh
python "$AUDIT/ir/make_pairs.py" --manifest "$AUDIT/evidence/object-manifest.json" --old-root OLD --new-root NEW --out pairs.tsv
lean -j1 -DwarningAsError=true --run "$AUDIT/ir/CompareIR.lean" pairs.tsv ir.jsonl
python "$AUDIT/ir/classify.py" ir.jsonl . classification.json --complete
lean -j1 -DwarningAsError=true --run "$AUDIT/ir/PairIR.lean" pairs.tsv "$AUDIT/ir/pair-roots.txt" pair-report.json
lean -j1 -DwarningAsError=true --run "$AUDIT/ir/ExtractGoals.lean" pairs.tsv compiled-goals.jsonl
python "$AUDIT/ir/match_goals.py" compiled-goals.jsonl boolean-result/input concrete-goals.json
```

The last two commands decode the kernel type of each native axiom, check the equality and numeral instances, and compare its predicate, branch, six integer arguments and literal tree string with that piece's direct-replay input. The recorded tree digest covers the complete string.

For an independent check of the initialized data, `DumpPrograms.lean` serializes all instructions, arguments and result registers in each of the 40 static programs. It reads both the canonical library and the converted library used by the accelerator. Under each of the two module environments, run `lean --plugin=LIBRARY --run "$AUDIT/ir/DumpPrograms.lean" OUTPUT.tsv` with the matching locally built plugin. Then run `python "$AUDIT/ir/compare_programs.py" original.tsv frozen.tsv tables.json` to compare all 80 instruction streams byte for byte.

Set `LEAN_PATH` first to the original project object roots followed by the pinned package libraries and run the first `RuntimeOwners` command below. Repeat it with only `NEW` and the pinned package libraries to generate the second report.

```sh
lean -j1 -DwarningAsError=true --run "$AUDIT/ir/RuntimeOwners.lean" "$AUDIT/ir/external.txt" original-owners.jsonl
lean -j1 -DwarningAsError=true --run "$AUDIT/ir/RuntimeOwners.lean" "$AUDIT/ir/external.txt" frozen-owners.jsonl
python "$AUDIT/ir/compare_owners.py" original-owners.jsonl frozen-owners.jsonl "$AUDIT/ir/external.txt" owner-comparison.json
```

IR inspection and direct evaluation are computational checks using the pinned Lean implementation. The end theorem's kernel and axiom audit, including its one-to-one accounting for the 902 native decisions, is recorded separately in the release.
