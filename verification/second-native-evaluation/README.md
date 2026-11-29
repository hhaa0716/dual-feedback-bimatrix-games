# Second direct evaluation of the frozen numerical goals

The optional second Lean evaluation stopped with **5 of 48 scheduled chunks** carrying both a successful process-exit receipt and a complete result log. These cover **94 distinct pieces out of 902**, representing **64,527 of 619,425 leaf boxes**. Each logged result is one Boolean for an entire piece, whose tree can contain many leaves. The five chunks exercise 93 instances of `fastPass` and one of `pass`.

| Chunk | Pieces | Leaves | Successful results |
| --- | ---: | ---: | --- |
| 01 | 18 | 12,904 | 18 `fastPass` |
| 02 | 19 | 12,906 | 19 `fastPass` |
| 03 | 19 | 12,906 | 18 `fastPass`, 1 `pass` |
| 04 | 19 | 12,906 | 19 `fastPass` |
| 47 | 19 | 12,905 | 19 `fastPass` |

The historical stop report also records partial outputs and an earlier pilot. Only the five chunks above count toward the 94 pieces. The original proof compilation covered all 131 groups. A separate comparison matched the actual compiled native goal types to the frozen inputs for all 902 pieces. Those are distinct checks. [Original compilation and axiom audit](../../formalization-19835/audit/entry-report.json) · [Compiled goal comparison](../native-runtime-audit/evidence/concrete-goals.json)

## Check the archived results

From the repository root, run the following command with Python 3.9 or later. It needs only the standard library.

```sh
python -B verification/second-native-evaluation/verify.py
```

The script regenerates the entire 48-chunk input schedule from the frozen Lean group sources and compares it with the archived inventory. For each credited row it checks the piece identifier, the predicate, the branch, all six box endpoints, the full subdivision tree digest and the leaf count against the compiled-goal record. It checks that each log line reports `true` in the expected order, each exit status is zero, the receipt identifies the log by SHA-256, and no piece is counted twice. This command checks historical evidence. To execute the Boolean predicates again in Lean, use the [direct replay instructions](../native-runtime-audit/README.md#direct-replay-from-the-public-sources).

To inspect the exact tree strings or compare the inputs by hand, run the following command from the repository root. The output directory must be new.

```sh
python -B verification/native-runtime-audit/direct/direct.py formalization-19835 regenerated-second-inputs --chunks 48
```

For example, each row of `regenerated-second-inputs/chunk-03.tsv` identifies the predicate and its arguments. The corresponding row of [the actual Lean output](logs/chunk-03.txt) identifies the piece, predicate, Boolean result and elapsed milliseconds. The [exit receipt](receipts/chunk-03.json) binds this log to the completed chunk.

## Evidence files

The five files in [logs](logs/) are byte-for-byte copies. [scheduled-inputs.json](scheduled-inputs.json) and [stopped-direct-report.json](stopped-direct-report.json) preserve the original schedule and final accounting. The historical report uses paths from the original run; the five credited logs and receipts are arranged by chunk number here.

The receipts for chunks 01–03 contain the original chunk name, observed exit status, log digest and observation method. Two local process identifiers have been removed. The original receipts for 04 and 47 are reproduced byte for byte and also identify the input digest. [Receipt provenance](receipt-provenance.json) gives the original and public SHA-256 for each file. For 01–03 the regenerated inputs are bound by the archived schedule and by checking the logged identifiers against it.
