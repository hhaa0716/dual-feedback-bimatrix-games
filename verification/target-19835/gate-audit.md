# Gate experiments leading to the localized 0.19835 certificate

This note records how the gate and the restricted search domain were chosen. The preliminary runs used a raw-slope cut of $3/20$, curvature parameter $\gamma=0.114999$, and post-warm-up domain $D=[1/4,4]^2\times[17/64,4]$. The later Lean proof uses these three parameters at $s=0.19835$. The published C++ replays at the same target use a second parameter choice, given below. [Lean replay instructions](../../formalization-19835/REPLAY.md) · [C++ replay instructions](../../REPRODUCING.md#interval-certificates)

## Initial gate at 0.19836

Set the reference target to $r=1/5$, the target to $s=4959/25000$, and use the paper's long schedule. The initial gate was

$$
f(z)=\min\{43/25,\;1+(9/10)(z-7/8)_+-(1/5)(z-269/250)_+\}.
$$

The two rising pieces have slopes $9/10$ and $7/10$. Thus $1\leq f\leq9/5$, the gate is 1-Lipschitz, and $f=1$ on $z\leq7/8$. On $[1/4,4]$, these facts give $\operatorname{Lip}(zf)\leq29/5$ and $\operatorname{Lip}((z-2)f)\leq39/5$. The variance coefficient $\theta=\min(1/2,4(z-3/4)_+)$ varies only where $f=1$, giving $\operatorname{Lip}(\theta f)\leq4$. The same gate bounds control the two-coordinate terms in $\Lambda_0$. On fast scales the coefficient in parentheses in $H_i^{(1)}$ has magnitude at most $1/2$, and the resulting coefficient is $3/8$-Lipschitz. These estimates hold across the breakpoints of the gate. [Finite-horizon reduction](../../paper-en/cross-round/certificate.tex)

The $3/20$ cut applies uniformly for $s\geq0.198$. The earlier $0.15922$ estimate assumes $s\geq0.19845$. The fit adds 22 shifts in units of $10^{-7}$ to the base potential coefficients. Taking $\gamma=0.114999$ gives a maximum potential curvature of $-27171515863121943/118137264190000000<-2\gamma$ on the full original interval. Individual tail states in the Jensen step still range over that interval.

Under persistent failure, the ancestry estimate gives $v>0.26639$ after an initial time fraction $h<2\cdot10^{-52}$. This allows the final pointwise check to start at $v=17/64$. During warm-up use $\mathcal H<100$ throughout the original cube. In the scalar ledger the first two positive terms of $F$ are bounded above by 1 and 9 since $fu+v<12$. Its trapezoidal term is below 1 and the tail term below 2. The two coordinate differences have magnitude below 4, with multipliers bounded by $5+M_P$ and $1/8+M_Q$. The variance correction is below $0.01$ and the positive moment terms contribute at most $6A+24B$. The resulting upper bound is below 37. Against a post-warm-up ceiling of $-8\cdot10^{-8}$, warm-up costs at most $(100+8\cdot10^{-8})h$. The combined finite-horizon and initialization allowance for this first fit is below $5.47217\cdot10^{-8}$. [Ancestry estimate](occupancy/README.md)

Both interval engines closed the small box $[1/4,13/32]^2\times[17/64,13/32]$. Binary64 closed 1,299 leaves with maximum upper endpoint $-9.9322686392573891\cdot10^{-8}$. Fixed-point arithmetic closed 1,254 leaves with maximum upper endpoint $-104629/2^{40}$. On the larger domain $D$, binary64 reported an unresolved box, so this trial provided only a local certificate. [Local run](historical-runs/low36.txt) · [Whole-domain attempt](historical-runs/run36.txt)

## Revised gate and whole-domain runs

The revised gate has slopes $47/50$ and $7/10$, middle knot $53/50$, and the same cap $43/25$. Both preliminary whole-domain runs retained the cut $3/20$, curvature parameter $0.114999$, and domain $D$. At $s=0.19836$ the maximum potential curvature was $-13585763838424181/59068632095000000$ and the finite-horizon plus initialization allowance was below $5.471946\cdot10^{-8}$. At $s=0.19835$ the corresponding bounds were $-17390544541465721/75611318110000000$ and $5.473949\cdot10^{-8}$. Both curvatures are below $-2\gamma$, and both warm-up upper bounds are below 37.

| Target | Binary64 interval run | Fixed-point interval run |
| --- | --- | --- |
| $0.19836$ | Completed with 158,437 leaves, maximum upper endpoint $-8.0554747787690631\cdot10^{-8}$. | Completed with 207,386 leaves, maximum upper endpoint $-88385/2^{40}$. |
| $0.19835$ | Completed with 384,295 leaves, maximum upper endpoint $-8.0017990073668466\cdot10^{-8}$. | The optional run was stopped after the main verification had finished. Its log ends with a nonzero process exit and supplies no whole-domain bound. |

The public transcripts preserve every line of the four development logs, including the completion summaries and the process exit status. Local paths in tracebacks use the placeholders `<development>`, `<repository>`, `<python-stdlib>` and `<temporary>`. The copies use LF endings and omit trailing whitespace. The original hashes identify the raw logs before these changes. [Revised 0.19836 run](historical-runs/correct36b.txt) · [Revised 0.19835 run](historical-runs/correct35.txt) · [Original log hashes](historical-runs/original-sha256.txt)

The released candidate file corresponds to the development file `correct35.json`. The preliminary replays overrode its curvature setting and slow-coordinate lower bound. [Released candidate](candidate.json)

## Reproducing the published 0.19835 result

The later Lean proof uses the revised gate, cut $3/20$, $\gamma=0.114999$ and domain $D$. The recorded forest has 619,425 leaves before any further subdivision by the Lean leaf checker. The forest and the analytic reduction feed the all-input theorem for the exact-LP algorithm. The Lean replay instructions describe the native Boolean checks used to verify this forest. [Forest inventory](../native-runtime-audit/README.md) · [Lean replay](../../formalization-19835/REPLAY.md) · [All-input theorem](../../formalization-19835/src/New35/AllGames.lean)

The published C++ replays for $s=0.19835$ use the cut $0.1591$, $\gamma=0.115$ and $v\geq53/200$. Their binary64 and fixed-point runs completed with 367,062 and 629,560 leaves respectively. From the repository root, the command below checks the finite prefix and uniform cap for this fit. The reproduction guide gives the separate commands for both interval engines. [Finite-prefix calculation](official35.md) · [Binary64 report](completed.log) · [Fixed-point report](completed-shards.log) · [Full replay commands](../../REPRODUCING.md#interval-certificates)

```sh
python -B verification/target-19835/official35.py
```
