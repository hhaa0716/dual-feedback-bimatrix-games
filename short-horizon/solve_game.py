"""Try a bounded number of LPs, or independently verify an exact certificate."""
import argparse
import json
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


TARGET = Fraction(3967, 20000)


def load_game(path):
    data = json.loads(path.read_text(encoding="utf-8-sig"), parse_float=Decimal)
    matrices = []
    for name in ("R", "C"):
        matrix = tuple(tuple(Fraction(v) for v in row) for row in data[name])
        if not matrix or not matrix[0] or any(len(row) != len(matrix[0]) for row in matrix):
            raise ValueError(f"{name} must be a nonempty rectangular matrix")
        if any(not 0 <= v <= 1 for row in matrix for v in row):
            raise ValueError(f"{name} must have payoffs in [0,1]")
        matrices.append(matrix)
    r,c = matrices
    if (len(r),len(r[0])) != (len(c),len(c[0])):
        raise ValueError("R and C must have the same shape")
    return r,c


def verify(r,c,certificate):
    x,y = (tuple(map(Fraction,certificate[key])) for key in ("x","y"))
    if (len(x),len(y)) != (len(r),len(r[0])) or any(min(z)<0 or sum(z)!=1 for z in (x,y)):
        raise ValueError("The proposed strategies are not probability vectors of the given game")
    row_pay = [sum(a*b for a,b in zip(row,y)) for row in r]
    col_pay = [sum(a*b for a,b in zip(col,x)) for col in zip(*c)]
    gains = [max(row_pay)-sum(a*b for a,b in zip(row_pay,x)),
             max(col_pay)-sum(a*b for a,b in zip(col_pay,y))]
    if max(gains)>TARGET or gains != list(map(Fraction,certificate["regret"])):
        raise ValueError("Regret exceeds the target or disagrees with the supplied certificate")
    return list(map(str,gains))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", type=Path, help="JSON object with payoff matrices R and C")
    parser.add_argument("--max-lps", type=int, default=8, help="Hard LP-call cap including initialization (at least 2)")
    parser.add_argument("--branches", type=int, default=1)
    parser.add_argument("--history-window", type=int, default=4,
                        help="Rounds of primal and dual strategies for the midpoint check (default 4, 0 disables it)")
    parser.add_argument("--fresh-columns", action="store_true",
                        help="Test every pure column against the segment joining the latest two dual row strategies")
    parser.add_argument("--reference-history", action="store_true",
                        help="Search the segment between the latest two reference LP column strategies, using the mean of their primary row feedbacks")
    parser.add_argument("--reference-pair", action="store_true",
                        help="Test the mean of this round's primary and reference dual row feedbacks against the reference primal column strategy")
    parser.add_argument("--step", type=Fraction, default=Fraction(1,2))
    parser.add_argument("--verify", type=Path, help="Check an earlier output JSON using only the Python standard library")
    parser.add_argument("--output", type=Path, help="Optional result JSON path")
    args = parser.parse_args()
    r,c = load_game(args.game)
    if args.verify:
        saved = json.loads(args.verify.read_text(encoding="utf-8-sig"))
        if not saved.get("certificate"):
            raise ValueError("This run did not return a certificate")
        result = {"status":"verified", "regret":verify(r,c,saved["certificate"])}
    else:
        if args.max_lps < 2 or args.branches < 1 or not 0 < args.step <= 1 or args.history_window < 0:
            parser.error("Use --max-lps >= 2, --branches >= 1, 0 < --step <= 1 and --history-window >= 0")
        from linebench.run import gated
        from solver import security
        import numpy as np
        security_solutions = (*security(np.asarray(r,dtype=float)), *security(np.asarray(c,dtype=float).T))
        result = gated(r,c,args.branches,args.step,(args.max_lps-1)//2,security_solutions,
                       lp_cap=args.max_lps,history_window=args.history_window,fresh_columns=args.fresh_columns,
                       reference_history=args.reference_history,reference_pair=args.reference_pair)
        if result["certificate"]:
            verify(r,c,result["certificate"])
        result.update(status="certified" if result["certificate"] else "no_certificate_within_budget",
                      target=str(TARGET),max_lps=args.max_lps,history_window=args.history_window)
        if args.fresh_columns:
            result["fresh_columns"] = True
        if args.reference_history:
            result["reference_history"] = True
        if args.reference_pair:
            result["reference_pair"] = True
    output = json.dumps(result,ensure_ascii=False,indent=2)+"\n"
    if args.output:
        args.output.write_text(output,encoding="utf8")
    else:
        print(output,end="")


if __name__ == "__main__":
    main()
