"""Fixed-panel short 03A runs. Store exact strategies and separately report cap misses."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
from time import perf_counter
import platform
import numpy
import scipy
from panels import cases
from solver import solve


OUT = Path(__file__).resolve().parent / "results"
SCHEDULES = {
    "K1_h1_2": (1,Fraction(1,2),64),
    "K2_h1_2": (2,Fraction(1,2),64),
    "K4_h1_2": (4,Fraction(1,2),64),
    "K1_h1": (1,Fraction(1),64),
    "K2_h1_ratio4": (2,Fraction(1),4),
    "K4_h1_ratio4": (4,Fraction(1),4),
    "K4_tiny_step": (4,Fraction(1,40*2**30),64),
}
CAPS=(1,2,4,8,16,32,64)
GRID=10**12


def reached(record,cap):
    return record["certificate"] is not None and record["rounds"]<=cap


def main():
    OUT.mkdir(exist_ok=True)
    first={}; extended={}
    timings=[]; groups={}
    for name,group,r,c in cases():
        groups[name]=group
        begin=perf_counter()
        rec=solve(r,c,T=1,grid=GRID)
        timings.append(perf_counter()-begin)
        first[name]=rec
        if rec["certificate"] is None:
            extended[name]={}
            for key,(k,h,ratio) in SCHEDULES.items():
                extended[name][key]=solve(r,c,K=k,T=max(CAPS),h=h,ratio=ratio,grid=GRID)
    summary={}
    for key in SCHEDULES:
        allruns={name:extended.get(name,{}).get(key,rec) for name,rec in first.items()}
        breakdown={}
        for group in dict.fromkeys(groups.values()):
            bucket=[rec for name,rec in allruns.items() if groups[name]==group]
            breakdown[group]=dict(n=len(bucket),passes={cap:sum(reached(rec,cap) for rec in bucket) for cap in CAPS})
        final=[rec for rec in allruns.values() if rec["certificate"]]
        summary[key]=dict(n=len(first),stages=dict(Counter(r["stage"] for r in allruns.values())),
            passes={cap:sum(reached(rec,cap) for rec in allruns.values()) for cap in CAPS},
            max_success_round=max(r["rounds"] for r in final),
            max_success_lp=max(r["lp_calls"] for r in final),
            max_lp=max(r["lp_calls"] for r in allruns.values()),
            rational_gate_rejections=sum(r["numeric_gate_rejections"] for r in allruns.values()),
            by_group=breakdown)
    info=dict(python=platform.python_version(),numpy=numpy.__version__,scipy=scipy.__version__,
        s="3967/20000",grid=GRID,tmax=max(CAPS),schedules={k:[n,str(h),ratio] for k,(n,h,ratio) in SCHEDULES.items()},
        first_timing_seconds_median=float(numpy.median(timings)),groups=groups,first=first,extended=extended)
    (OUT/"bench-certs.json").write_text(json.dumps(info,indent=1)+"\n",encoding="utf8")
    (OUT/"bench-summary.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf8")
    for k,r in summary.items():
        print(k, r["passes"],"max_success_lp",r["max_success_lp"],"max_lp",r["max_lp"],"numeric_reject",r["rational_gate_rejections"])
    print("open after first round",list(extended))


if __name__=="__main__":
    main()
