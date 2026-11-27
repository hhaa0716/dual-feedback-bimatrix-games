"""Rebuild both verifiers in a new temporary directory. Run without -O."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
from ledger import verify

HERE = Path(__file__).resolve().parent

def run(name, flags, args, tmp):
    exe = Path(tmp) / (name+('.exe' if os.name == 'nt' else ''))
    subprocess.run(['g++','-std=c++17','-O2',*flags,str(HERE/(name+'.cpp')),'-o',str(exe)],check=True)
    result = subprocess.run([str(exe),*args],capture_output=True,check=True)
    print(result.stdout.decode(), end='', flush=True)
    return result.stdout

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python without -O so all proof checks execute.')
    verify()
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=2) as pool:
        integer=pool.submit(run,'cube',['-ftrapv'],[],tmp)
        floating=pool.submit(run,'binary',['-fno-fast-math','-ffp-contract=off','-frounding-math'],[str(HERE/'binary.cfg')],tmp)
        assert b'remaining=0' in integer.result()
        assert b'binary64-nextafter' in floating.result()
