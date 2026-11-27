"""Build the upstream Fearnley/Igwe/Savani TS implementation on Win64.

Usage: uv run --with cplex==22.2.0.0 python build_ts.py
Requires GCC (MinGW) on PATH. Never copy or redistribute the CPLEX DLL.
"""
from pathlib import Path
import subprocess

import cplex

root = Path(__file__).resolve().parent
cplex_dir = Path(cplex.__file__).resolve().parent / '_internal'
cplex_dll = next(cplex_dir.glob('cplex*.dll'))
sources = ['fis_bridge.c', 'fis-original/src/ts/ts.c',
           'fis-original/src/utils/matrix.c', 'fis-original/src/utils/cplp.c',
           'fis-original/src/utils/util.c']
subprocess.run(['gcc', '-O2', '-shared', '-Iinclude', '-o', 'fis_ts.dll',
                *sources, str(cplex_dll), '-lm'], cwd=root, check=True)
(root / 'cplex_path.local').write_text(str(cplex_dll), encoding='utf-8')
