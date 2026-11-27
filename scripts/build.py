"""Build paper.pdf from the standalone Chinese-language LaTeX sources."""

from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parents[1]
    engine = shutil.which("xelatex")
    if engine is None:
        raise SystemExit("XeLaTeX is missing. Install TeX Live with Chinese support and PGF/TikZ.")

    source = root / "paper"
    with tempfile.TemporaryDirectory(prefix=".paper-build-", dir=root) as tmp:
        build_dir = Path(tmp)
        command = [
            engine, "-no-shell-escape", "-halt-on-error", "-file-line-error",
            "-interaction=nonstopmode", f"-output-directory={build_dir}", "paper.tex",
        ]
        previous = None
        for number in range(1, 5):
            run = subprocess.run(
                command, cwd=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if run.returncode:
                raise SystemExit(run.stdout.decode("utf-8", errors="replace")[-6000:])
            references = tuple(
                (p.name, p.read_bytes()) for p in sorted(build_dir.iterdir())
                if p.suffix in {".aux", ".out", ".toc"}
            )
            if references == previous:
                break
            previous = references
        else:
            raise SystemExit("Cross-references did not stabilize in four XeLaTeX runs.")

        log = (build_dir / "paper.log").read_bytes()
        issue = re.search(
            rb"Missing character:.*|There were undefined (?:references|citations).*|"
            rb"(?:Reference|Citation) [^\n]+ undefined.*|.*multiply defined.*",
            log,
        )
        if issue:
            raise SystemExit(issue.group().decode("utf-8", errors="replace"))

        (build_dir / "paper.pdf").replace(root / "paper.pdf")
    print(f"Built paper.pdf in {number} XeLaTeX runs.")


if __name__ == "__main__":
    main()
