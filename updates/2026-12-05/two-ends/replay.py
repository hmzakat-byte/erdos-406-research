"""Replay both searches in an isolated directory and compare every archived row."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile

src = Path(__file__).resolve().parent
py = sys.executable
if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Run with assertions enabled")


def normalized(data):
    return data.replace(b"\r\n", b"\n")


with tempfile.TemporaryDirectory() as tmp:
    wd = Path(tmp)

    def run(*cmd, **kw):
        return subprocess.run(cmd, cwd=wd, check=True, **kw)

    def compare(name, expected):
        if normalized((wd / name).read_bytes()) != normalized(expected):
            raise SystemExit(f"Mismatch in {name}")

    for name in ("scan.c", "joint.c", "run.py", "run_joint.py", "ends.py",
                 "check_joint.py", "factors.py", "witness.py"):
        shutil.copyfile(src / name, wd / name)
    run(py, "witness.py")
    run(py, "factors.py")
    compare("factors.h", (src / "factors.h").read_bytes())
    for prog, runner in (("scan", "run.py"), ("joint", "run_joint.py")):
        exe = prog + (".exe" if os.name == "nt" else "")
        run(os.environ.get("CC", "cc"), "-std=c11", "-O3", prog + ".c", "-o", exe)
        run(py, runner)
    expected = {f"{prefix}{i:03}.txt" for prefix in ("part", "pair") for i in range(128)}
    with zipfile.ZipFile(src / "logs.zip") as z:
        if len(z.namelist()) != len(expected) or set(z.namelist()) != expected:
            raise SystemExit("Unexpected archive contents")
        for name in sorted(expected):
            compare(name, z.read(name))
    run(py, "ends.py")
    with (wd / "joint.txt").open("wb") as out:
        run(py, "check_joint.py", stdout=out)
    for name in ("ends.md", "joint.txt"):
        compare(name, (src / name).read_bytes())
    print("Matched all 256 logs, factors.h, ends.md and joint.txt.")
