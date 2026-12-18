"""Bounded checks only. Run with Python 3.12 from a clean distribution."""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
TEX = Path("paper/A006622_v3.tex")
PY = [sys.executable, "-B"]
sha = lambda data: hashlib.sha256(data).hexdigest()


def require(ok, label):
    if not ok:
        raise ValueError(label)


def inventory():
    files = []
    for folder, dirs, names in os.walk(".", onerror=lambda e: sys.exit(str(e))):
        if folder == "." and ".git" in dirs and not Path(".git").is_symlink():
            dirs.remove(".git")
        for item in dirs + names:
            p = Path(folder, item)
            require(not p.is_symlink(), p)
            if item in names and p != Path("SHA256.txt"):
                require(p.is_file(), p)
                files.append(p.as_posix())
    expected = "".join(f"{sha(Path(p).read_bytes())}  {p}\n" for p in sorted(files))
    require(expected.encode() == Path("SHA256.txt").read_bytes(), "inventory or checksum")
    print("PASS inventory", len(files) + 1, flush=True)


def state():
    raw = lzma.decompress(Path("evid/state.xz").read_bytes())
    require(len(raw) == 2768000 and sha(raw) ==
            "8faf1231aa47637037741357236b5450e0ee2c9a946eab22b3e83c7bee2a2200", "state")
    require(sha(raw[:-32]) == raw[-32:].hex(), "internal digest")
    build = Path("evid/build.log").read_text().splitlines()
    for line in build[:3]:
        digest, name = line.split()
        actual = raw[:32].hex() if name == "src/a006622" else sha(Path(name).read_bytes())
        require(actual == digest, name)
    require(struct.unpack_from("<6i", raw, 64) == (0,151,1,0,2,0)
            and struct.unpack_from("<Q", raw, 152) == (46,), "header")
    cursors = list(struct.iter_unpack("<16H3QI4x", raw[160:-32]))
    require(all(not any(c[:16]) and c[19] == 1 and c[17] <= c[16] <= c[18]
                for c in cursors), "cursor")
    logs = [Path(f"evid/s0{i}.log").read_text().splitlines() for i in (1,2)]
    require(all(log.pop() == "SESSION_OK" for log in logs), "session")
    require(logs[1].pop(0).rsplit(" ",1)[0] == logs[0][-1].rsplit(" ",1)[0], "handover")
    require("jobs=0/28736 seven=0 kept=0 nodes=0" in logs[1][0], "transition")
    require("state_sha256="+raw[-32:].hex() == logs[1][-1].split()[0], "final log")
    for i, part in enumerate((cursors[:14511], cursors[14511:])):
        w = 152-i
        log = logs[i]
        generations = [int(x.split("generation=")[1].split()[0]) for x in log]
        require(generations == list(range(6,47) if i else range(1,6)), "generations")
        prefix = "stride=1 offset=0 " + ("prior152=EXHAUSTED " if i else "")
        require(all(f"{prefix}SEARCH W={w} session={i+1} " in x for x in log), "coverage")
        totals = [sum(c[j] for c in part) for j in (16,17,18)]
        jobs = f"{len(part)}/{len(part)}"
        receipt = f"jobs={jobs} seven={totals[0]} kept={totals[1]} nodes={totals[2]}"
        require(receipt+" status=EXHAUSTED" in log[-1], "totals")
        row = "&".join(map(str,[w,jobs,*totals,log[-1].split("=")[-1]]))
        require(row in TEX.read_text(), "paper totals")
        print("PASS", w, receipt)
    return raw


def run(cmd, cwd=ROOT):
    print("Checking", *cmd, flush=True)
    return subprocess.check_output(cmd, cwd=cwd)


def compare(output, name):
    require(output == Path(name).read_bytes(), name)


def finite():
    for name in ("seeds","probe","verify","core14","audit14","square15","audit15","octet","kfive"):
        result = run(PY + [f"finite/{name}.py"])
        if name == "probe":
            def strip_time(data):
                return [line.rsplit(None,2)[0] for line in data.splitlines()]
            require(strip_time(result) == strip_time(Path("finite/probe.log").read_bytes()), name)
        else:
            target = {"seeds":"heavy.txt","verify":"verify.log","octet":"w136.txt"}.get(name,name+".txt")
            compare(result, "finite/"+target)


def native(tmp, raw, sample):
    src = shutil.copytree("src", tmp/"src")
    binary = src/"a006622"
    require(b"PASS profiles=227 roots=773 jobs=43247 witness=150 state_bytes=2768000"
            in run(["make","check"], src), "self-test")
    oracle = run(PY+["check/oracle.py", binary])
    require(oracle.splitlines() == Path("evid/build.log").read_bytes().splitlines()[3:], "oracle")
    run(PY+["check/stages.py", binary])
    run(["gcc-13","-std=c17","-O2","-fopenmp","-Isrc","check/positive.c",
         "-o",tmp/"positive","-lcrypto","-lm"])
    fixture = run([tmp/"positive"], tmp).splitlines()
    require(b"status=WITNESS" in fixture[0] and
            fixture[1:] == Path("evid/pos.log").read_bytes().splitlines()[1:], "positive")
    cat = run([binary,"catalog"])
    require(sha(cat) == "cee270ec7b864084cecb7de1f8e5030662b4a73127bf4809da16d01d1b60c9f9", "catalog")
    if sample:
        (tmp/"catalog").write_bytes(cat)
        (tmp/"original").write_bytes(raw)
        cmd = PY+["check/sample.py",tmp/"catalog",tmp/"original"]
        compare(run(cmd), "evid/sample.log")
        compare(run(cmd+["--extra"]), "evid/extra.log")


if __name__ == "__main__":
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("finite","native","sample","lean","tex"):
        parser.add_argument("--"+name, action="store_true")
    args = parser.parse_args()
    inventory()
    print(run(PY+["check/data.py"]).decode(),end="")
    compare(run(PY+["check/cert.py",TEX]), "evid/cert.log")
    raw = state()
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        if args.native or args.sample:
            native(tmp, raw, args.sample)
        if args.finite:
            finite()
        if args.lean:
            output = run(["bash","formal/verify.sh","--fresh"])
            require(output.splitlines() == Path("formal/replay.log").read_bytes().splitlines()[:-1], "Lean")
        if args.tex:
            for _ in range(2):
                run(["pdflatex","-draftmode","-halt-on-error","-interaction=nonstopmode",
                     "-output-directory="+folder,TEX])
            log = (tmp/(TEX.stem+".log")).read_text(errors="replace")
            require("undefined" not in log and "multiply defined" not in log, "TeX references")
    print("PASS A006622")
