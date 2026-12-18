"""Optional comparison with two external deposits, in Rosero then Ye order."""
import hashlib
from itertools import combinations
from pathlib import Path
import sys
import tarfile
import zipfile

def require(ok):
    if not ok:
        raise ValueError("archive or witness mismatch")

_, rosero, ye = sys.argv
for path, digest in [(rosero, "8281395a86f130368472364e6a4f48f5f4da29a74564c0f81209a338b1f95d10"),
                     (ye, "aacbc25991cd5af5bc397a45509a14672135ed406560ff5e15d47d1ba29a2af6")]:
    require(hashlib.sha256(Path(path).read_bytes()).hexdigest() == digest)
tex = Path(__file__).resolve().parents[1] / "paper/A006622_v3.tex"
words = tex.read_text().split("  W  m  N  rows\n")[1].split("\\end{verbatim}")[0].split()
blocks = {}
while words:
    w, m, n = map(int, words[:3])
    blocks[w] = [format(int(h, 16), f"0{n}b") for h in words[3:3+m]]
    words = words[3+m:]
with tarfile.open(rosero) as f:
    def source(m, n, k):
        name = f"zarankiewicz-artifacts-v4/witnesses/witness_{m}_{n}_3_4_k{k}.txt"
        rows = f.extractfile(name).read().decode().splitlines()
        require(len(rows) == m and all(len(r) == n and set(r) <= set("01") for r in rows))
        require(sum(r.count("1") for r in rows) == k)
        require(all((a & b & c).bit_count() <= 3
                    for a,b,c in combinations([int(r,2) for r in rows],3)))
        return rows
    for dims in [(11,13,89),(12,12,90),(13,13,102),(14,14,114)]:
        source(*dims)
    require(source(12,14,102) == blocks[102])
    require(source(15,15,128) == blocks[128])
    require([r[:1]+r[2:] for r in blocks[102]] == blocks[96])
    require([r[:8]+r[9:] for r in source(13,15,114)] == blocks[108])
    square = source(17,17,158)
    require(square[:2]+square[3:] == blocks[150])
with zipfile.ZipFile(ye) as f:
    groups = f.read("witnesses_z_nn_34.txt").decode().split("# n = ")[1:]
    squares = {g.splitlines()[0].split("  (")[0]: g.strip().splitlines()[1:] for g in groups}
    require(squares["16, ones = 144"] == blocks[144])
    require(squares["18, ones = 172"][1:] == blocks[163])
print("PASS seven source comparisons")
