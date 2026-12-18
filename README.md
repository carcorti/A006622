# A006622 · Rectangular Zarankiewicz thresholds

Carlo Corti · [OEIS A006622](https://oeis.org/A006622)

How many ones force an all-one submatrix on three rows and four columns in a binary
`n by (n+1)` matrix? Rows and columns need not be consecutive. The
threshold is `a(n) = Z(n,n+1) + 1`, where Z is the maximum weight avoiding
that submatrix. The orientations of the two dimensions matter.

| n | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|
| Maximum avoiding weight | 96 | 108 | 121 | 136 | 150 |
| Threshold | 97 | 109 | 122 | 137 | 151 |

The next index remains open here, with `164 <= a(17) <= 168`.
[The paper (PDF)](paper/A006622.pdf) gives the proofs, literature inputs,
search reductions and nine hexadecimal certificates. The [LaTeX source](paper/A006622.tex)
includes the bibliography.

[GitHub release v1.0.1](https://github.com/carcorti/A006622/releases/tag/v1.0.1) ·
[Zenodo series DOI](https://doi.org/10.5281/zenodo.25385548) ·
[Citation metadata](CITATION.cff)

Please cite the paper and identify the software version used. The software
is available under the [MIT license](LICENSE).

## Check a clean copy

From the repository root, with CPython 3.12.3 and its standard library, run

```sh
python3 -IB verify.py
```

Expect `PASS A006622` and exit code 0. Any failure stops the check.
Keep generated files outside the tree. The driver checks every regular file
against [SHA256.txt](SHA256.txt), except the manifest itself and the root
`.git/` directory. The [.gitignore](.gitignore) rules keep local build
products out of Git. The verifier still rejects extra files in the tree. The hashes check consistency within a copy. They cannot establish
authenticity. The driver also verifies the data, certificates, compressed
state, recorded totals and session handover. This quick check needs no
network, compiler, Lean installation or original executable.

* [b006622.txt](data/b006622.txt) gives consecutive decimal pairs
  `n a(n)` from 3 to 16. The historical OEIS prefix through 11 was checked
  on 2026-12-18. The last five terms come from the paper.
* [a006622.txt](data/a006622.txt) gives five constructions. Each
  `n a(n) W` header precedes n binary rows of width n+1 and total weight W.
  The matrices establish lower bounds. The paper supplies the upper bounds.
* [data.py](check/data.py) reconstructs both files, checks triple and
  quadruple histograms and compares row supports with Lean (column order
  reversed at 16). Run `python3 -B check/data.py a` or replace `a` with
  `b` to print the exact bytes on Linux. [cert.py](check/cert.py) checks all
  nine matrices and attempts each seven-one row insertion at weight 102.

## Additional checks

Select any combination. The longer checks can take several minutes each.
Build products and temporary state go into disposable directories.

```sh
python3 -IB verify.py --finite
python3 -IB verify.py --native
python3 -IB verify.py --sample
python3 -IB verify.py --lean
python3 -IB verify.py --tex
```

| Option | Scope and dependencies |
|---|---|
| `--finite` | Python only. Regenerates the finite transcripts, ignoring probe timings. |
| `--native` | Linux x86-64 with procfs, GNU Make, GCC 13.3.0 as gcc-13, OpenMP and OpenSSL 3.0.13 development files. Builds and runs `make check` in a scratch copy of src, verifies the catalogue, four trial subtrees, synthetic transitions and the positive fixture. |
| `--sample` | Includes native checks. Replays 16 stratified jobs and two additional jobs in Python against the historical cursors. |
| `--lean` | Bash, GNU coreutils and preinstalled Lean 4.36.0 with leanchecker and the bundled standard library on x86-64 Linux. Allow at least 4 GiB free memory. |
| `--tex` | Two pdfLaTeX draft passes with geometry, amsmath, amssymb, amsthm, booktabs, lmodern, microtype and hyperref. This check leaves the published PDF unchanged. |

### Finite arguments

In [finite](finite), seeds generates heavy.txt. Probe and verify test the
six families by triples and four-sets, respectively. The public verify
reader decodes Rosero's weight-102 matrix from the appendix and checks the
original witness digest. The search logic is unchanged. For 14 by 15 and
15 by 15, compare core14 and square15 with audit14 and audit15. Both pairs
exhaust 28 and 15 profiles respectively, with different node conventions.
The shared mathematical reductions are described in the paper. The inputs
w121 and w136 are the two local constructions. Octet reconstructs w136.
Kfive checks the ten-position configuration. The adjacent text files and
logs give the expected outputs.

### C search and retained evidence

[Source and Makefile](src) retain the original bytes. [build.log](evid/build.log)
extracts their hashes, the historical executable hash and the oracle results
from the build tests. A native rebuild may have a different hash. The
executable and the 8.3 MB text catalogue are omitted. The native check regenerates
the catalogue with `a006622 catalog` and checks its SHA-256. The 227 profiles
give 773 roots, 493 nonempty, and 43,247 four-row jobs. [oracle.py](check/oracle.py)
checks the full catalogue and suffix associations. [sample.py](check/sample.py)
uses this catalogue and separate Python traversal logic. See sample.log and
extra.log for the jobs and counters. These samples cover only selected subtrees.

[evid/state.xz](evid/state.xz) is a single XZ stream (68,520 bytes).
The driver decompresses it automatically. For manual inspection in an
empty private directory, use `xz -dc /path/to/evid/state.xz > state`
with umask 077. The original state is 2,768,000 bytes, mode 0600, SHA-256
`8faf1231aa47637037741357236b5450e0ee2c9a946eab22b3e83c7bee2a2200`.
It contains a 160-byte native header, 43,247 little-endian 64-byte cursors
and a 32-byte body digest. The first 14,511 cursors cover weight 152 and
the remaining 28,736 cover 151. Both stages ended EXHAUSTED. The original
[s01](evid/s01.log) and [s02](evid/s02.log) logs give elapsed times of
approximately 67 and 785 seconds, respectively. The second repeats the first receipt before changing
weight. Production CPU time and peak RSS are unspecified. [trials.log](evid/trials.log)
is a separate historical timing extract with executable paths shortened,
including a partial trial and its continuation. Trial timings, thread
comparisons and interruption tests are historical observations. The driver
uses bounded trials and synthetic cases only. The positive harness forces
a known path at weight 150. It contributes no exclusion evidence.

For a separate full replication, build with `make -C src` in a disposable
copy. Use the absolute executable path in a new empty directory on local
storage with a single writer. Never resume the distributed state. The original
launcher used a Ryzen 9 7940HS, Linux 6.17.0-42-generic, an 8 GiB address
space limit, `OMP_NUM_THREADS=8`, `OMP_THREAD_LIMIT=8`, `OMP_DYNAMIC=FALSE`
and `OMP_PROC_BIND=FALSE`. The first invocation was `a006622 start 8 880`.
Check `a006622 status` with the same binary between sessions. Use
`a006622 resume 8 880` for PARTIAL or after EXHAUSTED at 152. Stop at
EXHAUSTED for 151, a witness, an error, a leftover next file or the
48-session limit. Preserve all records on anomalies. Compare final job
and traversal totals with the paper. Elapsed times and checkpoint boundaries
can vary. SESSION_OK is a launcher marker. No driver option runs this census.

### Formal scope and external inputs

[formal](formal) includes eight modules and the original replay.log.
The Bash verifier restores tool as lean-toolchain in scratch space, checks
the compiler commit, audits 24 declarations and runs sequential and fresh
kernel replay. The formal results include the five constructions and
selected combinatorial lemmas. The paper specifies their hypotheses and
the arguments outside Lean, including the exhaustive searches.

For an optional provenance comparison, obtain
`zarankiewicz-artifacts-v4.tar.gz` from [Rosero v4](https://doi.org/10.5281/zenodo.22018548)
and `zarankiewicz_z_nn_34_lower_bounds.zip` from [Ye](https://doi.org/10.5281/zenodo.24671075).
Keep both deposits outside the repository. Run
`python3 -IB check/origins.py /path/to/archive.tar.gz /path/to/archive.zip`
with those files in that order. The script pins both hashes and checks
seven appendix matrices against the originals or stated deletions, plus
auxiliary witnesses. Published upper bounds cited in the paper remain
literature inputs. Third-party deposits and papers retain their own terms.

The driver and source comparison are packaging utilities. The data generator
was adapted to use the recorded prefix and printed certificates. The original
production search, proof modules and execution logs s01 and s02 are unchanged.
See [LICENSE](LICENSE) for the software license.
