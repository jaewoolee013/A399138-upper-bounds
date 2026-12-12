# Reproducing the calculations

The reference environment was Linux x86-64, Python 3.12.16, Node.js 24.24.0, GCC 14.2.0 with OpenMP and Lean 4.24.0 (Std). No third-party Python or Node packages are needed. Run from the repository root in a clean environment. Keep assertions enabled. Allow several GB for kernel reduction, preferably using a machine with at least 12 GB of memory. The commands compile source locally and require a writable temporary directory that permits running binaries.

| Command | Components | Expected evidence |
|---|---|---|
| `sha256sum -c SHA256SUMS` | Original distributed files, Linux | Every listed file OK |
| `sh replay.sh points` | Python | 74 points, 64,824 triples and 94 points, 134,044 triples |
| `sh replay.sh lean` | Lean | Both lower witnesses use propext and Quot.sound. HeightProfiles.classify also uses Classical.choice |
| `sh replay.sh catalogues` | Node | 132 / 15,532 and 380 / 79,968 exact matches |
| `sh replay.sh seven` | Node, Python | 72 ties refined, maximum 88. Both AP totals 9,075,988, no unresolved case |
| `sh replay.sh eight` | Node, Python, GCC | 465 ties, 633 branches, zero surviving quadruples in both C++ programs |
| `sh replay.sh partial` | Node, Python | At size 118, 7,524 roots and 11,137 fourth-layer branches excluded in case A. In case B, 4 ordered size vectors or 3 up to reflection |
| `sh replay.sh all` | All above except hash check | All stages finish without error |

For macOS, use `shasum -a 256 -c SHA256SUMS` for the manifest. The full computational workflow targets Linux. To change parallelism, set OMP_NUM_THREADS, e.g. `OMP_NUM_THREADS=2 sh replay.sh eight`. Use the supplied scripts without Python optimization or C++ NDEBUG. The C++ sources accept specific trusted table formats. Feed only the output of inputs.py for this version. Never use a reduced anchor count to certify the result.

## Trace from the note

All program names below are relative to proof/. The wrapper copies that directory to temporary storage before producing intermediate files.

1. **Planar boards.** planes.py and near.py generated the catalogues. enum.js independently rebuilds them by row determinants and compares sorted lists with multiplicity. For an optional regeneration, work on a copy of proof/, run `python3 planes.py && python3 near.py && node enum.js` inside that copy. Rows in planesN.json are pairs of zero-based columns. Rows in nearN.json are bit masks, low bit first.
2. **Seven, perpendicular.** corner_proof.js writes data/nine7.json for refine.py. checkcorner.py uses a second completion procedure. The original combined run in logs/baseline.log includes an intermediate side-eight check at threshold 121. For threshold 119 use item 4.
3. **Seven, parallel.** ap_proof.js anchors the first plane and uses height reflection. checkap.js anchors the middle plane and tests nine height triples. Their raw counts differ before weighting by orbit size.
4. **Eight, perpendicular.** Compare logs/corner119.log with logs/ties.log and logs/check_ties.log. ties.js writes ties.json, which check_ties.py reads. Both paths refine the 465 residual cases.
5. **Eight, parallel.** inputs.py prints the near-full catalogue followed by full boards. four.cpp and check_four.cpp use different anchor layers. Compare logs/four.log and logs/check_four.log. The decisive field is zero quadruples, before any transverse test.
6. **Eight, possible size 118.** roots118.js writes roots118.json, using the page 3 depth convention at deficit ten. caseA118.py recomputes costs with 512-bit masks. It chooses a direction with enough unassigned layers, preferring the smallest combined list of patterns. An empty compatible list for full and near-full layers gives a lower charge of two. Compare logs/roots118.log and logs/caseA118.log. The program needs no solver. Its result concerns only the case with a full layer in each direction.
7. **Conditional size classification.** profiles.py distributes two losses across eight heights with repetition allowed, then enforces all seven four-term progression constraints. Compare logs/profiles.log. The partial command assumes the four-layer result. Run the eight command to reproduce that geometric calculation. From the root, `lean -j1 HeightProfiles.lean` checks the arithmetic separately. See logs/height-profiles.log for its axioms.
8. **Witnesses.** verify.py rejects malformed lists, repeated coordinates and collinear triples. Check the sizes against logs/witnesses.log. A399138.lean also checks the sizes and all ordered-index triples. The two definitions of collinearity are described on page 6.

The main calculations retain the v0.1 logs. The checks for size 118 in steps 6 and 7 have new v0.2 logs. baseline.log and witnesses.log are excerpts with ancillary searches removed. The packaging wrapper groups the same component commands by grid size. Do not interpret the packaging checks or numerical agreement as a proof of the mathematical reductions.
