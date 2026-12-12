# Upper bounds for no-three-in-line sets in two cubic grids

**A399138 · computational draft v0.2 · 12 December 2026**

**Author:** Lee Jaewoo (이재우), Sungkyunkwan University · jaewoolee013@gmail.com

[Read the six-page note (PDF)](A399138-note.pdf) · [Reproduction guide](REPRODUCE.md) · [Review scope](REVIEW.md) · [Source credits and scope](SOURCES.md)

Let a(n) be the largest number of points of {0,…,n−1}³ with no three distinct points on a common real line. The calculations in this draft give the following intervals.

| Side | Known size reproduced | Size excluded | Proposed upper bound |
|---|---:|---:|---:|
| 7 | 74 | 89 and above | 88 |
| 8 | 94 | 119 and above | 118 |

The exact maxima remain open in this work. In particular, it does not settle whether configurations of size 75 or 95 exist. No claim of priority, independent human review or OEIS acceptance is made.

## Argument in brief

Each coordinate layer has capacity 2n. At either exclusion threshold the sum of unused capacity in each direction is at most nine. If all three directions contain a full layer, choose one in each direction and bound the remaining layers using all full and almost-full planar patterns. Otherwise, the deficient direction forces three equally spaced 13-point layers at side seven, or four consecutive 15-point layers at side eight. Each case has its own finite elimination program.

## What changed in v0.2?

Page 5 gives a necessary condition for a set of 118 points. At least one direction must have six layers with 15 points and two with 14. Up to reversal, the 14-point heights must be {3,4}, {2,5} or {3,6}, counting from zero. **The realizability of all three profiles is open here.** The result does not imply an upper bound of 117.

Run `sh replay.sh partial` for the new computations and `sh replay.sh eight` for the four-layer obstruction used by the classification. [HeightProfiles.lean](HeightProfiles.lean) proves the arithmetic step with the geometric restrictions as hypotheses. See the [axiom output](logs/height-profiles.log).

## What is certified?

- [Lean 4.24.0](A399138.lean) checks concrete 74- and 94-point lists under the integer determinant definition, and selected lemmas. See [axiom output](logs/lean.log).
- The **upper bounds** rely on exhaustive programs in [proof](proof/) and recorded [logs](logs/). They are not Lean theorems. Two implementations share the reductions and data.
- ChatGPT developed the arguments, code and exposition with human direction. See [disclosure](SOURCES.md).
- **Independent reimplementation.** Claude (Anthropic) rechecked both upper bounds with separate code that shares nothing with [proof](proof/). All key intermediate counts agree. The source code and logs are in [verification-claude](verification-claude/), and [REVIEW.md](REVIEW.md) summarises them. Both checks use the same case split, and neither has a DRAT certificate.

For a short check, run `sh replay.sh points` with Python 3. For all computations, follow [REPRODUCE.md](REPRODUCE.md). Please report a counterexample with coordinates, or a discrepancy with the command, environment and first differing count, to jaewoolee013@gmail.com or as a GitHub issue.

## Licence

Code: MIT. Text and data written for this project: CC BY 4.0. See [LICENSE](LICENSE). Coordinates and results from earlier work remain credited to their sources in [SOURCES.md](SOURCES.md).
