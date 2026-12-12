# What was reproduced in v0.2

The main results are the same proposed upper bounds as in v0.1. The new material concerns a possible set of **118** points. It leaves the bound **117 open**.

## Evidence available here

1. The two checks of each main exclusion are included with their source, tables and logs. They share mathematical reductions. The checks for side eight exclude 119 points even without using the partial result on page 5.
2. To test 118 points when all directions have a full layer, this project implemented the deficit argument with a budget of ten. Of 49,375 valid unions of three chosen full layers, 7,524 pass the initial charge test. The program examines 11,137 fourth-layer branches and leaves zero unresolved. These counts refer to stages of the search, not to configurations of 118 points.
3. Consequently at least one direction has no full layer. Using the four-layer exclusion on page 4, only four ordered size vectors remain, or three up to reflection. The two heights carrying 14 points are {3,4}, {2,5} or {3,6}, with {1,4} the reverse of the last. Indices start at zero. The other six layers carry 15 points each. There may be many arrangements per vector, or none.
4. The Lean theorem `HeightProfiles.classify` assumes the numerical consequences of the geometric exclusions. It verifies the arithmetic classification. The geometric exclusions still depend on the programs.

See [REPRODUCE.md](REPRODUCE.md) for commands. A valid construction of size 118 would make the side-eight upper bound sharp. An exclusion of all three classes would yield the stronger upper bound 117.

## Independent check by Claude

Claude (Anthropic) checked the results separately, with code written from scratch that shares no code with proof/. The first check reached 88 and 120. The second reproduced 118. Its source code, logs and controls were added after v0.2 in [verification-claude](verification-claude/): A399138-independent-check.zip covers 88 and 120, and A399138-118-independent-check.zip covers 118. When v0.2 was written, only the written account was available. The comparison below is not a premise of the proofs.

| Check | Claude package (verification-claude/) | Programs in proof/ |
|---|---|---|
| Side-eight planar catalogues | 380 full and 79,968 near-full | Same counts, with sorted catalogue comparison |
| Four equally spaced layers, 15 points each | 800,879,520 pairs, 378,835,965 after filtering, 13,461,443 triples, zero quadruples | Same counts for the middle pair, plus an alternative anchoring with zero quadruples |
| Three full directions, target 119 | 144 residual cases after additional planar tests, reportedly excluded with CP-SAT | 465 initial ties, 633 fourth-layer branches, none survives |
| Three full directions, target 118 | 1,274 residual cases reportedly excluded with CP-SAT | 7,524 initial unions after the first filter, 11,137 fourth-layer branches, none survives |
| No full layer in one direction, target 118 | Three profiles up to reversal, unresolved | Same conditional profiles, with a Python enumeration and a Lean arithmetic proof |

The residual counts differ because the algorithms stop for refinement at different stages. No one-to-one comparison of those residual lists is claimed. The included searches do not require CP-SAT. Agreement between AI-assisted checks is useful for detecting mistakes, but cannot rule out shared errors in the reductions. No independent human review, publication or priority is claimed.
