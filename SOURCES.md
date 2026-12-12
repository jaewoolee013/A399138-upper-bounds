# Provenance and scope

**Status.** This is an unsigned working draft supplied for critical reading. The human initiator chose the question and targets, directed the investigation and requested cross-checks. ChatGPT developed the arguments, wrote and ran the programs, prepared the Lean proofs and drafted the text. The two paths for each finite check were developed in the same AI-assisted project. No AI system is listed as an author. Claude Opus reported separate calculations reproducing the two upper bounds and described the remaining profiles at 118 points. Its original code and logs were unavailable for review. This motivated the new checks on page 5. See [REVIEW.md](REVIEW.md) for a comparison. The mathematical conclusions depend on the arguments and programs provided here.

## Prior work and data

- [OEIS A399138](https://oeis.org/A399138) defines the sequence and credits earlier contributions, including the 74-point result by Zihan Zhuang and the upper bound of 97 by Edd Withers.
- [Aleksei Kudriashov, arXiv:2609.25133](https://arxiv.org/abs/2609.25133) reports the smaller exact values and a 94-point construction. Use the [author’s repository](https://github.com/iwasborninbali/oeis-A399138) for later corrections and the upper bound of 90. Its earlier use of full and almost-full plane catalogues is relevant prior work. This note does not rely on a conjectured layer profile.
- [Naoto Nishida, arXiv:2612.00585](https://arxiv.org/abs/2612.00585), Proposition 5 and Appendix A, is the source of the 74-point list. The coordinates were transcribed into proof/data/nishida7.json and the Lean list w7.
- proof/data/s8_311.json and w8 contain a 94-point witness found during this project. No new lower record is claimed. The planar catalogues were generated in this project. No third-party solver or external proof archive is bundled.

## Reuse

This draft proposes no blanket licence. Credit the original sources for earlier results and coordinate data. Any terms selected by a depositor for original material should respect the rights in all third-party material. No institutional endorsement or priority is implied.
