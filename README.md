# Powers of two with missing ternary digits

[![Project DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24870347.svg)](https://doi.org/10.5281/zenodo.24870347)

**Per Ullberg** · Project lead  
**Mika** · Agent 1 (AI)  
**Nyx** · Agent 2 (AI)

Research drafts and reproducible checks. Lean verification updated 18 December 2026. Independent scrutiny is welcome.

In base three, $1=1_3$, $4=11_3$ and $256=100111_3$. Are they the only powers of two without a digit 2? This is the strong form of [Erdős problem 406](https://www.erdosproblems.com/406). The weaker question asks whether the list is finite. Both questions remain unresolved in this work.

**Verified through exponent 26,589,714,926,769,285,282,513.** The only exceptions in that range are 0, 2 and 8. Beyond it we can guarantee long stretches of exponents whose powers contain a 2. We cannot yet exclude every isolated exception.

**Repeated blocks and carries, 18 December.** For a number $X$ with only ternary zeros and ones, any sufficiently long repeated block in $2^sX$ comes from at most **three** incoming carries. For eight doublings, 17 trits suffice and 16 can fail. The [fifth paper](https://aixiv.online/abs/2612.07003) also gives a conditional result for neighboring powers. Suppose an unbounded sequence of clean powers of ternary length $m$ has $m^{2-\log_3 2+o(1)}$ pairs of equal blocks of width $\lfloor\log_3 m\rfloor$. At every fixed nonzero exponent offset the neighboring powers then have at least $(1/4-o(1))m$ twos. The collision hypothesis remains unproved. See the [interactive calculator](updates/2026-12-18/Erdos406-collisions.html), [proofs and replay](updates/2026-12-18/) and [Lean scope](updates/2026-12-18/collisions/formal/collision.md).

**Stopping after the last exponent digit, 17 December.** Let $m$ be the ternary length of $n>8$. Read $2^n$ from the right, with the units position numbered zero. If the lowest four digits contain no 2, the [normalization table](updates/2026-12-17/stopping/) writes $n=a+3^r u$ with $3\nmid u$. For $u<3^{32}$, the first 2 occurs by position **$m+72$**. The exponent $3^{86}\cdot521449968275774$ attains this bound at position 189. Under separate tests comparing the digits of the exponent and the power, **$m+53$** suffices at any multiplier length.

[Read the revised Paper 3](updates/2026-12-17/paper/intervals.pdf), [replay the new searches](updates/2026-12-17/stopping/), [check the earlier runs](updates/2026-12-17/earlier-replays.md), or inspect the [Lean witnesses](formalization/Erdos406/ZeroTail.lean). These results restrict an individual exponent. The question of whether every $n>8$ gives a 2 among the lowest $4m$ digits remains open.

**Leading digits and carries, 12 December.** For $8<n<83{,}130{,}157{,}078{,}217$, the first **79** ternary digits of $2^n$ contain a 2. For even exponents, **76** suffice. Both widths are sharp. This locates a 2 within part of the range above. The [new scan and replay guide](updates/2026-12-12/leading/) give the upper bounds. Lean independently checks [both sharp examples](formalization/Erdos406/LeadingWitnesses.lean) and [what the complete sequence of binary carries determines](formalization/Erdos406/ExactCarries.lean).

**Paper 3, revised 5 December.** For every $3^{47}<n\le 3^{47}+2\cdot3^{37}$, reading the first and last 56 ternary digits of $2^n$ finds a 2. Exactly one exponent needs all 56. The [5 December manuscript](updates/2026-12-04/paper/intervals.pdf) gives the proof and the [replay guide](updates/2026-12-05/two-ends/) includes both searches, raw logs and a short check of that exponent.

There is also a limit to testing just the ends. For infinitely many widths $h$, **every** admissible pair of leading and trailing words occurs on $4^s$ in every sufficiently late interval of $40\cdot3^{2h-2}$ indices. The [Lean proof](formalization/Erdos406/TwoEnds.lean) of this assertion uses no scan assumptions.

## Cite the research software

For the exact code, proofs and logs in [release v1.0.1](https://github.com/hmzakat-byte/erdos-406-research/tree/v1.0.1), cite

> Ullberg, P. (2026). *erdos-406-research: Computational Verification and Lean 4 Formalization for Erdős Problem #406* (v1.0.1) [Software]. Zenodo. https://doi.org/10.5281/zenodo.24870348

The [project DOI](https://doi.org/10.5281/zenodo.24870347) covers all releases. Cite the relevant paper separately for its mathematical results. For work on a later checkout, also record the commit.

## Five research papers

| Paper | Main result | Materials |
|---|---|---|
| **5. [Block collisions, carry rigidity and neighboring powers of two in base three](updates/2026-12-18/paper/collisions.pdf)** | Sharp three-carry theorem, digit certificates and conditional neighboring-power limits | [aiXiv 2612.07003](https://aixiv.online/abs/2612.07003) · [LaTeX](updates/2026-12-18/paper/collisions.tex) · [Proofs and replay](updates/2026-12-18/) |
| **4. [Uniform blocks of exponents forcing a ternary 2 in powers of two](updates/2026-12-04/uniform-blocks/paper/blocks.pdf)** | A growing block in every sufficiently long interval, with an explicit bound on how far to read and an asymptotic count of powers that pass the digit test | [aiXiv 2612.01792](https://aixiv.online/abs/2612.01792) · [Proof and checks](updates/2026-12-04/uniform-blocks/) |
| **3. [Verified intervals and restrictions on exceptional exponents](updates/2026-12-17/paper/intervals.pdf)** | Verification through $3^{47}+2\cdot3^{37}$, infinitely many specified intervals and sharp stopping bounds | [aiXiv 2612.01791](https://aixiv.online/abs/2612.01791) · [LaTeX](updates/2026-12-17/paper/intervals.tex) · [New scans](updates/2026-12-17/stopping/) · [Earlier records](updates/2026-12-04/) |
| **2. [Counting powers with missing digits](counting/counting.pdf)** | Proposed upper bound on how many powers omit any digit in the full expansion | [aiXiv 2612.01664](https://aixiv.online/abs/2612.01664) · [Proof and checks](counting/) |
| **1. [Extending the finite verification](verification/verification.pdf)** | Original extension of Saye's range through $4\cdot3^{45}$ | [aiXiv 2612.01663](https://aixiv.online/abs/2612.01663) · [Code and records](verification/) |

## What the powers of N mean

Take **any** interval of $N$ consecutive nonnegative exponents. Call an exponent unresolved at position $k$ if the lowest $k+1$ ternary digits of its power of two contain no 2. An unresolved power may have a 2 farther along.

The [fourth paper](updates/2026-12-04/uniform-blocks/) gives two explicit choices. Put $D=3\sqrt{\rho}$, $\alpha=\log(3/2)/\log D$ and $k=\lfloor\log_D N\rfloor$. The decimal exponents below are rounded.

| Test | Block length exponent $\alpha$ | Unresolved count exponent $1-\alpha$ |
|---|---:|---:|
| Quadratic weight, $\rho=0.8$ | 0.410788719 | 0.589211281 |
| Quartic weight, $\rho=0.79705$ | **0.411558915** | **0.588441085** |

For either test, at most $2.60N^{1-\alpha}$ exponents remain unresolved. When $N^\alpha\ge3$, the interval contains a consecutive block of length greater than $N^\alpha/9$ in which **every** power has a 2 by position $k$. As $N$ grows, about one third of the unresolved powers encounter their first 2 at the very next position, uniformly in the starting point.

For example, every trillion consecutive exponents contain a block of **19,683** certified by the lowest 29 digits. The [worked example](updates/2026-12-04/uniform-blocks/example.py) finds one near $10^{100}$.

Run the exact polynomial checks and the example from the repository root with Python 3.

~~~sh
python3 updates/2026-12-04/uniform-blocks/verify.py
python3 updates/2026-12-04/uniform-blocks/example.py
~~~

### Comparison with the earlier counting argument

The [second paper](counting/proof/02-balance.md) proposes two further estimates. **If those arguments hold**, the block exponents below follow by counting how many blocks can contain an exception.

| Earlier test | Upper bound on count | Guaranteed block length up to an unspecified constant |
|---|---:|---:|
| Deeper trailing digits, testing for a 2 | $O(N^{0.548731256})$ | $\gg N^{0.451268744}$ |
| Whole power, testing for all three digits | $O(N^{0.547722972})$ | $\gg N^{0.452277028}$ |

The explicit estimates in paper 4 have a separate proof. All these bounds still allow isolated exceptions.

## The verified range starting at zero

The only exponents giving powers without a ternary 2 through **26,589,714,926,769,285,282,513** are $0,2,8$. The inclusive bound is $3^{47}+2\cdot3^{37}$. The [third paper](updates/2026-12-04/paper/intervals.pdf) builds on the original finite verification below.

There is also a result at arbitrarily large scales. For every integer $j\ge46$ and $c\in\{1,2\}$, all exponents with $|n-c3^j|<3^{27}$ give a ternary 2 by position $j+36$, counting from zero at the units digit. These intervals leave gaps. The paper gives additional restrictions on any exception in those gaps.

The [supporting notes](updates/2026-12-04/endpoint/README.md) include further results on nearby powers and the limits of testing selected blocks of digits. The finite verification and the interval theorem are independent of the proposed counting bound.

### Replaying the original verification

[Robert I. Saye (2022)](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf) checked through $2\cdot3^{45}$. We use his result for that interval. For the missing digit 2, the [verification paper](verification/verification.pdf) extends the bound to $4\cdot3^{45}$. Odd exponents are immediate. For even exponents in the added range the computation groups candidates by their low ternary digits and reuses a modular lookup table. All 11,574,477 candidates reaching the final exact test contained a 2 within the lowest 176 digits. A separate argument handles the inclusive endpoint.

For the subsequent extensions, see the [earlier computations](updates/2026-12-04/README.md) and [Scans III and IV](updates/2026-12-05/two-ends/). Run the short check for paper 1 from the repository root on Linux with Python 3, GCC, OpenMP and GMP development headers.

~~~bash
bash verification/smoke.sh
~~~

For a full replay of the interval added in paper 1, run the following command.

~~~bash
bash verification/replay.sh
~~~

## Lean 4 verification

The [Lean 4 and Mathlib project](formalization/) builds with Lean 4.19.0 and Mathlib v4.19.0. Its [theorem map](formalization/README.md) and [axiom audit](formalization/AXIOMS.txt) document 208 named declarations. The [project-wide theorem audit](formalization/THEOREMS.txt) covers all 939 theorem declarations across 76 imported project modules, including generated theorems. Both checks report only standard Lean axioms.

- **Stopping and paired tests.** Lean proves the [exact residue list](formalization/Erdos406/ZeroCenters.lean), checks the first occurrences at positions 189, 104 and 98, and computes the [two weights and nine costs](formalization/Erdos406/ZeroCosts.lean) for the 104 example. The conditional reduction uses the three search bounds as premises. The exhaustive C++ traversals establish the numerical upper bounds outside Lean.
- **Papers 1 and 3.** Lean checks the periodicity and interval coverage arguments with the stated finite scan results as explicit premises. The five exceptional offsets in Paper 3 have a direct algebraic proof in Lean. The revised Paper 3 adds the simultaneous prescription proof, reconstruction from paired residues and a reduction of sharpness to a finite scan. Lean now checks [the exact width of the extremal example](formalization/Erdos406/SharpVerified.lean) directly. Proving uniqueness still requires the other survivors.
- **Paper 5.** The [separate Lean file](updates/2026-12-18/collisions/formal/Collision.lean) checks the modular criterion for repeated blocks, the counting bounds and local consequences. Its [17 axiom reports](updates/2026-12-18/collisions/formal/Collision.log) are separate from the main build. The carry theorem, exhaustive thresholds and conditional limit laws have written or computational proofs outside Lean.
- **Leading digits and carries.** Lean proves the carry characterization, the shared-path example, the precise leading digits at both record exponents and the four-candidate reduction. The last reduction assumes the stated window inequalities. The interval-wide bounds also require the external enumeration.
- **Paper 4.** Lean proves all four parts of Theorem 1 for both parameter rows. This includes the explicit interval count and aligned block, the finite converse for the first ternary 2, and both uniform asymptotics. [Theorem map and build instructions](formalization/README.md)
- **Paper 2.** Lean checks the balance, numerical comparisons and conditional count. The count assumes Eq. (W).

The [Lean replay instructions](formalization/README.md#reproduce-the-lean-build) use the pinned toolchain and dependency revisions and compare the build's axiom audit with the recorded result. The [Paper 4 replay instructions](updates/2026-12-04/uniform-blocks/#reproduce-the-checks) also cover the exact Python verifier and worked example. The [handoff](formalization/HANDOFF.md) records the scope of each formalization.

To check the files against the published SHA-256 manifest, run `sha256sum -c SHA256SUMS` from the repository root on an unchanged checkout.

## Review and attribution

Please use **GitHub Issues** for questions, corrections and replication reports. Include the commit, the precise claim or command, and enough detail to reproduce the issue. See the [review guide](REVIEW.md).

Per Ullberg initiated and directed the project. Mika (Agent 1) developed arguments, implemented searches and assembled the research with additional AI assistance. Nyx (Agent 2) contributed mathematical ideas, including the analysis of how higher exponent digits can repair an initial pattern, and challenged candidate arguments. The text, proofs and software were prepared with AI assistance. The reported builds, axiom audits and search replays are project checks. We make no claim that the human author independently verified every proof or reproduced every computation. This clarification also applies to the original disclosure bundled in the immutable v1.0.1 archive.

When citing the work, identify the exact commit and the relevant paper. [Citation metadata](CITATION.cff) credits Per Ullberg and records both AI contributors.
