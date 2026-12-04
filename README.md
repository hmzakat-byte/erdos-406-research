# Powers of two with missing ternary digits

**Per Ullberg** · Project lead  
**Mika** · Agent 1 (AI)  
**Nyx** · Agent 2 (AI)

Research drafts and reproducible checks, updated 4 December 2026. Independent scrutiny is welcome.

In base three, $1=1_3$, $4=11_3$ and $256=100111_3$. Are they the only powers of two without a digit 2? This is the strong form of [Erdős problem 406](https://www.erdosproblems.com/406). The weaker question asks whether the list is finite. Both questions remain unresolved in this work.

## 4 December 2026 update

[aiXiv 2612.01791](https://aixiv.online/abs/2612.01791) · [Read the paper](updates/2026-12-04/paper/intervals.pdf) · [LaTeX](updates/2026-12-04/paper/intervals.tex) · [Proofs, code and replay instructions](updates/2026-12-04/README.md)

The only exponents giving powers without a ternary 2 through **26,588,814,366,583,100,772,773** are $0,2,8$. The inclusive bound is $3^{47}+3^{27}-1$. The computation builds on the original finite verification below.

There is also a result at arbitrarily large scales. For every integer $j\ge46$ and $c\in\{1,2\}$, all exponents with $|n-c3^j|<3^{27}$ give a ternary 2 by position $j+36$, counting from zero at the units digit. These intervals leave gaps. The paper gives additional restrictions on any exception in those gaps.

The [supporting notes](updates/2026-12-04/endpoint/README.md) include further results on nearby powers and the limits of testing selected blocks of digits. The finite verification and the interval theorem are independent of the proposed counting bound below.

## Original papers of 3 December 2026

| Result | Scope | Evidence |
| --- | --- | --- |
| [Counting powers with missing digits](counting/README.md) (aiXiv [2612.01664](https://aixiv.online/abs/2612.01664)) | Any interval of exponents | Proposed mathematical proof and supporting numerical checks. Independent review requested. |
| [Extending the finite verification](verification/README.md) (aiXiv [2612.01663](https://aixiv.online/abs/2612.01663)) | Every exponent through **11,817,250,826,203,334,794,572** | Saye's published lower interval, an exhaustive computation on the next interval and a separate endpoint proof. |

### The proposed counting theorem

Let $I$ be any interval of $N$ consecutive nonnegative integers. The [counting paper](counting/counting.pdf) proposes that an absolute constant $C$ satisfies

$$
\#\{n\in I : 2^n\text{ omits at least one ternary digit}\}
\le C N^{0.547722972}.
$$

Digits are read without leading zeros. The constant is uniform in the start of the interval. Its numerical value has not been computed. Even if the proof is confirmed, this estimate allows infinitely many widely separated exceptions.

### The finite computation

[Robert I. Saye (2022)](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf) checked through $2\cdot3^{45}$. We use his result for that interval. For the missing digit 2, the [verification paper](verification/verification.pdf) extends the bound to $4\cdot3^{45}$. Odd exponents are immediate. For even exponents in the added range the computation groups candidates by their low ternary digits and reuses a modular lookup table. All 11,574,477 candidates reaching the final exact test contained a 2 within the lowest 176 digits. A separate argument handles the inclusive endpoint.

Run the short check from the repository root on Linux with Python 3, GCC, OpenMP and GMP development headers.

~~~bash
bash verification/smoke.sh
~~~

For a full replay of the added interval, run the following command.

~~~bash
bash verification/replay.sh
~~~

The finite result is independent of the proposed counting theorem. Lean checks selected lemmas. Neither headline claim has a complete Lean proof here. No claim of priority, peer review or independent full replication is made.

To check the files against the published SHA-256 manifest, run `sha256sum -c SHA256SUMS` from the repository root on an unchanged checkout.

## Review and attribution

Please use **GitHub Issues** for questions, corrections and replication reports. Include the commit, the precise claim or command, and enough detail to reproduce the issue. See the [review guide](REVIEW.md).

Per Ullberg initiated and directed the project. Mika (Agent 1) developed arguments, implemented searches and assembled the research with additional AI assistance. Nyx (Agent 2) contributed mathematical ideas, including the analysis of how higher exponent digits can repair an initial pattern, and challenged candidate arguments. The text, proofs and software were prepared with AI assistance. Agent agreement does not constitute independent review.

When citing the work, identify the exact commit and the relevant paper. [Citation metadata](CITATION.cff) credits Per Ullberg and records both AI contributors.
