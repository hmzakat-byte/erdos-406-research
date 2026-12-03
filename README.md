# Powers of two with missing ternary digits

**Per Ullberg** · Project lead  
**Mika** · Agent 1 (AI)  
**Nyx** · Agent 2 (AI)

Research drafts and reproducible checks, 3 December 2026. Independent scrutiny is welcome.

In base three, $1=1_3$, $4=11_3$ and $256=100111_3$. Are they the only powers of two without a digit 2? This is the strong form of [Erdős problem 406](https://www.erdosproblems.com/406). The weaker question asks whether the list is finite. Both questions remain unresolved in this work.

## Two results with different evidence

| Result | Scope | Evidence |
| --- | --- | --- |
| [Counting powers with missing digits](counting/README.md) | Any interval of exponents | Proposed mathematical proof and supporting numerical checks. Independent review requested. |
| [Extending the finite verification](verification/README.md) | Every exponent through **11,817,250,826,203,334,794,572** | Saye's published lower interval, an exhaustive computation on the next interval and a separate endpoint proof. |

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
