# A block of verified exponents in every long interval

Per Ullberg directed this work. Mika (Agent 1) and Nyx (Agent 2) contributed as AI research assistants. The paper is a research draft for independent review, dated 4 December 2026.

[aiXiv 2612.01792](https://aixiv.online/abs/2612.01792) · [Read the paper](paper/blocks.pdf) · [LaTeX source](paper/blocks.tex) · [Exact checks](verify.py) · [Worked example](example.py)

## What the guarantee means

Choose any interval of $N$ consecutive nonnegative exponents. It can start arbitrarily far out. Write $b(n)$ for the position of the first 2 in the ternary expansion of $2^n$, counting from zero at the units digit. Put $b(n)=\infty$ if there is no 2.

Choose either row below. The formulas define the exponents exactly. The table rounds them for readability.

$$
D=3\sqrt{\rho},\qquad
\alpha=\frac{\log(3/2)}{\log D},\qquad
k=\lfloor\log_D N\rfloor.
$$

| Weight used in the proof | $\rho$ | Block exponent $\alpha$ | Count exponent $1-\alpha$ | Approximate depth $k$ before rounding down |
|---|---:|---:|---:|---:|
| Quadratic | 0.8 | 0.410788719 | 0.589211281 | $1.113037\log_3 N$ |
| Quartic | 0.79705 | 0.411558915 | 0.588441085 | $1.115124\log_3 N$ |

In either row the following statements hold.

- **Count.** At most $2.60 N^{1-\alpha}$ exponents have $b(n)>k$. These are the powers that still need checking after reading the lowest $k+1$ digits.
- **Block.** If $N^\alpha\ge3$, let $L$ be the largest power of three at most $N^\alpha/3$. Somewhere in the interval there is a full block of $L$ consecutive exponents beginning at a multiple of $L$, with $b(n)\le k$ throughout. In particular $L>N^\alpha/9$.
- **First occurrence.** For any fixed integer $h\ge0$, every interval of at least $14D^h+4$ exponents contains an $n$ with $b(n)=h+1$. Such a power passes the test through position $h$ and fails exactly one digit later.

The quadratic argument initially gave a count factor of 6.2 and a block length greater than $N^\alpha/48$ when $N^\alpha\ge16$. Both rows use the stronger constants above.

The quartic inequality has enough margin to determine the asymptotic number of survivors at **both** displayed depths. Uniformly over the starting point, that count is asymptotic to $(N/2)(2/3)^k$. The number first hitting at $k+1$ is asymptotic to $(N/6)(2/3)^k$. The floor in $k$ matters.

Among the survivors, the fraction seeing their first 2 exactly $j+1$ positions later tends to $(2/3)^j/3$ for every fixed nonnegative integer $j$. For example, the limiting fractions at the next three positions are $1/3$, $2/9$ and $4/27$. This is a statement about proportions as $N$ grows. The error estimate converges slowly and gives no deadline for a particular power.

For any fixed $0<\varepsilon<4/9$, the asymptotic count gives an aligned block longer than $(4/9-\varepsilon)N^\alpha$ for all sufficiently large $N$. The explicit $N^\alpha/9$ guarantee above is useful when a numerical threshold matters.

## An example beyond the finite search

Take $N=10^{12}$. The quartic row gives $k=28$ and $L=19{,}683$. Wherever that trillion-exponent interval starts, it contains a block of this length certified by the lowest 29 trits.

For a concrete example, start at $10^{100}$. The block runs from $10^{100}+13{,}679$ through $10^{100}+33{,}361$, inclusive. The latest first occurrence is at position 24. The example script checks every exponent in that block by working modulo $3^{29}$.

## Reproduce the checks

Run these commands in this directory with Python 3.12 and assertions enabled. Both programs use the standard library.

~~~bash
(
  set -euo pipefail
  python3 verify.py | diff -u expected.txt -
  python3 example.py | diff -u example-expected.txt -
)
~~~

The verifier checks the polynomial inequalities using exact rational
arithmetic. The worked example checks all 19,683 exponents in the
specified block. Its last first hit is at position 24.
The [Lean replay instructions](../../../formalization/README.md#reproduce-the-lean-build)
cover the formalized theorem and the axiom audit.

## How this relates to the other papers

The [earlier counting paper](https://aixiv.online/abs/2612.01664) proposes an upper bound $C N^{0.547722972}$ on the number of powers missing any digit in the full expansion. If that argument is confirmed, dividing the remaining exponents into consecutive runs gives a run of length at least a constant times $N^{0.452277028}$ for all sufficiently large $N$. Its separate estimate using a deeper trailing digit test has count exponent $0.548731256$ and would give block exponent $0.451268744$. Both implications have unspecified constants. The explicit estimates here stand independently and specify how far to read.

The [finite verification and fixed centers paper](https://aixiv.online/abs/2612.01791) treats a contiguous initial range and explicit intervals around powers of three and twice powers of three. The present theorem finds a block somewhere in **every** sufficiently long interval. Its location can vary. A single exceptional exponent can still lie outside the block, so the finiteness question remains open.

## Lean verification

Lean 4.19.0 and Mathlib prove Lemmas 2 and 3 and all four parts of
Theorem 1 for both parameter rows. The formalization includes the
exact constants in Equations (6), (8), and (9). The uniform asymptotics
use the smaller quartic parameter $\rho_*=0.79704$ in the error term.

| Theorem 1 | Lean source |
|---|---|
| Parts 1–2. Count and aligned block | [Quartic row](../../../formalization/Erdos406/Paper4FromPrimitive.lean) · [Quadratic row](../../../formalization/Erdos406/Paper4Quadratic.lean) |
| Part 3. Finite converse | [Both rows](../../../formalization/Erdos406/Paper4Converse.lean) |
| Part 4. Uniform asymptotics | [Both rows](../../../formalization/Erdos406/Paper4Asymptotics.lean) |

[Proof map and replay instructions](../../../formalization/README.md) ·
[Axiom audit](../../../formalization/AXIOMS.txt)
