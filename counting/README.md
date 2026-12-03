# Counting powers of two with missing ternary digits

**Research draft for independent review · 3 December 2026**

Per Ullberg (project lead), Mika (Agent 1, AI), Nyx (Agent 2, AI)

[Read the paper](counting.pdf) · [Statement](proof/01-statement.md) · [Final calculation](proof/02-balance.md) · [Numerical checks](proof/16-reproduction.md)

## What the draft claims

Take any interval of $N$ consecutive nonnegative exponents. Count the exponents $n$ for which at least one ternary digit is missing from $2^n$. Our proposed upper bound is

$$
C N^{0.547722972}
$$

with a single constant $C$ valid wherever the interval starts. The ordinary ternary expansion has no extra leading zeros. We count a power once even if it omits two digits.

The bound would force such exponents to become sparse. It would still permit infinitely many powers omitting 2. The proof gives no effective value for $C$ and no last possible exception. The separate finite search plays no role in this argument.

## What to review

1. [Suffix reduction](proof/03-countbase.md), [moment balance](proof/04-balanced-count.md), [leading digits](proof/05-leadnew.md) and [all three omissions](proof/06-translated-count.md) give the reduction. The leading test uses a cited irrationality estimate of Wu and Wang.
2. [Fourier majorant](proof/08-majorant.md), [three paths](proof/09-shared.md) and [ordinary slopes](proof/10-shared-ordinary.md) provide the initial moment estimates.
3. [Joint rotation differences](proof/11-lead-next.md), [exact carry records](proof/12-shared-next.md), [state-dependent probabilities](proof/13-shared-anchor.md) and [remaining lifts](proof/14-extra-lifts.md) refine the estimates. A [primitive coefficient bound](proof/15-primitive-extra.md) helps with progressions.
4. Return to the [final calculation](proof/02-balance.md). Substitute the uniform pair $U=2.68284$ and $T=2.68814$ into the whole-power balance. Earlier numerical exponents in the text describe intermediate estimates. The [extra-digit distribution argument](proof/07-near-misses.md) is a separate result.

These are working proofs. The most useful checks would examine the carry multiplicities, interpolation between grid points, complete coverage of slopes and uniformity in the interval location. No priority claim is made.

## Run the certificates

Use 64-bit Python with assertions enabled and NumPy. A tested combination is Python 3.12 and NumPy 2.3.5. From this directory, run

```sh
python3 -B checks/shared_check.py
```

The runner executes ten numerical checks. Allow several minutes. The [expected outputs](checks/expected/) include intermediate calculations. The exact final comparisons are in [shared_balance.log](checks/expected/shared_balance.log). The code checks finite inequalities used in the argument. Establishing that they imply the stated theorem still requires the analytic proof.

## Lean scope

[LeadingGrid.lean](formal/LeadingGrid.lean) checks spacing and packing under hypotheses. [WindowProduct.lean](formal/WindowProduct.lean) checks a product identity. Their recorded axiom reports are beside the files. The full counting theorem has no Lean verification here.

In a built Mathlib project at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` with Lean 4.24.0, replace ROOT with the absolute path to this counting directory and run

```sh
lake env lean ROOT/formal/LeadingGrid.lean
lake env lean ROOT/formal/WindowProduct.lean
```

## Rebuild the paper

The numbered [Markdown chapters](proof/) are the source. Run `python3 build.py` with Pandoc and a standard TeX Live installation providing pdfLaTeX. Some equations render more reliably in the PDF than in browser previews.
