# Ternary digits of powers of two

**Per Ullberg**, with AI assistance from Mika (Agent 1) and Nyx (Agent 2).

[Erdős problem 406](https://www.erdosproblems.com/406) asks whether only finitely many powers of two omit the digit 2 in base three. This work investigates the stronger conjecture that the only such powers for nonnegative exponents are $2^0=1$, $2^2=11_3$ and $2^8=100111_3$.

**Revision of 5 December.** The [current manuscript](paper/intervals.pdf) extends the inclusive bound to $3^{47}+2\cdot3^{37}$. See [Scans III and IV](../2026-12-05/two-ends/) for the new code and records, and the [Lean theorem map](../../formalization/) for the exact proof scope.

The original calculations in this directory exclude any further exception through the inclusive exponent

$$
3^{47}+3^{27}-1=26{,}588{,}814{,}366{,}583{,}100{,}772{,}773.
$$

They also cover infinitely many intervals beyond that bound. For $j\ge46$ and $c\in\{1,2\}$, every exponent satisfying $|n-c3^j|<3^{27}$ gives a 2 by ternary position $j+36$, counting the units position as zero. These intervals leave gaps. **The general conjecture remains open.**

For a result in every sufficiently long interval, see the separate [fourth paper on uniform blocks](uniform-blocks/). Its explicit estimates are independent of these finite scans.

## Manuscript and supporting calculations

| Location | What it contains |
|---|---|
| [Manuscript (PDF)](paper/intervals.pdf) and [paper files](paper/) | Main results and proof |
| [Historical verification](../../verification/) | Initial range needed for the contiguous bound |
| [Earlier scan at scale 45](earlier/scale45/) | Supporting computation extending the historical range |
| [Earlier scan at scale 46](earlier/scale46/) | Continuation of the verification through $3^{47}$ |
| [Endpoint and intervals](endpoint/intervals.md) | Extension by $3^{27}-1$ exponents and proof of the infinite family |
| [Additional restrictions](endpoint/README.md) | Sparse exponents, neighboring powers, digit blocks and related results |
| [Three windows](windows/README.md) | Proof, finite search and replay instructions for twelve related exponents |
| [Sharpness examples](endpoint/sharp-examples.md) | Exact examples showing why the three-window bound cannot be strengthened without further hypotheses |

## Reproducing the results

For a short check of the supplied witnesses and the three-window records, run these commands from the repository root with Python 3.12 and assertions enabled.

```sh
cd updates/2026-12-04/endpoint
python -B check.py
python -B six_templates.py
cd ../windows
python -B check.py
python -B verify.py
```

The short checks use saved search results. To reproduce the full contiguous exponent bound, start with the [historical computation in `verification/`](../../verification/) at the repository root. Then follow the instructions for [scale 45](earlier/scale45/) and [scale 46](earlier/scale46/). Finally, run `python -B radius.py` and `python -B bridge.py` from [endpoint](endpoint/). Compare their outputs with [radius.log](endpoint/radius.log) and [bridge.log](endpoint/bridge.log).

The [three-window search](windows/README.md) is a separate calculation. Its full replay also needs Node.js. The proof of the contiguous bound does not depend on that search. The mathematical arguments and computational certificates are provided for independent review. No formal proof-assistant verification is claimed.
