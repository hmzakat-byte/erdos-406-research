# Erdős 406 · Wider intervals and the limits of propagation

Per Ullberg, with AI assistance from Mika (Agent 1) and Nyx (Agent 2).

These research notes are available for independent review. The conjecture remains open. No claim of priority is intended.

## What is now verified

The only powers without a ternary 2 through the inclusive exponent
$$
 26{,}588{,}814{,}366{,}583{,}100{,}772{,}773
$$
are still $1,4,256$. This uses the [earlier verification through $3^{47}$](../earlier/scale46/). The new calculation adds $3^{27}-1$ exponents immediately above that endpoint.

The stronger conclusion works at **every** scale $j\ge46$. For $c=1,2$,
$$
 |n-c3^j|<3^{27}\quad\Longrightarrow\quad
 2^n\text{ has a ternary 2 by position }j+36.
$$
Positions start at zero. There are more than 15 trillion exponents in each of these intervals. For $j\ge76$ the bound improves to $j+5$. There are still gaps between intervals.

One individual exponent beyond the previous endpoint illustrates why it matters to go deep. Take
$$
 n=26{,}588{,}814{,}362{,}914{,}297{,}560{,}018.
$$
Its lowest 77 trits are all 0 or 1. The next trit is 2. This is the latest first hit anywhere in the newly added range. Computing $2^n\bmod3^{78}$ suffices to check it.

## What any remaining exception must satisfy

* It has $n=2s$. Even if subtraction and repeated terms are allowed, writing $n$ as a sum of signed powers of three requires at least **14 terms**. Both the ordinary and balanced ternary expansions of $s$ have at least **12 nonzero trits**.
* In **any 50,001 consecutive exponents**, at most three powers pass even the lowest 165 trits. If there are three, exactly one consecutive gap is 2. For three wholly clean powers this requires a pair $X,4X$ with no adjacent ones in $X$.
* The full equality to $2^n$ also forces a restriction deep inside the digit string. For each fixed positive fraction of the word, two different blocks of that length must differ in arbitrarily many places as $n$ grows, even if the blocks overlap. This last result has no numerical threshold here.

## How far survival propagates

The [three-window theorem](../windows/proof.md) forbids seven survivors among twelve geometrically related exponents. The limit of six is sharp at both required centers. We have concrete examples attaining it and a separate asymptotic argument with the leading ternary digit of the exponent fixed at the actual scale. Beyond the last digit of the original power, the zero tail itself prevents the required six companions.

Changing selected clean digits gives a way to construct corresponding exponent shifts. A Fourier estimate controls how many shifts are small. For large $J=\lfloor\log_3 n\rfloor$, if the lowest
$$
 K=J+\lfloor\sqrt J/40\rfloor
$$
digits are clean, at least $2^{0.19J}$ other positive exponents within $n\exp(-0.005\sqrt J)$ also pass. All changes inside the tested suffix can be confined to one chosen stretch of $\lfloor J/3\rfloor$ positions in its upper half. This can preserve all three sampled windows at a suitable internal scale.

**The missing implication is precise.** These nearby exponents have flexible shifts. The contradiction requires six shifts of the form $C3^j(3^h-3^u)$ for a common eligible $C,j,u$, and survival at the three windows for that same scale. Counting more flexible shifts cannot by itself supply this geometry. Any proof by this route would have to use additional information about the whole power at internal scales.

## Reading and verification

| Note | Contents |
|---|---|
| [intervals.md](intervals.md) | Extended endpoint, sharp lag, infinite intervals and additional coefficient classes |
| [weights.md](weights.md) | Sparse exponent exclusions, proofs and witnesses |
| [neighbors.md](neighbors.md) | Sharp 165-trit local restriction and results for long interior and leading intervals |
| [blocks.md](blocks.md) | Subspace Theorem proof for arithmetic relations between parts of one power |
| [companions.md](companions.md) | Exact flip identity, Fourier estimate and multiplicity |
| [terminal.md](terminal.md) | Sharpness at the two terminal centers and obstruction beyond the last digit |
| [sharp-examples.md](sharp-examples.md) | Concrete sharp examples and the extension with variable coefficient |

Run `python -B check.py` from this directory for the short witness checks. Compare the output with [quick-check.txt](quick-check.txt). Each note explains its proof or the commands for a full replay. Use Python 3.12 with assertions enabled. The code uses the standard library. Some full searches take several minutes.

The [three-window proof](../windows/proof.md) and [finite certificate](../windows/README.md) are included separately. For the manuscript and the supporting scans see the [repository guide](../README.md).

No end-to-end proof assistant verification or independent external replication is claimed. The asymptotic counting extension depends on the earlier analytic argument. The new interval calculation and the sparse exponent tests do not depend on it.
