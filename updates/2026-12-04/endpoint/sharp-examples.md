# Exactly six powers can pass the three windows

Number ternary positions from zero. A word is clean if all its trits are 0 or 1.
Put $s=j+1$, $p=3^s$, and $d_h=3^h-1$. We take the first exponent $n$ as the endpoint and test

$$
 n_h=n+C3^{s-1}d_h,\qquad 0\le h\le11.
$$

These are the twelve scales with common offset $n-C3^{s-1}$.
The windows start at $0,s,2s$. Their widths depend on the coefficient class.

| Class represented by $c$ | Widths | $k$, width of last window |
|---|---|---:|
| $1,-1$ | $103,104,105$ | 105 |
| $2,-2$ | $59,61,63$ | 63 |

The [six-of-twelve theorem](../windows/proof.md) allows at most six powers to pass all three windows.
**Six is attained for each literal positive coefficient**, even with the extra demand that the endpoint be clean in every position through the end of the last window.
If we can vary $C$ within the stated congruence class, **all six survivors can be clean in every one of those positions**. Both constructions lift to genuine powers of two.

## The common calculation

Write $g=-2$, $U=\log(g)/3$ in the 3-adic integers, $q=3^k$ and $M=p^2q$. All shifts $n_h-n$ are even. For $X=2^n\bmod M$ and $s>k$ we have

$$
 2^{n_h}\equiv X+p\,d_h CUX+
 p^2d_h^2 C^2 U^2 X/2 \pmod M.
$$

Indeed $g^{C3^{s-1}d_h}=\exp(p\,d_h CU)$.
Terms of degree $m\ge3$ have valuation at least $ms-(m-1)/2\ge3s-1\ge2s+k$. Division by 2 uses its modular inverse.

**Why the examples give actual powers.** Each endpoint residue supplied below satisfies $X\equiv1\bmod3$. Cubing gives $v_3(4^{3^i}-1)=i+1$. Thus the even powers of 2 run through every such unit modulo $3^L$, with exponent period $2\cdot3^{L-1}$. Take $L=2s+k$. The resulting arithmetic progression of exponents contains arbitrarily large $n$, so all twelve exponents can be positive. It also meets the interior of each block $[b3^J,(b+1)3^J)$, $b=1,2$, for every sufficiently large $J$. All twelve can be kept in the same block.

We can pad the endpoint residue above position $L-1$ by *any finite number* of clean trits before lifting at the resulting larger precision. Every window result persists. This argument gives no control over the rest of the power's expansion.

## Literal coefficients

The files [six_1.hex](six_1.hex) and [six_2.hex](six_2.hex) contain the positive residues $X<M$ in hexadecimal. Each integer as stored has an entirely clean ternary expansion. The following checks are exact.

| $C$ | $s$ | Number of positions through the window end | Passing indices |
|---:|---:|---:|---|
| 1 | 32873 | 65851 | $0,1,2,3,4,5$ |
| 2 | 3647 | 7357 | $0,1,2,3,4,5$ |

For each of the other six indices both the second and third windows fail. The following are the first positions containing a 2 relative to the start of each window, in increasing order of $h=6,\ldots,11$.

| $C$ | Second window | Third window |
|---:|---|---|
| 1 | 29, 29, 29, 19, 19, 19 | 7, 10, 8, 3, 1, 2 |
| 2 | 31, 32, 31, 32, 33, 31 | 6, 0, 2, 0, 0, 5 |

Here the extra cleanliness condition across the gaps applies to the endpoint. The other five passing powers need only pass the three windows.

### Verification

From this directory run the following commands with standard Python 3 and assertions enabled.

~~~sh
python six.py 1
python six.py 2 --direct
~~~

The verifier [six.py](six.py) reads the integers, checks their digits, applies the displayed expansion and checks every window. It computes $U$ independently of the search from

$$
 U=\frac{2}{3}\operatorname{atanh}(3)
   =2\sum_{i\ge0}\frac{9^i}{2i+1},
$$

since $(1+3)/(1-3)=-2$. The first $s+k$ terms suffice modulo $3^{s+k}$, because $2i-v_3(2i+1)\ge i$ for $i\ge1$. The code sums exact fractions and cancels powers of 3 before modular inversion.

The optional flag `--direct` additionally raises $-2$ to the shift by modular powering. This check was run for $C=2$. For $C=1$ the verified result uses the exact series and truncated exponential above. Direct powering is much slower at that scale.

## Six powers clean through the entire window end

Now take **any** $s\ge116$. For each of the four signs and classes the following construction chooses a coefficient $C\equiv c\bmod 3^k$. In particular it satisfies the coefficient congruence in the window theorem.

Choose $x,v$ from the table. Both signs of $c$ use the same row.

| $\lvert c\rvert$ | $x$ | $v$ |
|---:|---|---|
| 1 | 14666308506570541853408125424927332859385991636918 | 4528015847392772998806794964967110619153574413783 |
| 2 | 184298169208774625829233217463 | 721469068335912434961635705230 |

Choose $\epsilon\in\{-1,1\}$ so that $\epsilon cU\equiv1\bmod3$. Put

$$
 B=\epsilon cUx\bmod q,\qquad E=c^2U^2x/2\bmod q.
$$

Here and below a residue used as a digit block is its least nonnegative representative. The finite facts needed about the table are as follows.

1. Both $x$ and $B$ are clean, and $x\equiv1\bmod3$.
2. The six differences $D_h=d_hv+d_h^2E\bmod q$ for $0\le h\le5$, written in balanced ternary through $k$ positions, never have both signs in one column. Make the corresponding digit of $z$ equal to 1 if a negative sign occurs, and 0 otherwise. Then $z+D_h\bmod q$ is clean for all six. This follows digit by digit since adding the chosen bit to each balanced digit leaves 0 or 1.
3. With the same $z$, each of $h=6,\ldots,11$ gives a 2 in $z+D_h\bmod q$. The first positions in increasing order of $h$ are $7,10,8,8,8,8$ for $|c|=1$ and $8,10,9,9,9,9$ for $|c|=2$.

These are fixed checks modulo $q$, independent of $s$. The script below reproduces them, also checking the resulting powers directly.

Set

$$
 t=\begin{cases}
 B,&\epsilon=1,\\
 (p-1)/2-B,&\epsilon=-1,
 \end{cases}
 \qquad X=x+pt+p^2z.
$$

The second choice of $t$ is the digitwise clean complement of $B$. Choose the coefficient by

$$
 C\equiv(\epsilon B+pv)(UX)^{-1}\pmod{pq}.
$$

Reduction modulo $q$ gives $C\equiv c$, since $X\equiv x\bmod q$. Substituting in the common expansion gives

$$
 2^{n_h}\equiv x+p(t+\epsilon d_h B)+p^2(z+D_h)\pmod M.
$$

The middle block $t+\epsilon d_hB$ is exactly $3^hB$ or its clean complement. Since $s\ge k+11$, it fits in the block for every $h\le11$, without a carry or borrow. Consequently all twelve powers are clean through position $2s-1$. The first six remain clean through $2s+k-1$. Each of the other six has its first 2 in the final window at the stated relative position.

### Verification on actual exponents

~~~sh
python six_full.py
~~~

At $s=116$, [six_full.py](six_full.py) prints $C,X$ and explicit endpoint exponents in both blocks with $J=2s+k+13$. It lifts $4^m=X$ one ternary digit at a time, sets $n\equiv2m$ modulo the exponent period, and evaluates all twelve powers directly modulo $M$. The four coefficient classes and two blocks give 96 checks. All passed.

## Reproducing the search

Verification does not require rerunning the search. To reproduce the small integer templates, run

~~~sh
python six_templates.py
~~~

The [template search](six_templates.py) appends one digit of $x$ and $v$ at each step, maintaining balanced carries for the five differences from the endpoint. It rejects any column with both signs. The construction with varying coefficient also requires the next digit of $B$ to be clean.

For the literal coefficients a second search fills the free clean digits of the low block so that the next block of $CUX$ takes a prescribed value. The [search code](six_search.py) splits the digit positions into groups and repeatedly matches pairs of lists of sums. It uses rounded numbers to find candidates, then checks the final modular condition exactly. With Python 3.12 the following commands recreate the hexadecimal files, replacing the corresponding file on success. The larger run uses over half a gigabyte of memory.

~~~sh
python six_search.py 2 8 14 12.6 13
python six_search.py 1 11 16 14.85 13
~~~

The sharpness conclusion concerns the prescribed finite windows. It remains open here whether five companions can also be made clean across every gap for either **literal** coefficient. None of the examples establishes an entirely clean large power.
