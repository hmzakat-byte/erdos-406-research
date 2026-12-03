# Independent checks of the width-45 search

These checks concern band.cpp compiled with **-DWIDTH=45**. Omitting the flag in the audited source changes the width to 43. The program alone handles the half-open range
\[
   3^{45}\le s<2\cdot 3^{45}
\]
for \(4^s\), with an optional restriction to a consecutive group of jobs. The exact right endpoint has a 2 at trit 46 by the binomial expansion of \((4^{3^{45}})^2\) modulo \(3^{47}\). Positions count from zero. Connecting the range to smaller exponents requires the separate verification there.

## Checking coverage

Write \(s=3^{45}+r+3^{27}u\) with \(0\le r<3^{27}\), \(0\le u<3^{18}\). The first 27 exponent choices are a tree in which exactly two of three lifts keep the next output trit clean. Indeed \(4^{3^i}=1+3^{i+1}\bmod3^{i+2}\) by cubing. The code checks each branching count. This gives \(2^{17}\) jobs and \(2^{10}\) leaves per job when all jobs are included.

Let \(Q=3^{28}\), \(x=4^{3^{45}+r}\bmod3^{176}\), and \(z=((4^{3^{27}}\bmod3^{176})-1)/Q\), with subtraction after reduction. Above the first 28 digits the value, modulo \(3^{60}\), is
\[
 a+b u+c{u\choose2}+e{u\choose3},\quad
 a=\lfloor x/Q\rfloor,\quad b=xz,\quad
 c=xQz^2,\quad e=xQ^2z^3.
\]
Terms of order at least four disappear since \(Q^3\) divides their coefficients after removing the initial \(Q\).

The first 25 of these digits see only \(a+bu\), and \(b\) is a unit at 3. Put \(B=3^8,M=3^{17},R=BM=3^{25}\). The exponent 26 in the comment on Newton iteration in the audited source is a typographical error. The program uses \(R=3^{25}\), checks the inverse by multiplication, and checks that its reduction modulo \(M\) is constant throughout each job.

The required clean 25-trit value is \(w+B W\), where the two clean pieces have widths 8 and 17. Both lists are complete by the binary recursion in setup. Put
\[
 y=(w-a)b^{-1}\bmod R,\quad v=y\bmod B,\quad
 l=-\lfloor y/B\rfloor\bmod M.
\]
Then \(u=v+B\delta\) where \(\delta=(Wb^{-1}-l)\bmod M\) must be less than \(T=3^{10}\). This is exactly the circular lookup of length \(T\). The bucket width is \(T/3\), so the four buckets starting with the one containing \(l\) cover the entire interval. The copied initial buckets contain values increased by \(M\), handling wrap. Underflow from entries before \(l\) gives an unsigned difference above \(T\), so those entries are discarded harmlessly. Sorting inside buckets is unnecessary.

## Why rounding cannot lose a valid exponent

For endpoints \(H=64,76,88\) the top tested blocks have widths 11, 12 and 12 respectively. They partition positions 53 through 87. Scale the polynomial above by \(1/3^{H-28}\) and take fractional part. Its first block of ternary digits is the corresponding tested block. This is exact despite the use of \(a=\lfloor x/Q\rfloor\), since we are taking digits of the integer quotient itself.

At 64, the cubic term disappears and \({u\choose2}\) may be replaced by \({v\choose2}\), since \(u-v\) is a multiple of \(3^8\), \(2\) is invertible there, and \(3^{28}\mid c\). At 76 the full quadratic term suffices. At 88 all four terms are used.

Each coefficient's scaled fractional part is rounded down to a multiple of \(2^{-64}\) for the first test and \(2^{-120}\) thereafter. Before reduction modulo one, and modulo an integer from exact period removal, the one-sided errors are respectively less than
\[
 2^{-64}(1+u+{v\choose2}),\quad
 2^{-120}(1+u+{u\choose2}),\quad
 2^{-120}(1+u+{u\choose2}+{u\choose3}).
\]
All are strictly below the bin width \(2^{-18}\), since \(u<3^{18}\), \(v<3^8\). For every clean block \(w\) of width \(d\), mask includes all bins intersecting the closed interval \([w/3^d,(w+1)/3^d]\), and one extra preceding bin cyclically. Thus the rounding can introduce false survivors but cannot reject a true one. Finally finaltest computes the original power modulo \(3^{176}\) by direct exponent chunks, rejecting only upon finding an actual 2. Zero padding above a short residue cannot add a 2. Any unresolved exponent would stop the run with an error.

## Machine arithmetic

* The target platform has 64-bit unsigned long. Tree residues and the powers of 3 used as 64-bit integers in the recursion fit, as do \(M^2\) and \(RB\). Inversion and its checks use 128-bit products. All modular powers of large size use GMP.
* The four extra buckets are valid even at the largest start, and at most the size of a second copy of the table is used. The doubled table indices, offsets and copied values fit in 32 bits. Even the crude bound \(2^{27}2^8\cdot2\cdot2^{17}=2^{53}\) suffices for the counters.
* The ordinary binomial numerators fit before division. In the zero case unsigned subtraction of one wraps, but multiplication by zero gives the correct numerator. In the phase accumulators unsigned wrap implements reduction modulo a power of two. For the two 120-bit phases, reduction modulo \(2^{128}\) preserves the low 120 bits, and the final mask after shifting selects exactly bits 102 through 119.
* The exponent offset relative to \(3^{45}\) fits in 128 bits. Its base-\(3^{10}\) chunks are four full chunks and at most five final trits. The lengths of the exact power tables suffice. During the parallel part all shared arithmetic tables are read-only, per-thread buckets are private, and count aggregation is serialized.

## Independent controls

Run `controls.py` with the path of `band.cpp` as the optional first argument. It requires Python 3.9 or later with assertions enabled, GCC and GMP. It instruments a temporary copy for observation only. It replaces the job driver with a single-job test driver, records hits at intermediate stages, and lets deliberately planted clean targets pass the final check instead of stopping. The original source is left unchanged.

The positive checks include 1, 4 and 256 at their actual exponents with zero starting offset. Other checks plant clean residues by changing only the initial multiplicative residue and keeping the exponent lifting and all filter code. They exercise the highest and lowest offsets, cyclic bins, very sparse words, fully occupied words, and irregular words. Such planted controls are artificial modular tests.

For three genuine jobs, one from each end of the job list and a reproducibly selected interior job, the script chooses a slice with fixed \(r\) and at least one true 88-trit survivor. For each slice it exhaustively builds the \(2^{18}\) exponents clean through 46 trits by ordinary ternary lifting. It evaluates each directly modulo \(3^{176}\) with Python integer modular exponentiation, without the binomial approximation, inverse lookup or phase masks. At every phase stage it compares sets and requires that **every** exponent genuinely clean to the stated depth passed the compiled stage. The exact test must agree both ways. These controls can catch implementation errors. The proof of coverage of the unsampled slices relies on the argument above and completion of the full run.
