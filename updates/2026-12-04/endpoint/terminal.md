# Exactly six can survive at the required terminal centers

This note uses the [three-window theorem and the counting lemma in its proof](../windows/proof.md). Positions start at zero. All comparisons of words allow leading zeros unless referring to the leading word of the entire power.

## Sharpness with the actual leading exponent trit fixed

For either $c=1,2$ and every sufficiently large $J$, there are exponentially many even
$$
 n=c3^J+a,\qquad 0\le a<3^J,
$$
such that **exactly the first six** powers $2^{a+c3^{J+h}}$, $0\le h\le11$, pass all three windows at the scale $J$. Moreover the original power $2^n$ can be clean from its units digit through position $J+4\lfloor J/2000\rfloor$, with any fixed clean leading word beginning in 1. Its whole sampled quadratic window is clean too. This assertion makes no cleanliness claim for its entire remaining expansion. The separate note [sharp-examples.md](sharp-examples.md) gives explicit examples with every intervening digit of the original also clean up to the end of the last window, at internal scales.

### Construction

Set $s=J+1,\ p=3^s,\ k=105$ for center 1 or $63$ for center 2, $q=3^k$. Let $U=\log(-2)/3$ in the 3-adic integers, and let $X=2^n$. The exact finite templates $(x,V,t,z)$ are in [terminal.py](terminal.py). They meet the following tests, independently checked with the logarithm series and with modular powering.

* $x,t,z$ are clean $k$-trit words, with $x\equiv1\bmod3$.
* For $P_h=3^h-1$ and $E=c^2U^2x/2$, the words
$$
 t+P_hcUx\bmod 3^{w},\qquad
 z+P_hV+P_h^2 E\bmod q
$$
are both clean for $0\le h\le5$ and both dirty for $6\le h\le11$. Here $w=104$ or 61 respectively.

Require the three words of $X$ starting at $0,s,2s$, each read to width $k$, to be $x,t,z$. Require cleanliness through $J+4\lfloor J/2000\rfloor$. Impose one further condition, reading $cUX$ by its least residue,
$$
 \frac{cUX\bmod pq}{pq}\in
 \left(\frac Vq,\frac{V+3^{-12}}q\right).
$$
Writing $cUX=B+pV\bmod pq$, this gives $0<B<p3^{-12}$. The partner power is congruent to
$$
 X+pP_hcUX+p^2P_h^2 E\bmod p^2q
$$
by the same exponential expansion as in the window proof. The entire $s$-digit block of $X$ at $s$ is at most $(p-1)/2$ **if that entire block is clean**. Our terminal count guarantees cleanliness only in its lower part. We therefore additionally prescribe the trit at $2s-1$ to be zero, guaranteeing the needed bound even with arbitrary intervening digits. Now $P_hB<p/3$, so no carry enters the quadratic window. The two displayed finite tests are precisely the partner's linear and quadratic tests. All partners share the low test.

### Why real exponents realize these conditions

Here are the details of the extension to the earlier counting proof. Put $\ell=\lfloor J/2000\rfloor,\ P=J+4\ell,\ n=2m$. Among the low requirements of that proof prescribe $x$, require every remaining position through $J$ clean and prescribe a single clean word on $J+1,\ldots,P$ extending $t$, for example using zeros above $t$. This family has exponentially many elements by the mass estimate there. Consider its empirical distribution on the three circles
$$
 \left(m\log_3 4,\quad 4^m/3^{2s+k},\quad
 (cU\bmod pq)\,4^m/(pq)\right)\pmod1.
$$
It tends to uniform measure jointly. This suffices since the leading word, the $k$ trits of $z$ together with the zero immediately below them, and the extra arc above all have fixed positive lengths. For clarity, the second arc is $[3z/3^{k+1},(3z+1)/3^{k+1})$.

To prove equidistribution use the Fourier criterion with any **fixed** nonzero integer frequency triple $(f,h,l)$. The extra third-coordinate factor has phase linear in the output word. The following checks explain why the earlier proof applies.

1. If $h\ne0$, in the quadratic calculation there take the middle denominator $3^{2s+L}$ with $L=k$ instead of $2\ell$. All the required inequalities still hold eventually, including $2t_0+k\le b+1$ and $3(b+1)\ge2s+k$ where $t_0=\lfloor0.32J\rfloor,\ b=J-t_0$. The extra phase is at most linear in the inner variable because $2(b+1)\ge s+k$. The proof already takes a supremum over arbitrary linear phases. Its exponential saving survives.
2. For $h=0$ the extra factor is periodic in $m$ modulo $3^P$ for large $J$. Apply Fourier completion exactly as for zero middle frequency. At a nontrivial conductor $3^i$, digits above $i$ can first be averaged with their extra phases, giving a scalar of magnitude at most one after normalization. In the split into low and high digits at that conductor, the phase on the low half has magnitude one. For each free high bit the new phase merely adds a constant angle to its absolute cosine. This shift is independent of the low word. Each two-child average is still at most $\sqrt3/2$, since the bound holds for any common angle. Thus all nontrivial conductor estimates persist. For $f\ne0$ the zero conductor too is negligible by irrational rotation, exactly as before.
3. It remains to evaluate the zero conductor if $f=h=0,\ l\ne0$. After dividing by the low density its magnitude is bounded by the product of
$$
 \left|\cos\!\left(\pi\,\frac{lcU\bmod3^v}{3^v}\right)\right|
$$
over the levels $v=s+k-i$ corresponding to free digits $k\le i\le J$. These levels fill $[k+1,J+1]$. Infinitely many of the centered fractions have magnitude at least $1/6$. Otherwise successive centered numerators would eventually be identical, since adding a nonzero multiple of $3^v$ at the next level would leave the allowed range. This would make $lcU$ an ordinary integer. But $U$ is irrational by [Mahler's p-adic Lindemann theorem](https://ems.press/content/book-chapter-files/27396?nt=1#page=8). The nonzero logarithm $3U$ lies inside the convergence disc and exponentiates to the algebraic number $-2$. Therefore the product tends to zero.

This proves sharpness at the terminal scale. The appeal to the earlier counting argument is essential. Lifting a single fixed residue by periodicity alone places examples in much larger exponent blocks.

## Moving the window beyond the end cannot force seven

There is a complementary obstruction at the other extreme. Let $X=2^n$ be wholly clean, $m$ its ternary length and $s=j+1\ge\max(m,104)$. Suppose $n=a+c3^{j+u}$ for some $0\le u\le11$ and literal $c=\pm1,\pm2$. Every other nonnegative exponent in this family is larger, since the smallest nonzero step exceeds $n$. Write its distance as $|c|3^{r-1}(3^d-1)$ where $r=s+\min(h,u)$ and $d=|h-u|$. Each eligible distance uses a distinct $d$, since only one side of $u$ is possible.

The $73$-digit word starting at $r$ in the partner equals
$$
 |c|(3^d-1)UX\bmod3^{73}
$$
because the original word has ended and $r\ge73$. For $|c|=2$ the first digit alone is 2. For $|c|=1$, at most **two** gaps can give a clean 73-digit word. Indeed for each of the 165 triples of gaps the verifier starts the low word at 1, appends each clean bit and rejects it whenever any of the three products has a 2 at that position. All triples die by width 73. The worst is $3,6,9$. These checks fit inside the linear window for the respective centers, including when $r>s$.

Thus even a fully clean power at such a scale can have at most two passing partners for center 1 and none for center 2. This eliminates the idea of using the infinite string of zeros beyond the leading trit to produce the six required companions. It leaves the internal scales open.
