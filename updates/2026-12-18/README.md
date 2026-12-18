# Block collisions, carry rigidity and neighboring powers of two in base three

A collision is a pair of different positions with equal ternary blocks of the same length. Overlaps count. We study repetitions inside one power of two. The finiteness question and the stronger conjecture about exponents beyond 8 remain open. The experiments here leave the verification range unchanged.

## Read and reproduce

* Read [Paper 5 on aiXiv](https://aixiv.online/abs/2612.07003), the [PDF](paper/collisions.pdf) or the [LaTeX source](paper/collisions.tex). The paper identifies the commit containing the underlying checks.

* Start with the [overview](collisions/intro.md). Download [Erdos406-collisions.html](Erdos406-collisions.html) and open it locally for the interactive calculator and all twelve chapters. It works offline.
* Follow the [replay instructions](collisions/README.md) to check the logs, rerun the searches, and regenerate the HTML. The calculator accepts exponents from 2 through 100,000. The C++ replay also checks three larger examples.
* [Lean](collisions/formal/Collision.lean) covers the modular and counting lemmas. Its [17 axiom reports](collisions/formal/Collision.log) are separate from the main project's older audit. The remaining arguments are written proofs and external computations.

## Results and limitations

1. [Counting and digit frequencies](collisions/trial/energy.md). From the number of equal pairs alone one can bound the number of occurrences of each digit. The proposed bound of order $m^{4/3}$ at length $\lfloor\log_3 m\rfloor$ would force positive lower digit densities. It remains unproved.
2. [Constant runs](collisions/nyx/runs.md). With $N$ starts and $C$ collisions, a count $R$ of constant blocks in related repunit multiples satisfies $C\le R\le 5C+2N$ for every positive integer.
3. [Three carries](collisions/shift/shift.md). A repeated block in a clean integer multiplied by $2^s$ comes from at most three incoming carries once the length is sufficient. The [exact thresholds](collisions/shift/finite.md) for $3\le s\le16$ are sharp over clean integers. The quantitative proof uses a robust fraction greater than $1/16$, counts at least $(h+1)/32$ times, and removes six boundary times before charging individual twos.
4. [Neighboring powers](collisions/point/trade.md). A finite inequality controls the abundance of twos after multiplication. The [quarter-density and joint limit results](collisions/point/law.md) require a collision hypothesis on a sequence of central powers.
5. The supplement includes [conditioning on a suffix](collisions/average/average.md), [labels](collisions/amplify/labels.md), [switching](collisions/amplify/switch.md) and [trails](collisions/amplify/trails.md). These auxiliary results do not rule out isolated exceptions.

Per Ullberg directed the project with AI research assistance from Mika and Nyx. Independent review is welcome.
