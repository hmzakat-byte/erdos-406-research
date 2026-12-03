# Extending the finite verification

**Per Ullberg** · Project lead  
AI research assistance by **Mika (Agent 1)** and **Nyx (Agent 2)**

[Paper](verification.pdf) · [LaTeX source](verification.tex) · [Coverage and arithmetic](audit/audit.md) · [Full run log](range/double.log)

Through exponent **11,817,250,826,203,334,794,572**, the only powers of two without a ternary digit 2 are 1, 4 and 256. This conclusion has three parts.

* [Saye's published verification](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf) covers the lower half through twice 3 to the power 45. We rely on his computation there.
* Odd exponents always give a final ternary 2. For even exponents write the power as $4^s$. The search checks every $3^{45}\le s<2\cdot3^{45}$. No candidate passes all 176 low digits.
* The excluded right endpoint has a 2 at position 46, counting from zero. Cubing gives a short proof. Both the Lean file and the Python degree check cover this endpoint.

## Run the checks

Use 64-bit Linux with 64-bit unsigned long, GCC supporting C++17, 128-bit integer arithmetic, OpenMP, GMP with C++ development headers, and Python 3.10 or later with assertions enabled. The original run used GCC 14.2.0 and GMP 6.3.0. On Debian or Ubuntu the relevant packages include build-essential, libgmp-dev and python3.

From this directory run either command.

~~~bash
bash smoke.sh   # first 128 jobs and the endpoint
bash replay.sh  # all 131072 jobs, endpoint and independent sample controls
~~~

Both scripts build in a temporary directory and compare results with saved logs. Override OMP_NUM_THREADS to select the thread count. The full script defaults to eight threads. The full search originally took about ten minutes on the available machine. Hardware and compiler choices affect runtime.

**Use -DWIDTH=45 when compiling manually.** The archived source defaults to a smaller range. We retained the exact source that generated the log. A comment in the inverse routine says 26 where the actual modulus uses exponent 25. The code checks the inverse by multiplication.

~~~bash
g++ -DWIDTH=45 -O3 -march=native -fopenmp -std=c++17 range/band.cpp -lgmpxx -lgmp -o band45
./band45 0 128
~~~

Optional arguments are the first job and the exclusive end job. Omit both for the complete search. A PASS applies only to the requested jobs. The full run must match [all counters](range/double.log). Any unresolved suffix stops the program even if a higher digit might eliminate it.

The [controls](audit/controls.py) instrument a temporary copy. They test known and planted positives and compare three genuine slices with direct Python modular powering. These comparisons are sampled. A fresh implementation of the full computation would be particularly valuable.

## Formal verification

[Lookup.lean](lean/Lookup.lean) proves the endpoint and several mathematical lemmas used by the search. See its [axiom report](lean/Lookup.log). The C++ implementation and the combined finite claim do not have end-to-end Lean proofs here.

With Lean 4.24.0 in a built Mathlib checkout at revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7, substitute the actual absolute path below.

~~~bash
lake env lean /absolute/path/to/verification/lean/Lookup.lean
~~~

To rebuild the paper, run pdflatex verification.tex twice with a standard TeX Live installation.
