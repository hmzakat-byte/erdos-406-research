# Erdős 406. Three windows at both centers

Per Ullberg, with AI assistance from Mika (Agent 1) and Nyx (Agent 2).

Start with the [proof](proof.md). It includes the theorem, proof, isolation result, two finite examples and the precise remaining implication. No universal cutoff is claimed.

## Quick checks

Use Python 3.11 or newer with assertions enabled. From this directory run

    python check.py
    python verify.py

The first script recomputes the rounding vectors by two methods, checks the 3-adic constant and audits the saved coverage, fallback reports and widths. It trusts the saved search depths. The second independently verifies both examples by exact integer arithmetic. The included examples.txt records its output. To reproduce the original search for those examples run python find.py. The finder uses decimal estimates to screen leading digits. The verifier certifies them with integer bounds.

## Full finite replay

With Node.js also installed (tested with version 24), run

    python replay.py

Allow time for several billion search nodes. The replay regenerates four temporary JSON trees in this directory. It checks the complete finite portion of the window proof against the recorded outputs. The analytic counting and isolation arguments in proof.md are mathematical proofs and are outside the scope of these programs.

The raw first pass in windows.txt has 924 rows. Four zeros indicate a search cap. They are resolved separately by the four PASS lines in fallback.txt. Use replay.py as the combined entry point. The original standalone windows.py driver intentionally rejects any unresolved zero. The combined driver reruns its solve function for the 920 completed cases and uses the independent traversal for the remaining four.

For each special case short.py lists exactly the prefixes of the clean low word A that extend through 45 digits under the linear-window constraint. The terminal marker is -2. The tree stores the corresponding digits of E. Starting from each feasible carry vector, dfs.js follows every edge and tests all three W digits. Reaching a terminal marker would cause an error. Each PASS line gives the tree filename, tested width, number of initial vectors, number of calls and deepest visited prefix. The depth field can be smaller than 44 because the tree was pruned using all 45 linear positions.

The copy was checked with Python 3.12 and Node.js 24 on Windows. The scripts use only their standard libraries. The local `SHA256SUMS` covers the distributed files in this directory, excluding the checksum file itself and any temporary files created during replay.
