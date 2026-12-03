# Reproducing the estimates

The companion repository includes the full proof text, executable numerical checks and two Lean files. Run the commands in this section from the counting directory. Use a 64-bit Python 3 installation with NumPy and assertions enabled.

## Principal numerical checks

Run `python3 -B checks/shared_check.py`. The ten programs check finite inequalities used by the analytic proof. They should all exit successfully. For a single comparison, run the corresponding file in the checks directory. Reference outputs are in its expected subdirectory. Last digits of displayed floating approximations can depend on the platform. The inequalities themselves use integer comparisons and outward bounds.

| Program | Purpose |
|---|---|
| transfer.py | Binary tree and trigonometric bounds |
| higher_cert.py | Telescoping Fourier majorant |
| shared_small.py | Conditional moment and deterministic prefix |
| leadnew.py | Small-grid spacing |
| extra_plain.py | Ordinary clean bounds and most Fourier slopes |
| extra_lifts.py | Extra Fourier lifts above 1 up to sign |
| shared_next.py | Exact carry records for exceptional slopes |
| shared_anchor.py | State-dependent probabilities and remaining clean lifts |
| primitive_extra.py | Individual primitive coefficients |
| shared_balance.py | Final exponent, spacing and window comparisons |

Two imported modules provide exact cube summation and interpolation routines. They are shared_ordinary.py and lead_triangle.py. The extra programs balance.py, shared_tight.py lead_lifts.py and lead_balance.py, and the direct run of lead_triangle.py, document intermediate bounds. The main runner skips their standalone tests.

## Mathematical checks still needed

The most useful independent checks are the passage from a discrete mesh to every real state, the multiplicity of exact difference records conditional on an anchor, coverage of slope classes, and the use of the leading-digit spacing estimate at the final depth. The last program rechecks the spacing inequalities at the actual new depth, beyond the standalone comparison at 0.0254. The numerical tests alone cannot establish these reductions.

In the formal directory, LeadingGrid.lean proves spacing and packing lemmas under stated hypotheses. WindowProduct.lean proves the truncated product identity. The accompanying text files record axiom reports. Neither file formalizes the proposed theorem. The README gives the Mathlib revision and commands.
