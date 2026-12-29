import DAPD.Algorithm
import DAPD.Basic
import DAPD.Counterexamples
import DAPD.Descent
import DAPD.Formation
import DAPD.Gradient
import DAPD.Interval
import DAPD.SOO

/-!
# Graph-based distributed Nash equilibrium seeking for potential games

A formalization, on top of GameTheoryLib, of T. Sântejudean, V. S. Varma, I.-C. Morărescu and
L. Buşoniu, Nonlinear Analysis: Hybrid Systems 62 (2026) 101750,
<https://doi.org/10.1016/j.nahs.2026.101750>. See `NOTES.md` for the correspondence with the
paper and for the points where a statement needed a correction.
-/
