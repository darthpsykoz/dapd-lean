# DAPD in Lean

A Lean 4 formalization of *Graph-based distributed Nash equilibrium seeking for potential games*
([doi:10.1016/j.nahs.2026.101750](https://doi.org/10.1016/j.nahs.2026.101750)), built on
[GameTheoryLib](https://github.com/hassanmunif/GameTheoryLib).

```sh
lake exe cache get      # Mathlib binaries
lake build              # rejects unfinished proofs (-EhasSorry)
lake env lean Check.lean  # axioms of the main results
```

`NOTES.md` maps the paper to the Lean names and lists the statements that needed a correction.
