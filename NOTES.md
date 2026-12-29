# Notes on the formalization

Paper: T. Sântejudean, V. S. Varma, I.-C. Morărescu, L. Buşoniu, *Graph-based distributed Nash
equilibrium seeking for potential games*, Nonlinear Analysis: Hybrid Systems 62 (2026) 101750,
[doi:10.1016/j.nahs.2026.101750](https://doi.org/10.1016/j.nahs.2026.101750).
Source used: the HAL version hal-05636982v1. That PDF ends at equation (17), so the rest of
Section 5.3 and the reference list were not available.

## Where each result is

| Paper | Lean | Status |
|---|---|---|
| Game, neighbourhoods, Assumption 1, Definitions 1 to 3 | `GraphGame`, `Assumption1`, `IsEpsNash`, `IsBest`, `IsBetterResponse` | on top of GameTheoryLib's `StrategicGame` |
| Lemma 1 | `GraphGame.lemma1` | proved |
| Assumption 2, equation (7) | `Assumption2`, `pgStep` | |
| Lemma 2 | `GraphGame.lemma2`, `pgStep_decrease` | proved; one clause is false, see point 3 |
| Algorithm 1, Corollary 1 | `gd`, `IsGDOutput`, `corollary1`, `corollary1_parallel` | proved |
| Algorithm 2 (SOO) | `SOO.visit`, `SOO.sweep`, `SOO.tree`, `SOO.IsOutput` | defined, accuracy proved |
| LCD and RR schedulers, Algorithm 3 | `lcd`, `scheduled`, `IsRun` | defined, runs exist (`exists_isRun`) |
| Theorem 1 | `GraphGame.theorem1` | proved for tolerance 0 |
| Theorem 2 | `GraphGame.theorem2` | proved with an extra hypothesis, see point 1 |
| Theorem 3 | `GraphGame.theorem3`, `theorem3_of_accuracy` | proved with a tie rule, see point 2 |
| Section 5.2, equations (14) to (16) | `Formation.exact_potential`, `Formation.converges`, `Formation.stable` | proved |

Not formalized: the convergence rates of SOO (Corollary 4.3 of reference [12]), the numerical
experiments, and Section 5.3.

## Points to correct in the paper

**1. Theorem 2 needs a differentiable potential.** Convexity of `φ` alone is not enough.
Counterexample (`Counterexamples.theorem2_fails`): two players, `X₁ = X₂ = [0, 1]`,

    J₁ = (1 - x₂) x₁,   J₂ = (1 - x₁) x₂,   φ = 1 - uv/(u + v)  with u = 1 - x₁, v = 1 - x₂.

`φ` is a continuous convex ordinal potential, and the costs are smooth and convex in the own
action, with Lipschitz constant 1. The pure equilibria are (0, 0) and (1, 1). DAPD started at
(1 - η, 1 - η) goes to (0, 0) for every η > 0, so the equilibrium set is not stable. The cause is
that `φ` has a kink at (1, 1), where an equilibrium does not minimize `φ`.
*Fix:* assume that `φ` is convex and differentiable on `X`, or directly that every pure
equilibrium minimizes `φ`. The potential (15) of the experiments is convex and differentiable.

**2. Theorem 3 needs a rule for ties.** Line 16 of Algorithm 2 returns any sample of lowest cost.
If a player may move to a sample with the *same* cost, DAPD can cycle forever
(`Counterexamples.theorem3_fails_with_ties`): three players with a common continuous cost, RR,
any budget. The run visits six profiles, and at each of them some player can gain 1.
*Fix:* keep the current action unless a sample is strictly better. Then the result is stronger
than printed: DAPD stops after finitely many iterations at an ε-equilibrium, and the second case of
the proof (asymptotic convergence) cannot occur.

**3. Lemma 2, "or `x_i` is at the boundary of `X_i`".** A boundary point need not be a fixed point
of the projected gradient, because the negative gradient can point into the set
(`Counterexamples.lemma2_boundary`). The correct condition is that no feasible direction is a
descent direction: `⟨∇ᵢJᵢ(x), y - xᵢ⟩ ≥ 0` for all `y ∈ Xᵢ`. The text after Algorithm 1 repeats the
same clause. The proofs of the theorems are not affected.

**4. Theorem 1 needs tolerance τ = 0.** With `τ > 0` all flags can drop before an equilibrium is
reached, and Algorithm 3 then stops (`Counterexamples.theorem1_fails_with_tolerance`). With
`τ = 0` Algorithm 3 is the system (13), and this is the version proved here.

**5. The LaSalle step.** Strict decrease of `φ` over each period and continuity of `φ` do not by
themselves give convergence to an equilibrium: one also needs the updates to behave well in the
limit, and the line search is not continuous in `x`. `uniform_decrease` closes this gap with a compactness
argument over whole update periods. The conclusion of Theorem 1 is unchanged.

**6. Smaller points.**
- Line 3 of Algorithm 1 has `x_i` where the text means `x_i⁺`. The results here hold for both.
- The graph has an edge only if `i ∈ N_j` *and* `j ∈ N_i`. Lemma 1 therefore uses that the
  neighbourhoods are symmetric, which should be stated.
- Assumption 3 as printed only asks for some semi-metric, so it holds for every cost that has a
  minimizer. What is used is that the cost varies little on deep cells. Here this follows from
  continuity of the costs. `SOO.IsOutput.le_add` is the version with a bound on the cells.
- With branching factor `R = 2` and `d_max(k) = √k`, Algorithm 2 never ends for budgets `M ≥ 8`:
  after 7 expansions all nodes up to depth 2 are expanded, and `√8 < 3` forbids depth 3. For
  `R ≥ 3` it ends (`SOO.card_tree`). The case `R = 2` was checked by hand and by simulation, not in
  Lean.
- Section 5.2 uses `L_i = 10²`. On all of `X = [-1, 1]²` this is not an upper bound for (8). For
  `n = 4` a neighbour term alone can have second derivative about `2·10⁷`. In addition,
  `1/L_i = 10⁻²` does not match the interval `(0, 10⁻³]`. These come from a numerical estimate.
- The values `d₁₂ = [1; 0]` and `d₂₃ = [-1; -1]` have the opposite sign to `x_i - x_j = d_ij` for the
  positions in Fig. 1.

## Modelling choices

- GameTheoryLib maximizes payoffs, so the payoff is `-J_i` and the library's potential is `-φ`.
- "Converges to a pure NE" is stated as: the distance to the set of pure equilibria tends to zero
  and every cluster point is an equilibrium. If the equilibrium is unique, the profiles converge
  to it (`theorem1_unique`).
- "Twice differentiable" is replaced by what is used: `J_i` and `∇ᵢJᵢ` are continuous on `X`,
  `J_i` is differentiable and convex in `x_i`, and `∇ᵢJᵢ` is Lipschitz in `x_i`.
- `p = 0` is round robin. For `p ≥ 1`, `p` iterations of LCD alternate with one round robin sweep.
- UGAS is uniform in the run and in the initial time. It is global because `X` is compact.
- The action spaces can be compact convex subsets of any real inner product space.
