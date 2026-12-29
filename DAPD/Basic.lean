import Mathlib
import GameTheoryLib.NormalForm.ConstrainedPiLp
import GameTheoryLib.NormalForm.Potential.Approximate
import GameTheoryLib.MathlibExtras.MetricProjection
import GameTheoryLib.MathlibExtras.FirstOrder

/-!
# Graph-based potential games

Section 2 of T. Sântejudean, V. S. Varma, I.-C. Morărescu and L. Buşoniu, *Graph-based
distributed Nash equilibrium seeking for potential games*, Nonlinear Analysis: Hybrid
Systems 62 (2026) 101750, up to Lemma 1.

The paper minimizes costs, while GameTheoryLib maximizes payoffs. The payoff here is minus
the cost, and minus the potential of the paper is the ordinal potential of the library.
Nash equilibria, `ε`-Nash equilibria, best responses and ordinal potentials are the
definitions of GameTheoryLib.
-/

open GameTheoryLib Filter Topology Function

namespace DAPD

/-- The game `G` of Section 2: a cost graph, action sets, costs and a candidate potential.
Costs and potential live on the ambient space, so that they can be differentiated. -/
structure GraphGame (N : Type*) (E : N → Type*) where
  /-- The undirected cost graph `𝒥`. The neighbours of `i` are the set `N_i`. -/
  graph : SimpleGraph N
  /-- The action set `X_i`. -/
  actions : ∀ i, Set (E i)
  /-- The cost `J_i(x)`, written `cost x i`. -/
  cost : (∀ i, E i) → N → ℝ
  /-- The potential function `φ`. -/
  potential : (∀ i, E i) → ℝ

namespace GraphGame

variable {N : Type*} {E : N → Type*} (G : GraphGame N E)

/-- The closed neighbourhood `N̄_i`. -/
def closedNbhd (i : N) : Set N := {j | j = i ∨ G.graph.Adj i j}

/-- The game in GameTheoryLib, with payoff `-J_i`. -/
def toGame : StrategicGame N ℝ :=
  ConstrainedGame.toStrategicGame { actions := G.actions, payoff := fun x i => -G.cost x i }

/-- The set `X` of feasible action profiles. -/
abbrev Profile := ∀ i, G.actions i

/-- The underlying point of the ambient space. -/
abbrev val (x : G.Profile) : ∀ i, E i := fun i => x i

/-- The cost `J_i` on feasible profiles. -/
def J (i : N) (x : G.Profile) : ℝ := G.cost (G.val x) i

/-- The potential `φ` on feasible profiles. -/
def φ (x : G.Profile) : ℝ := G.potential (G.val x)

variable [DecidableEq N]

/-- The set `X*` of pure Nash equilibria (Definition 1 with `ε = 0`). -/
def nashSet : Set G.Profile := {x | G.toGame.IsNashEquilibrium x}

/-- Definition 1: a pure `ε`-Nash equilibrium. -/
def IsEpsNash (ε : ℝ) (x : G.Profile) : Prop := G.toGame.IsApproxNashEquilibrium ε x

/-- Definition 2: `a` is a best response `a ∈ f_i(x_{-i})`. -/
def IsBest (i : N) (x : G.Profile) (a : G.actions i) : Prop := G.toGame.IsBestResponse x i a

/-- Definition 3 for a single update: `a` does not increase the cost of player `i`, and
leaves it unchanged exactly when `x_i` was already a best response. -/
def IsBetterResponse (i : N) (x : G.Profile) (a : G.actions i) : Prop :=
  G.J i (update x i a) ≤ G.J i x ∧ (G.J i (update x i a) = G.J i x ↔ G.IsBest i x (x i))

/-- Assumption 1, with the standing assumptions of Section 2. The bounds `J_i ≥ 0` and
`φ ≥ 0` of the paper are not needed. -/
structure Assumption1 [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] :
    Prop where
  nonempty : ∀ i, (G.actions i).Nonempty
  isCompact : ∀ i, IsCompact (G.actions i)
  convex : ∀ i, Convex ℝ (G.actions i)
  /-- `J_i` only depends on the actions in the closed neighbourhood of `i`. -/
  local_cost : ∀ i (x y : G.Profile), (∀ j ∈ G.closedNbhd i, x j = y j) → G.J i x = G.J i y
  /-- `φ` is an ordinal potential, equation (1). -/
  ordinal : G.toGame.IsOrdinalPotential fun x : G.Profile => -G.φ x
  continuous_potential : Continuous G.φ

variable {G}

theorem val_update (x : G.Profile) (i : N) (a : G.actions i) :
    G.val (update x i a) = update (G.val x) i (a : E i) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [val]
  · simp [val, h]

theorem J_update (x : G.Profile) (i : N) (a : G.actions i) :
    G.J i (update x i a) = G.cost (update (G.val x) i (a : E i)) i := by
  rw [J, val_update]

theorem mem_nashSet {x : G.Profile} :
    x ∈ G.nashSet ↔ ∀ i (a : G.actions i), G.J i x ≤ G.J i (update x i a) :=
  forall₂_congr fun _ _ => neg_le_neg_iff

theorem isEpsNash_iff {ε : ℝ} {x : G.Profile} :
    G.IsEpsNash ε x ↔ ∀ i (a : G.actions i), G.J i x ≤ G.J i (update x i a) + ε := by
  refine forall₂_congr fun i a => ?_
  change -G.J i (update x i a) ≤ -G.J i x + ε ↔ _
  constructor <;> intro h <;> linarith

theorem isBest_iff {i : N} {x : G.Profile} {a : G.actions i} :
    G.IsBest i x a ↔ ∀ b, G.J i (update x i a) ≤ G.J i (update x i b) :=
  forall_congr' fun _ => neg_le_neg_iff

theorem isBest_self_iff {i : N} {x : G.Profile} :
    G.IsBest i x (x i) ↔ ∀ b, G.J i x ≤ G.J i (update x i b) := by
  rw [isBest_iff, update_eq_self]

theorem mem_nashSet_iff_isBest {x : G.Profile} : x ∈ G.nashSet ↔ ∀ i, G.IsBest i x (x i) := by
  simp only [mem_nashSet, isBest_self_iff]

/-- The profile obtained when all players in `S` move from `x` to `y`. -/
theorem piecewise_step {x y : G.Profile} {S : Finset N} (h : ∀ i ∉ S, y i = x i) :
    S.piecewise y x = y := by
  funext i
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, h i hi]

section Lemma1

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Equation (1) in the form of the paper. -/
theorem Assumption1.lt_iff (h : G.Assumption1) (x : G.Profile) (i : N) (a : G.actions i) :
    G.J i (update x i a) < G.J i x ↔ G.φ (update x i a) < G.φ x := by
  have := h.ordinal x i a
  change -G.J i x < -G.J i (update x i a) ↔ -G.φ x < -G.φ (update x i a) at this
  simpa only [neg_lt_neg_iff] using this

theorem Assumption1.gt_iff (h : G.Assumption1) (x : G.Profile) (i : N) (a : G.actions i) :
    G.J i x < G.J i (update x i a) ↔ G.φ x < G.φ (update x i a) := by
  have := h.lt_iff (update x i a) i (x i)
  simpa only [update_idem, update_eq_self] using this

theorem Assumption1.eq_iff (h : G.Assumption1) (x : G.Profile) (i : N) (a : G.actions i) :
    G.J i (update x i a) = G.J i x ↔ G.φ (update x i a) = G.φ x := by
  have h₁ := h.lt_iff x i a
  have h₂ := h.gt_iff x i a
  constructor <;> intro e
  · exact le_antisymm (not_lt.mp fun h' => (h₂.mpr h').ne' e) (not_lt.mp fun h' => (h₁.mpr h').ne e)
  · exact le_antisymm (not_lt.mp fun h' => (h₂.mp h').ne' e) (not_lt.mp fun h' => (h₁.mp h').ne e)

/-- **Lemma 1**, for arbitrary moves `x → y` of a set `S` of players without edges between
them. If no mover increases its own cost, the potential does not increase, and it stays the
same exactly when every mover keeps its cost. -/
theorem Assumption1.potential_step (h : G.Assumption1) {x y : G.Profile} {S : Finset N}
    (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ G.graph.Adj i j) (hoff : ∀ i ∉ S, y i = x i)
    (hle : ∀ i ∈ S, G.J i (update x i (y i)) ≤ G.J i x) :
    G.φ y ≤ G.φ x ∧ (G.φ y = G.φ x ↔ ∀ i ∈ S, G.J i (update x i (y i)) = G.J i x) := by
  suffices H : ∀ T ⊆ S, G.φ (T.piecewise y x) ≤ G.φ x ∧
      (G.φ (T.piecewise y x) = G.φ x ↔ ∀ i ∈ T, G.J i (update x i (y i)) = G.J i x) by
    simpa only [piecewise_step hoff] using H S subset_rfl
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    intro hT
    obtain ⟨hiS, hTS⟩ := Finset.insert_subset_iff.mp hT
    obtain ⟨ih₁, ih₂⟩ := ih hTS
    -- the players in `T` are not neighbours of `i`, so `i` does not see their moves
    have hz : ∀ j ∈ G.closedNbhd i, T.piecewise y x j = x j := by
      rintro j (rfl | hj)
      · simp [hi]
      · have : j ∉ T := fun hjT => hS i hiS j (hTS hjT) hj
        simp [this]
    have e₁ : G.J i (T.piecewise y x) = G.J i x := h.local_cost i _ _ hz
    have e₂ : G.J i (update (T.piecewise y x) i (y i)) = G.J i (update x i (y i)) := by
      refine h.local_cost i _ _ fun j hj => ?_
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp only [update_of_ne hji, hz j hj]
    rw [Finset.piecewise_insert]
    have hstep : G.φ (update (T.piecewise y x) i (y i)) ≤ G.φ (T.piecewise y x) := by
      rw [← not_lt, ← h.gt_iff, not_lt, e₁, e₂]
      exact hle i hiS
    have hstep' := h.eq_iff (T.piecewise y x) i (y i)
    rw [e₁, e₂] at hstep'
    refine ⟨hstep.trans ih₁, ?_⟩
    rw [Finset.forall_mem_insert, hstep', ← ih₂]
    constructor
    · intro e
      have : G.φ (T.piecewise y x) = G.φ x := le_antisymm ih₁ (e ▸ hstep)
      exact ⟨e.trans this.symm, this⟩
    · rintro ⟨a, b⟩
      exact a.trans b

/-- **Lemma 1** as in the paper: parallel better responses of players that are not
neighbours do not increase the potential, with equality if and only if every mover was
already at a best response. -/
theorem lemma1 (h : G.Assumption1) {x y : G.Profile} {S : Finset N}
    (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ G.graph.Adj i j) (hoff : ∀ i ∉ S, y i = x i)
    (hbr : ∀ i ∈ S, G.IsBetterResponse i x (y i)) :
    G.φ y ≤ G.φ x ∧ (G.φ y = G.φ x ↔ ∀ i ∈ S, G.IsBest i x (x i)) := by
  obtain ⟨h₁, h₂⟩ := h.potential_step hS hoff fun i hi => (hbr i hi).1
  exact ⟨h₁, h₂.trans (forall₂_congr fun i hi => (hbr i hi).2)⟩

/-- A minimizer of the potential is a pure Nash equilibrium. -/
theorem Assumption1.mem_nashSet_of_isMin (h : G.Assumption1) {x : G.Profile}
    (hx : ∀ y, G.φ x ≤ G.φ y) : x ∈ G.nashSet :=
  mem_nashSet.mpr fun i a => not_lt.mp fun hlt => ((h.lt_iff x i a).mp hlt).not_ge (hx _)

theorem Assumption1.compactSpace (h : G.Assumption1) : CompactSpace G.Profile :=
  have := fun i => isCompact_iff_compactSpace.mp (h.isCompact i)
  inferInstance

theorem Assumption1.nonempty_profile (h : G.Assumption1) : Nonempty G.Profile :=
  ⟨fun i => ⟨(h.nonempty i).some, (h.nonempty i).some_mem⟩⟩

/-- The potential attains its minimum. -/
theorem Assumption1.exists_isMin (h : G.Assumption1) : ∃ x, ∀ y, G.φ x ≤ G.φ y := by
  have := h.compactSpace
  have := h.nonempty_profile
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    h.continuous_potential.continuousOn
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

/-- A pure Nash equilibrium exists. -/
theorem Assumption1.nashSet_nonempty (h : G.Assumption1) : G.nashSet.Nonempty :=
  h.exists_isMin.imp fun _ => h.mem_nashSet_of_isMin

end Lemma1

end GraphGame

end DAPD
