import DAPD.Gradient

/-!
# DAPD (Algorithm 3), the schedulers, and Theorems 1 and 2

The players are `Fin n`, in the order used by round robin (RR) and for breaking ties in the
largest cost decrease scheduler (LCD). A run alternates `p` LCD iterations and `n` RR
iterations. The value `p = 0` gives RR alone.
-/

open GameTheoryLib Filter Topology Function Set

namespace DAPD

/-- The variables of Algorithm 3 at the start of an iteration. -/
structure State {n : ℕ} {E : Fin n → Type*} (G : GraphGame (Fin n) E) where
  /-- The action profile `x(k)`. -/
  act : G.Profile
  /-- The scheduler scores `b_i`, which start at `∞`. -/
  score : Fin n → WithTop ℝ
  /-- `flag_i = 1`. -/
  flag : Fin n → Prop

namespace GraphGame

variable {n : ℕ} {E : Fin n → Type*} (G : GraphGame (Fin n) E)

/-- The LCD scheduler: `i` updates if `i = max (argmax_{j ∈ N̄_i} b_j)`. -/
def lcd (b : Fin n → WithTop ℝ) : Set (Fin n) :=
  {i | IsGreatest {j | j ∈ G.closedNbhd i ∧ ∀ l ∈ G.closedNbhd i, b l ≤ b j} i}

/-- The players scheduled at iteration `k`: in each period of length `p + n`, first `p`
iterations of LCD, then one RR sweep. -/
def scheduled (p k : ℕ) (b : Fin n → WithTop ℝ) : Set (Fin n) :=
  {i | if k % (p + n) < p then i ∈ G.lcd b else (i : ℕ) = k % (p + n) - p}

/-- The players that update at iteration `k`, lines 3 to 5 of Algorithm 3. -/
def updating (p k : ℕ) (s : State G) : Set (Fin n) :=
  {i | i ∈ G.scheduled p k s.score ∧ ∃ j ∈ G.closedNbhd i, s.flag j}

variable [∀ i, NormedAddCommGroup (E i)]

/-- `s` is a run of **Algorithm 3** with tolerance `τ`. `R i x a` says that `a` is a possible
output of the optimizer (Algorithm 1 or 2) for player `i` at the profile `x`. -/
structure IsRun (R : ∀ i, G.Profile → G.actions i → Prop) (τ : ℝ) (p : ℕ) (s : ℕ → State G) :
    Prop where
  score_zero : ∀ i, (s 0).score i = ⊤
  flag_zero : ∀ i, (s 0).flag i
  act_update : ∀ k, ∀ i ∈ G.updating p k (s k), R i (s k).act ((s (k + 1)).act i)
  flag_update : ∀ k, ∀ i ∈ G.updating p k (s k),
    ((s (k + 1)).flag i ↔ ¬ dist ((s (k + 1)).act i) ((s k).act i) < τ)
  score_update : ∀ k, ∀ i ∈ G.updating p k (s k), (s (k + 1)).score i =
    ((G.J i (s k).act - G.J i (update (s k).act i ((s (k + 1)).act i)) : ℝ) : WithTop ℝ)
  act_stay : ∀ k, ∀ i ∉ G.updating p k (s k), (s (k + 1)).act i = (s k).act i
  flag_stay : ∀ k, ∀ i ∉ G.updating p k (s k), ((s (k + 1)).flag i ↔ (s k).flag i)
  score_stay : ∀ k, ∀ i ∉ G.updating p k (s k), (s (k + 1)).score i = (s k).score i

variable {G}

omit [∀ i, NormedAddCommGroup (E i)] in
/-- LCD never schedules two neighbours. -/
theorem lcd_indep (b : Fin n → WithTop ℝ) {i j : Fin n} (hi : i ∈ G.lcd b) (hj : j ∈ G.lcd b) :
    ¬ G.graph.Adj i j := by
  intro hij
  have hji : j ∈ G.closedNbhd i := Or.inr hij
  have hij' : i ∈ G.closedNbhd j := Or.inr hij.symm
  have h₁ : b i = b j := le_antisymm (hj.1.2 i hij') (hi.1.2 j hji)
  have h₂ : j ≤ i := hi.2 ⟨hji, fun l hl => h₁ ▸ hi.1.2 l hl⟩
  have h₃ : i ≤ j := hj.2 ⟨hij', fun l hl => h₁ ▸ hj.1.2 l hl⟩
  exact hij.ne (le_antisymm h₃ h₂)

omit [∀ i, NormedAddCommGroup (E i)] in
/-- LCD always schedules somebody. -/
theorem lcd_nonempty (hn : 0 < n) (b : Fin n → WithTop ℝ) : (G.lcd b).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨m, hm⟩ := Finite.exists_max b
  obtain ⟨i, hi, hmax⟩ := (Set.toFinite {i | b i = b m}).exists_maximalFor id _ ⟨m, rfl⟩
  have hi' : b i = b m := hi
  refine ⟨i, ⟨Or.inl rfl, fun l _ => hi' ▸ hm l⟩, fun j hj => ?_⟩
  have hbj : b j = b m := le_antisymm (hm j) (hi' ▸ hj.2 i (Or.inl rfl))
  by_contra! hlt
  exact hlt.not_ge (hmax hbj hlt.le)

omit [∀ i, NormedAddCommGroup (E i)] in
theorem scheduled_indep (p k : ℕ) (b : Fin n → WithTop ℝ) {i j : Fin n}
    (hi : i ∈ G.scheduled p k b) (hj : j ∈ G.scheduled p k b) : ¬ G.graph.Adj i j := by
  simp only [scheduled, mem_ofPred_eq] at hi hj
  split_ifs at hi hj
  · exact lcd_indep b hi hj
  · rw [Fin.ext (hi.trans hj.symm)]
    exact G.graph.loopless.irrefl j

omit [∀ i, NormedAddCommGroup (E i)] in
/-- The RR sweeps schedule every player once per period, whatever the scores are. -/
theorem exists_scheduled (p k : ℕ) (i : Fin n) :
    ∃ l < p + n, ∀ b, i ∈ G.scheduled p (k + l) b := by
  have hP : 0 < p + n := by have := i.pos; lia
  refine ⟨(p + i + (p + n) - k % (p + n)) % (p + n), Nat.mod_lt _ hP, fun b => ?_⟩
  have hk := Nat.mod_lt k hP
  have e : (k + (p + i + (p + n) - k % (p + n)) % (p + n)) % (p + n) = p + i := by
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show k % (p + n) + (p + i + (p + n) - k % (p + n)) = p + i + (p + n) by lia,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.2; lia)]
  simp only [scheduled, mem_ofPred_eq, e]
  rw [ite_eq_right (by lia)]
  lia

variable {R : ∀ i, G.Profile → G.actions i → Prop} {p : ℕ} {s : ℕ → State G}

/-- With tolerance `τ = 0` the flags never drop, so that the scheduled players update. This
is the dynamical system (13) of the paper. -/
theorem IsRun.updating_eq (hs : G.IsRun R 0 p s) (k : ℕ) :
    G.updating p k (s k) = G.scheduled p k (s k).score := by
  have hflag : ∀ k i, (s k).flag i := by
    intro k
    induction k with
    | zero => exact hs.flag_zero
    | succ k ih =>
      intro i
      by_cases hi : i ∈ G.updating p k (s k)
      · exact (hs.flag_update k i hi).mpr dist_nonneg.not_gt
      · exact (hs.flag_stay k i hi).mpr (ih i)
  ext i
  exact ⟨fun h => h.1, fun h => ⟨h, i, Or.inl rfl, hflag k i⟩⟩

/-- A run exists from every initial profile if the optimizer always has an output. -/
theorem exists_isRun (hR : ∀ i x, ∃ a, R i x a) (τ : ℝ) (p : ℕ) (x₀ : G.Profile) :
    ∃ s, G.IsRun R τ p s ∧ (s 0).act = x₀ := by
  classical
  choose F hF using hR
  let next (k : ℕ) (s : State G) : State G :=
    { act := fun i => if i ∈ G.updating p k s then F i s.act else s.act i
      score := fun i => if i ∈ G.updating p k s then
        ((G.J i s.act - G.J i (update s.act i (F i s.act)) : ℝ) : WithTop ℝ) else s.score i
      flag := fun i => if i ∈ G.updating p k s then ¬ dist (F i s.act) (s.act i) < τ
        else s.flag i }
  let s : ℕ → State G := fun k => Nat.rec ⟨x₀, fun _ => ⊤, fun _ => True⟩ next k
  have hs (k : ℕ) : s (k + 1) = next k (s k) := rfl
  refine ⟨s, ⟨fun _ => rfl, fun _ => trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;>
  · intro k i hi
    simp only [hs, next, hi, ite_true, ite_false, hF]

variable [∀ i, InnerProductSpace ℝ (E i)] {grad : ∀ i, (∀ j, E j) → E i} {L : Fin n → ℝ}

/-- A run of DAPD with Algorithm 1 is a descent run. -/
theorem IsRun.isDescentRun (h : G.Assumption1) (h2 : G.Assumption2 grad L) {M : ℕ}
    (hM : 0 < M) (hs : G.IsRun (IsGDOutput h grad L M) 0 p s) :
    ∃ Θ, G.IsDescentRun (fun i => L i / (4 * M)) (gdResidual h grad L) (p + n)
      (fun k => (s k).act) Θ := by
  classical
  refine ⟨fun k => Finset.univ.filter (· ∈ G.updating p k (s k)), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro k i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact scheduled_indep p k _ hi.1 hj.1
  · intro k i hi
    exact hs.act_stay k i (by simpa using hi)
  · intro k i hi
    exact (hs.act_update k i (by simpa using hi)).decrease h h2 hM
  · intro k i
    obtain ⟨l, hl, hi⟩ := exists_scheduled (G := G) p k i
    exact ⟨l, hl, by simpa [hs.updating_eq] using hi _⟩

/-- **Theorem 1** (convergence in DS). Under Assumptions 1 and 2, DAPD with Algorithm 1 and
either scheduler converges to the set of pure Nash equilibria, and this set is not empty.
The tolerance is `τ = 0`, see `Counterexamples.lean` for `τ > 0`. -/
theorem theorem1 (h : G.Assumption1) (h2 : G.Assumption2 grad L) {M : ℕ} (hM : 0 < M)
    (hs : G.IsRun (IsGDOutput h grad L M) 0 p s) :
    G.nashSet.Nonempty ∧
      Tendsto (fun k => Metric.infDist (s k).act G.nashSet) atTop (𝓝 0) := by
  obtain ⟨Θ, hΘ⟩ := hs.isDescentRun h h2 hM
  exact ⟨h.nashSet_nonempty, hΘ.tendsto_infDist h h2.continuous_cost (isResidual_gd h h2 hM)⟩

/-- Theorem 1 for cluster points: each of them is a pure Nash equilibrium. -/
theorem theorem1_clusterPt (h : G.Assumption1) (h2 : G.Assumption2 grad L) {M : ℕ} (hM : 0 < M)
    (hs : G.IsRun (IsGDOutput h grad L M) 0 p s) {z : G.Profile}
    (hz : MapClusterPt z atTop fun k => (s k).act) : z ∈ G.nashSet := by
  obtain ⟨Θ, hΘ⟩ := hs.isDescentRun h h2 hM
  exact hΘ.mem_nashSet_of_mapClusterPt h h2.continuous_cost (isResidual_gd h h2 hM) hz

/-- Theorem 1 when the pure Nash equilibrium is unique: the action profiles converge to it. -/
theorem theorem1_unique (h : G.Assumption1) (h2 : G.Assumption2 grad L) {M : ℕ} (hM : 0 < M)
    (hs : G.IsRun (IsGDOutput h grad L M) 0 p s) {z : G.Profile} (hz : G.nashSet = {z}) :
    Tendsto (fun k => (s k).act) atTop (𝓝 z) := by
  have := (theorem1 h h2 hM hs).2
  simp only [hz, Metric.infDist_singleton] at this
  exact tendsto_iff_dist_tendsto_zero.mpr this

/-- A coordinatewise minimum of a convex potential that is differentiable on `X` is a global
minimum. So the pure Nash equilibria are the minimizers of the potential. -/
theorem isMin_of_mem_nashSet (h : G.Assumption1)
    (hconv : ConvexOn ℝ {q | ∀ i, q i ∈ G.actions i} G.potential)
    (hdiff : DifferentiableOn ℝ G.potential {q | ∀ i, q i ∈ G.actions i})
    {x : G.Profile} (hx : x ∈ G.nashSet) (y : G.Profile) : G.φ x ≤ G.φ y := by
  have hxX : ∀ i, G.val x i ∈ G.actions i := fun i => (x i).2
  refine MathlibExtras.isMinOn_of_coordinatewise hconv hxX (hdiff _ hxX) (fun i a ha => ?_)
    (show G.val y ∈ {q | ∀ i, q i ∈ G.actions i} from fun i => (y i).2)
  have h₁ := mem_nashSet.mp hx i ⟨a, ha⟩
  have h₂ : G.φ x ≤ G.φ (update x i ⟨a, ha⟩) :=
    not_lt.mp fun hlt => ((h.lt_iff x i _).mpr hlt).not_ge h₁
  simpa [φ, val_update] using h₂

/-- **Theorem 2** (stability in DS), with a corrected hypothesis: the potential is convex
**and differentiable on `X`**. The printed statement only asks for convexity, and is false in
that form, see `Counterexamples.theorem2_fails`. -/
theorem theorem2 (h : G.Assumption1) (h2 : G.Assumption2 grad L)
    (hconv : ConvexOn ℝ {q | ∀ i, q i ∈ G.actions i} G.potential)
    (hdiff : DifferentiableOn ℝ G.potential {q | ∀ i, q i ∈ G.actions i})
    {M : ℕ} (hM : 0 < M) (p : ℕ) :
    IsUGAS G.nashSet
      {x | ∃ s, G.IsRun (IsGDOutput h grad L M) 0 p s ∧ x = fun k => (s k).act} := by
  obtain ⟨h₁, h₂⟩ := isUGAS_nashSet h h2.continuous_cost (isResidual_gd h h2 hM)
    (fun x hx y => isMin_of_mem_nashSet h hconv hdiff hx y) (p + n)
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, H⟩ := h₁ ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro x ⟨s, hs, rfl⟩
    exact H _ (hs.isDescentRun h h2 hM)
  · intro ε hε
    obtain ⟨T, H⟩ := h₂ ε hε
    refine ⟨T, ?_⟩
    rintro x ⟨s, hs, rfl⟩
    exact H _ (hs.isDescentRun h h2 hM)

end GraphGame

end DAPD
