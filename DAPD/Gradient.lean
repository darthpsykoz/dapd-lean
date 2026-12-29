import DAPD.Descent

/-!
# Projected gradient descent

Assumption 2 (the differentiable setting DS), Algorithm 1, Lemma 2 and Corollary 1.
-/

open GameTheoryLib Filter Topology Function Set
open scoped RealInnerProductSpace

namespace DAPD

section Descent

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The descent lemma on a convex set: a function whose gradient is `L`-Lipschitz along the
set lies below its quadratic upper model. -/
theorem le_quadratic_of_lipschitz_gradient {K : Set F} (hK : Convex ℝ K) {f : F → ℝ} {g : F → F}
    {L : ℝ} (hg : ∀ a ∈ K, HasFDerivWithinAt f (innerSL ℝ (g a)) K a)
    (hL : ∀ a ∈ K, ∀ b ∈ K, ‖g a - g b‖ ≤ L * ‖a - b‖) {a b : F} (ha : a ∈ K) (hb : b ∈ K) :
    f b ≤ f a + ⟪g a, b - a⟫ + L / 2 * ‖b - a‖ ^ 2 := by
  let γ : ℝ → F := fun t => a + t • (b - a)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := fun t ht => hK.add_smul_sub_mem ha hb ht
  let ψ : ℝ → ℝ := fun t => f (γ t) - t * ⟪g a, b - a⟫ - L / 2 * t ^ 2 * ‖b - a‖ ^ 2
  have hγd (t : ℝ) : HasDerivWithinAt γ (b - a) (Icc 0 1) t := by
    have := ((hasDerivAt_id t).smul_const (b - a)).const_add a
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ
      (⟪g (γ t), b - a⟫ - ⟪g a, b - a⟫ - L * t * ‖b - a‖ ^ 2) (Icc 0 1) t := by
    intro t ht
    have h₁ : HasDerivWithinAt (fun t => f (γ t)) ⟪g (γ t), b - a⟫ (Icc 0 1) t := by
      have := (hg _ (hγ t ht)).comp_hasDerivWithinAt t (hγd t) hγ
      rwa [innerSL_apply_apply] at this
    have h₂ := ((hasDerivAt_id t).mul_const ⟪g a, b - a⟫).hasDerivWithinAt (s := Icc 0 1)
    have h₃ := ((((hasDerivAt_id t).pow 2).const_mul (L / 2)).mul_const
      (‖b - a‖ ^ 2)).hasDerivWithinAt (s := Icc 0 1)
    refine ((h₁.sub h₂).sub h₃).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hanti : AntitoneOn ψ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t ht => (hψ t ht).continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · exact ((hψ t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt
    · rw [((hψ t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have h₁ : ⟪g (γ t) - g a, b - a⟫ ≤ ‖g (γ t) - g a‖ * ‖b - a‖ := real_inner_le_norm _ _
      have h₂ := hL _ (hγ t ht') a ha
      have h₃ : ‖γ t - a‖ = t * ‖b - a‖ := by
        simp [γ, norm_smul, abs_of_nonneg ht'.1]
      rw [h₃] at h₂
      have h₄ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (b - a))
      rw [inner_sub_left] at h₁
      nlinarith
  have h := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, γ, one_smul, add_sub_cancel, zero_smul, add_zero] at h
  linarith

end Descent

namespace GraphGame

variable {N : Type*} {E : N → Type*} [DecidableEq N]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] (G : GraphGame N E)

/-- Assumption 2 (DS). `grad i x` is the partial gradient `∇_i J_i(x)` and `L i` a Lipschitz
constant of it in the action of player `i`, uniformly in the other actions, as in
equation (8). Second derivatives are not needed. The two continuity fields spell out joint
continuity in the whole profile, which holds when `J_i` is twice differentiable in `x`. -/
structure Assumption2 (grad : ∀ i, (∀ j, E j) → E i) (L : N → ℝ) : Prop where
  hasGradient : ∀ i (x : G.Profile), HasFDerivWithinAt
    (fun a => G.cost (update (G.val x) i a) i) (innerSL ℝ (grad i (G.val x))) (G.actions i) (x i)
  convex : ∀ i (x : G.Profile),
    ConvexOn ℝ (G.actions i) fun a => G.cost (update (G.val x) i a) i
  lipschitz : ∀ i (x : G.Profile) (a b : G.actions i),
    ‖grad i (G.val (update x i a)) - grad i (G.val (update x i b))‖ ≤ L i * ‖(a : E i) - b‖
  L_pos : ∀ i, 0 < L i
  continuous_cost : ∀ i, Continuous (G.J i)
  continuous_grad : ∀ i, Continuous fun x : G.Profile => grad i (G.val x)

variable {G} {grad : ∀ i, (∀ j, E j) → E i} {L : N → ℝ}

/-- Equation (7), one projected gradient step
`F̂_i(x_i, x_{-i}, γ) = P_{X_i}(x_i - γ ∇_i J_i(x))`. The projection is the one of
GameTheoryLib. -/
noncomputable def pgStep (h : G.Assumption1) (grad : ∀ i, (∀ j, E j) → E i) (i : N)
    (x : G.Profile) (γ : ℝ) : G.actions i :=
  MathlibExtras.metricProjection (h.nonempty i) (h.isCompact i).isComplete (h.convex i)
    ((x i : E i) - γ • grad i (G.val x))

theorem continuous_pgStep (h : G.Assumption1) (h2 : G.Assumption2 grad L) (i : N) :
    Continuous fun p : G.Profile × ℝ => pgStep h grad i p.1 p.2 := by
  refine (MathlibExtras.lipschitzWith_metricProjection _ _ _).continuous.comp ?_
  have h₁ : Continuous fun p : G.Profile × ℝ => ((p.1 i : G.actions i) : E i) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  exact h₁.sub (continuous_snd.smul ((h2.continuous_grad i).comp continuous_fst))

theorem pgStep_eq_iff (h : G.Assumption1) (i : N) (x : G.Profile) {γ : ℝ} (hγ : 0 < γ) :
    pgStep h grad i x γ = x i ↔ ∀ y ∈ G.actions i, 0 ≤ ⟪grad i (G.val x), y - x i⟫ := by
  rw [pgStep, MathlibExtras.metricProjection_eq_iff]
  refine forall₂_congr fun y _ => ?_
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos,
    mul_nonneg_iff_of_pos_left hγ]

/-- First-order condition: `x_i` is a best response exactly when no feasible direction has a
negative directional derivative. This uses convexity of `J_i` in `x_i`. -/
theorem isBest_iff_gradient (h2 : G.Assumption2 grad L) (i : N) (x : G.Profile) :
    G.IsBest i x (x i) ↔ ∀ y ∈ G.actions i, 0 ≤ ⟪grad i (G.val x), y - x i⟫ := by
  have hd := (h2.hasGradient i x).neg
  have key := MathlibExtras.isMaxOn_iff_fderiv_nonpos (h2.convex i x).neg (x i).2 hd
  simp only [neg_apply, innerSL_apply_apply, neg_nonpos] at key
  rw [← key, isBest_self_iff, isMaxOn_iff]
  constructor
  · intro H y hy
    have := H ⟨y, hy⟩
    rw [J_update] at this
    simpa [J, val] using this
  · intro H b
    have := H b b.2
    rw [J_update]
    simpa [J, val] using this

/-- `F̂_i(x, γ) = x_i` exactly at best responses. In particular this does not depend on `γ`. -/
theorem pgStep_eq_iff_isBest (h : G.Assumption1) (h2 : G.Assumption2 grad L) (i : N)
    (x : G.Profile) {γ : ℝ} (hγ : 0 < γ) :
    pgStep h grad i x γ = x i ↔ G.IsBest i x (x i) := by
  rw [pgStep_eq_iff h i x hγ, isBest_iff_gradient h2]

/-- Lemma 2 with the size of the decrease: one step with `γ ∈ (0, 1/L_i]` lowers the cost by
at least `‖F̂_i - x_i‖² / (2γ)`. -/
theorem pgStep_decrease (h : G.Assumption1) (h2 : G.Assumption2 grad L) (i : N)
    (x : G.Profile) {γ : ℝ} (hγ : γ ∈ Ioc 0 (L i)⁻¹) :
    G.J i (update x i (pgStep h grad i x γ)) +
      1 / (2 * γ) * dist (pgStep h grad i x γ) (x i) ^ 2 ≤ G.J i x := by
  set p := pgStep h grad i x γ with hp
  have hproj := MathlibExtras.metricProjection_inner_le_zero (h.nonempty i)
    (h.isCompact i).isComplete (h.convex i) ((x i : E i) - γ • grad i (G.val x)) (x i) (x i).2
  change ⟪(x i : E i) - γ • grad i (G.val x) - p, (x i : E i) - p⟫ ≤ 0 at hproj
  have hquad := le_quadratic_of_lipschitz_gradient (h.convex i)
    (f := fun a => G.cost (update (G.val x) i a) i) (g := fun a => grad i (update (G.val x) i a))
    (L := L i) ?_ ?_ (x i).2 p.2
  · have hx : update (G.val x) i (x i : E i) = G.val x := update_eq_self _ _
    simp only [hx] at hquad
    rw [J_update, J, Subtype.dist_eq, dist_eq_norm]
    have e : (x i : E i) - γ • grad i (G.val x) - p =
        ((x i : E i) - p) - γ • grad i (G.val x) := by abel
    rw [e, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left] at hproj
    have e₂ : ⟪grad i (G.val x), (p : E i) - x i⟫ = -⟪grad i (G.val x), (x i : E i) - p⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [e₂] at hquad
    rw [norm_sub_rev (x i : E i) p] at hproj
    set s := ‖(p : E i) - x i‖ ^ 2
    have hs : 0 ≤ s := sq_nonneg _
    have hLγ : L i * γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hγ.2 (h2.L_pos i).le
      rwa [mul_inv_cancel₀ (h2.L_pos i).ne'] at this
    have h₁ : s / γ ≤ ⟪grad i (G.val x), (x i : E i) - p⟫ := by
      rw [div_le_iff₀ hγ.1]
      linarith
    have h₂ : L i / 2 * s ≤ 1 / (2 * γ) * s := by
      refine mul_le_mul_of_nonneg_right ?_ hs
      rw [div_le_div_iff₀ two_pos (by linarith [hγ.1])]
      linarith
    have h₃ : 1 / (2 * γ) * s + 1 / (2 * γ) * s = s / γ := by
      field_simp
      ring
    linarith
  · intro a ha
    have := h2.hasGradient i (update x i ⟨a, ha⟩)
    simpa [val_update] using this
  · intro a ha b hb
    simpa [val_update] using h2.lipschitz i x ⟨a, ha⟩ ⟨b, hb⟩

/-- **Lemma 2**: `J_i(F̂_i(x, γ), x_{-i}) ≤ J_i(x)`, with equality if and only if
`F̂_i(x, γ) = x_i`. -/
theorem lemma2 (h : G.Assumption1) (h2 : G.Assumption2 grad L) (i : N) (x : G.Profile) {γ : ℝ}
    (hγ : γ ∈ Ioc 0 (L i)⁻¹) :
    G.J i (update x i (pgStep h grad i x γ)) ≤ G.J i x ∧
      (G.J i (update x i (pgStep h grad i x γ)) = G.J i x ↔ pgStep h grad i x γ = x i) := by
  have hd := pgStep_decrease h h2 i x hγ
  have hc : 0 < 1 / (2 * γ) := by have := hγ.1; positivity
  have h₀ := mul_nonneg hc.le (sq_nonneg (dist (pgStep h grad i x γ) (x i)))
  refine ⟨by linarith, fun e => ?_, fun e => by rw [e, update_eq_self]⟩
  have : 1 / (2 * γ) * dist (pgStep h grad i x γ) (x i) ^ 2 = 0 := by linarith
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left hc.ne'))

/-- One projected gradient step is a better response in the sense of Definition 3. -/
theorem pgStep_isBetterResponse (h : G.Assumption1) (h2 : G.Assumption2 grad L) (i : N)
    (x : G.Profile) {γ : ℝ} (hγ : γ ∈ Ioc 0 (L i)⁻¹) :
    G.IsBetterResponse i x (pgStep h grad i x γ) :=
  ⟨(lemma2 h h2 i x hγ).1, (lemma2 h h2 i x hγ).2.trans (pgStep_eq_iff_isBest h h2 i x hγ.1)⟩

/-- The iterates `F̂_i^m(x)` of Algorithm 1 with step sizes `γ 0, γ 1, …`. The `break` in
line 5 changes nothing, because a fixed point stays fixed, see `gd_eq_of_isBest`. -/
noncomputable def gd (h : G.Assumption1) (grad : ∀ i, (∀ j, E j) → E i) (i : N) (x : G.Profile)
    (γ : ℕ → ℝ) : ℕ → G.actions i
  | 0 => x i
  | m + 1 => pgStep h grad i (update x i (gd h grad i x γ m)) (γ m)

/-- Once the iterate is a best response, all further steps leave it unchanged. -/
theorem gd_eq_of_isBest (h : G.Assumption1) (h2 : G.Assumption2 grad L) (i : N) (x : G.Profile)
    {γ : ℕ → ℝ} (hγ : ∀ m, 0 < γ m) {m : ℕ}
    (hm : G.IsBest i x (gd h grad i x γ m)) : ∀ m' ≥ m, gd h grad i x γ m' = gd h grad i x γ m := by
  intro m' hm'
  induction m', hm' using Nat.le_induction with
  | base => rfl
  | succ l _ ih =>
    rw [gd, ih]
    have : G.IsBest i (update x i (gd h grad i x γ m)) (update x i (gd h grad i x γ m) i) := by
      rw [isBest_iff] at hm ⊢
      simpa using hm
    simpa using (pgStep_eq_iff_isBest h h2 i _ (hγ l)).mpr this

/-- `a` is a possible output of **Algorithm 1** with `M` steps for player `i` at `x`. All step
sizes lie in `(0, 1/L_i]`, and the first one is chosen by the line search of line 3. Line 3
searches from `x_i` in the printed pseudocode and from the current iterate `x_i⁺` in the
text. The first step is the same in both versions, and the later steps are left free here,
so the results below cover both, as well as an inexact line search after the first step. -/
def IsGDOutput (h : G.Assumption1) (grad : ∀ i, (∀ j, E j) → E i) (L : N → ℝ) (M : ℕ) (i : N)
    (x : G.Profile) (a : G.actions i) : Prop :=
  ∃ γ : ℕ → ℝ, (∀ m, γ m ∈ Ioc 0 (L i)⁻¹) ∧
    (∀ t ∈ Ioc 0 (L i)⁻¹, G.J i (update x i (pgStep h grad i x (γ 0))) ≤
      G.J i (update x i (pgStep h grad i x t))) ∧ a = gd h grad i x γ M

/-- The minimum in line 3 of Algorithm 1 is attained, although the interval `(0, 1/L_i]` is
not closed. -/
theorem exists_lineSearch (h : G.Assumption1) (h2 : G.Assumption2 grad L) (i : N)
    (x : G.Profile) : ∃ γ ∈ Ioc 0 (L i)⁻¹, ∀ t ∈ Ioc 0 (L i)⁻¹,
      G.J i (update x i (pgStep h grad i x γ)) ≤ G.J i (update x i (pgStep h grad i x t)) := by
  have hL : 0 < (L i)⁻¹ := inv_pos.mpr (h2.L_pos i)
  have hmem : (L i)⁻¹ ∈ Ioc 0 (L i)⁻¹ := ⟨hL, le_rfl⟩
  have hcont : Continuous fun t => G.J i (update x i (pgStep h grad i x t)) :=
    (h2.continuous_cost i).comp (continuous_const.update i
      ((continuous_pgStep h h2 i).comp (Continuous.prodMk_right x)))
  obtain ⟨γ, hγ, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hcont.continuousOn
  rcases eq_or_lt_of_le hγ.1 with h0 | h0
  · -- the minimum is at `0`, so no step improves
    refine ⟨_, hmem, fun t ht => ?_⟩
    have h₁ := (lemma2 h h2 i x hmem).1
    have h₂ : G.J i (update x i (pgStep h grad i x γ)) ≤ _ := hmin ⟨ht.1.le, ht.2⟩
    have h₃ : pgStep h grad i x γ = x i := by
      rw [← h0, pgStep, zero_smul, sub_zero]
      exact Subtype.ext (MathlibExtras.metricProjection_of_mem _ _ _ (x i).2)
    rw [h₃, update_eq_self] at h₂
    exact h₁.trans h₂
  · exact ⟨γ, ⟨h0, hγ.2⟩, fun t ht => hmin ⟨ht.1.le, ht.2⟩⟩

/-- Algorithm 1 always has an output. -/
theorem exists_isGDOutput (h : G.Assumption1) (h2 : G.Assumption2 grad L) (M : ℕ) (i : N)
    (x : G.Profile) : ∃ a, IsGDOutput h grad L M i x a := by
  obtain ⟨γ, hγ, hmin⟩ := exists_lineSearch h h2 i x
  exact ⟨_, fun _ => γ, fun _ => hγ, hmin, rfl⟩

/-- **Corollary 1**, equation (10): `m` projected gradient steps do not increase the cost. -/
theorem corollary1 (h : G.Assumption1) (h2 : G.Assumption2 grad L) (i : N) (x : G.Profile)
    {γ : ℕ → ℝ} (hγ : ∀ m, γ m ∈ Ioc 0 (L i)⁻¹) (m : ℕ) :
    G.J i (update x i (gd h grad i x γ m)) ≤ G.J i x := by
  induction m with
  | zero => simp [gd]
  | succ m ih =>
    have := (lemma2 h h2 i (update x i (gd h grad i x γ m)) (hγ m)).1
    rw [update_idem] at this
    exact this.trans ih

/-- **Corollary 1**, equation (11): the same for parallel updates of players that are not
neighbours, for the cost of each mover. -/
theorem corollary1_parallel (h : G.Assumption1) (h2 : G.Assumption2 grad L) {x y : G.Profile}
    {S : Finset N} (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ G.graph.Adj i j) (hoff : ∀ i ∉ S, y i = x i)
    {γ : N → ℕ → ℝ} (hγ : ∀ i m, γ i m ∈ Ioc 0 (L i)⁻¹) {m : ℕ}
    (hy : ∀ i ∈ S, y i = gd h grad i x (γ i) m) : ∀ i ∈ S, G.J i y ≤ G.J i x := by
  intro i hi
  have e : G.J i y = G.J i (update x i (y i)) := by
    refine h.local_cost i _ _ ?_
    rintro j (rfl | hj)
    · simp
    · have hne : j ≠ i := fun e => G.graph.loopless.irrefl i (e ▸ hj)
      rw [update_of_ne hne]
      exact hoff j fun hjS => hS i hi j hjS hj
  rw [e, hy i hi]
  exact corollary1 h h2 i x (hγ i) m

/-- The residual used for Algorithm 1: a multiple of the squared length of a step of size
`1/L_i`. -/
noncomputable def gdResidual (h : G.Assumption1) (grad : ∀ i, (∀ j, E j) → E i) (L : N → ℝ)
    (i : N) (x : G.Profile) : ℝ :=
  L i / 4 * dist (pgStep h grad i x (L i)⁻¹) (x i) ^ 2

theorem isResidual_gd (h : G.Assumption1) (h2 : G.Assumption2 grad L) {M : ℕ} (hM : 0 < M) :
    G.IsResidual (fun i => L i / (4 * M)) (gdResidual h grad L) where
  pos i := by have := h2.L_pos i; positivity
  nonneg i x := by have := h2.L_pos i; unfold gdResidual; positivity
  continuous i := by
    unfold gdResidual
    exact continuous_const.mul ((((continuous_pgStep h h2 i).comp
      (Continuous.prodMk_left _)).dist (continuous_apply i)).pow 2)
  isBest i x hx := by
    have hL := h2.L_pos i
    refine (pgStep_eq_iff_isBest h h2 i x (inv_pos.mpr hL)).mp ?_
    simpa [gdResidual, hL.ne'] using hx

/-- The sufficient decrease of Algorithm 1. -/
theorem IsGDOutput.decrease (h : G.Assumption1) (h2 : G.Assumption2 grad L) {M : ℕ}
    (hM : 0 < M) {i : N} {x : G.Profile} {a : G.actions i} (ha : IsGDOutput h grad L M i x a) :
    G.J i (update x i a) + L i / (4 * M) * dist a (x i) ^ 2 + gdResidual h grad L i x ≤
      G.J i x := by
  obtain ⟨γ, hγ, hmin, rfl⟩ := ha
  have hL := h2.L_pos i
  have hLmem : (L i)⁻¹ ∈ Ioc 0 (L i)⁻¹ := ⟨inv_pos.mpr hL, le_rfl⟩
  -- every step decreases the cost by at least `L/2` times its squared length
  have hstep (y : G.Profile) {t : ℝ} (ht : t ∈ Ioc 0 (L i)⁻¹) :
      G.J i (update y i (pgStep h grad i y t)) + L i / 2 * dist (pgStep h grad i y t) (y i) ^ 2 ≤
        G.J i y := by
    refine le_trans ?_ (pgStep_decrease h h2 i y ht)
    have : L i / 2 ≤ 1 / (2 * t) := by
      have h₁ : L i ≤ t⁻¹ := (le_inv_comm₀ ht.1 hL).mp ht.2
      have h₂ : 1 / (2 * t) = t⁻¹ / 2 := by field_simp
      rw [h₂]
      linarith
    gcongr
  induction M, hM using Nat.le_induction with
  | base =>
    have h₁ := hstep x (hγ 0)
    have h₂ := hstep x hLmem
    have h₃ := hmin _ hLmem
    have e : gd h grad i x γ 1 = pgStep h grad i x (γ 0) := by simp [gd]
    simp only [e, gdResidual, Nat.succ_eq_add_one, zero_add, Nat.cast_one, mul_one]
    linarith
  | succ m hm ih =>
    set z := gd h grad i x γ m with hz
    have h₁ := hstep (update x i z) (hγ m)
    rw [update_idem, update_self] at h₁
    have e : gd h grad i x γ (m + 1) = pgStep h grad i (update x i z) (γ m) := rfl
    rw [e]
    set w := pgStep h grad i (update x i z) (γ m)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have htri : dist w (x i) ≤ dist z (x i) + dist w z := by
      rw [add_comm]; exact dist_triangle _ _ _
    set A := dist z (x i)
    set B := dist w z
    have hA : 0 ≤ A := dist_nonneg
    have hB : 0 ≤ B := dist_nonneg
    have h₂ : dist w (x i) ^ 2 ≤ (A + B) ^ 2 := by gcongr
    have h₃ : (A + B) ^ 2 / (m + 1) ≤ A ^ 2 / m + B ^ 2 := by
      rw [div_add' _ _ _ hm'.ne', div_le_div_iff₀ (by positivity) hm']
      nlinarith [sq_nonneg (A - m * B)]
    have h₄ : L i / (4 * ((m + 1 : ℕ) : ℝ)) * dist w (x i) ^ 2 ≤
        L i / (4 * m) * A ^ 2 + L i / 2 * B ^ 2 := by
      calc _ ≤ L i / (4 * ((m + 1 : ℕ) : ℝ)) * (A + B) ^ 2 := by gcongr
        _ = L i / 4 * ((A + B) ^ 2 / (m + 1)) := by push_cast; field_simp
        _ ≤ L i / 4 * (A ^ 2 / m + B ^ 2) := by gcongr
        _ = L i / (4 * m) * A ^ 2 + L i / 4 * B ^ 2 := by field_simp
        _ ≤ _ := by nlinarith [mul_nonneg hL.le (sq_nonneg B)]
    linarith

end GraphGame

end DAPD
