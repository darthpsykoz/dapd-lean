import DAPD.Interval

/-!
# Three statements of the paper that need a correction

* `theorem2_fails`: convexity of the potential is not enough for Theorem 2.
* `theorem3_fails_with_ties`: Theorem 3 fails if SOO breaks ties arbitrarily.
* `lemma2_boundary`: a boundary point need not be a fixed point of the projected gradient.

There is also `theorem1_fails_with_tolerance`, which shows why Theorem 1 is stated with
tolerance `τ = 0`.
-/

open GameTheoryLib Filter Topology Function Set

namespace DAPD.Counterexamples

open GraphGame

/-! ### A two-player game with an unstable Nash equilibrium -/

/-- The harmonic term `uv / (u + v)`. -/
noncomputable def harm (u v : ℝ) : ℝ := u * v / (u + v)

/-- Two neighbours with actions in `[0, 1]` and costs `J₁ = (1 - x₂) x₁`, `J₂ = (1 - x₁) x₂`.
The potential is `φ = 1 - (1 - x₁)(1 - x₂) / ((1 - x₁) + (1 - x₂))`. -/
noncomputable def G₂ : GraphGame (Fin 2) fun _ => ℝ where
  graph := ⊤
  actions _ := Icc 0 1
  cost x i := (1 - x (i + 1)) * x i
  potential x := 1 - harm (1 - x 0) (1 - x 1)

theorem harm_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ harm u v := by
  unfold harm; positivity

theorem harm_comm (u v : ℝ) : harm u v = harm v u := by
  unfold harm; rw [mul_comm, add_comm]

theorem harm_le (t : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    harm u v ≤ t ^ 2 * u + (1 - t) ^ 2 * v := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have h₁ : u = 0 := by linarith
    have h₂ : v = 0 := by linarith
    simp [harm, h₁, h₂]
  · rw [harm, div_le_iff₀ h]
    nlinarith [sq_nonneg (t * (u + v) - v)]

theorem exists_harm_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ t : ℝ, harm u v = t ^ 2 * u + (1 - t) ^ 2 * v := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have h₁ : u = 0 := by linarith
    have h₂ : v = 0 := by linarith
    exact ⟨0, by simp [harm, h₁, h₂]⟩
  · refine ⟨v / (u + v), ?_⟩
    rw [harm]
    field_simp
    ring

theorem harm_lt_iff {v a b : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harm b v < harm a v ↔ v * b < v * a := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [harm]
  · rw [harm, harm, div_lt_div_iff₀ (by linarith) (by linarith)]
    constructor
    · intro h
      by_contra! h'
      nlinarith
    · intro h
      nlinarith

theorem continuousOn_harm : ContinuousOn (fun z : ℝ × ℝ => harm z.1 z.2) {z | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have h₁ : u = 0 := by simp only at hu hv h; linarith
    have h₂ : v = 0 := by simp only at hu hv h; linarith
    subst h₁ h₂
    have h0 : harm 0 0 = 0 := by simp [harm]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero' (g := fun z : ℝ × ℝ => z.1) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using harm_nonneg hz.1 hz.2
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using harm_le 1 hz.1 hz.2
    · exact (continuous_fst.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
  · refine ContinuousAt.continuousWithinAt ?_
    unfold harm
    exact (continuousAt_fst.mul continuousAt_snd).div (continuousAt_fst.add continuousAt_snd) h.ne'

theorem G₂_J (i : Fin 2) (x : G₂.Profile) : G₂.J i x = (1 - (x (i + 1) : ℝ)) * x i := rfl

theorem G₂_φ (x : G₂.Profile) : G₂.φ x = 1 - harm (1 - x 0) (1 - x 1) := rfl

theorem fin2_ne (i : Fin 2) : i + 1 ≠ i := by fin_cases i <;> decide

theorem G₂_val_next (x : G₂.Profile) (i : Fin 2) (a : G₂.actions i) :
    G₂.val (update x i a) (i + 1) = x (i + 1) :=
  congrArg Subtype.val (update_of_ne (fin2_ne i) a x)

theorem G₂_J_update (i : Fin 2) (x : G₂.Profile) (a : G₂.actions i) :
    G₂.J i (update x i a) = (1 - (x (i + 1) : ℝ)) * a := by
  rw [G₂_J, update_self, update_of_ne (fin2_ne i)]

theorem G₂_mem (x : G₂.Profile) (i : Fin 2) : 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ 1 := (x i).2

/-- The game satisfies Assumption 1. -/
theorem G₂_assumption1 : G₂.Assumption1 where
  nonempty _ := ⟨0, by norm_num [G₂]⟩
  isCompact _ := isCompact_Icc
  convex _ := convex_Icc 0 1
  local_cost i x y h := by
    have h₁ := h i (Or.inl rfl)
    have h₂ := h (i + 1) (Or.inr (fin2_ne i).symm)
    rw [G₂_J, G₂_J, h₁, h₂]
  ordinal := by
    intro (x : G₂.Profile) i (a : G₂.actions i)
    change -G₂.J i x < -G₂.J i (update x i a) ↔ -G₂.φ x < -G₂.φ (update x i a)
    rw [neg_lt_neg_iff, neg_lt_neg_iff, G₂_J_update, G₂_J, G₂_φ, G₂_φ, sub_lt_sub_iff_left]
    have ha : 0 ≤ (a : ℝ) ∧ (a : ℝ) ≤ 1 := a.2
    have h₀ := G₂_mem x 0
    have h₁ := G₂_mem x 1
    fin_cases i
    · have e : ((update x 0 a) 1 : G₂.actions 1) = x 1 := update_of_ne (by decide) _ _
      simp only [Fin.zero_eta, Fin.isValue, update_self, e]
      change (1 - (x 1 : ℝ)) * (a : ℝ) < (1 - (x 1 : ℝ)) * x 0 ↔ _
      rw [harm_lt_iff (by linarith) (by linarith) (by linarith)]
      constructor <;> intro h <;> linarith
    · have e : ((update x 1 a) 0 : G₂.actions 0) = x 0 := update_of_ne (by decide) _ _
      simp only [Fin.mk_one, Fin.isValue, update_self, e]
      change (1 - (x 0 : ℝ)) * (a : ℝ) < (1 - (x 0 : ℝ)) * x 1 ↔ _
      rw [harm_comm, harm_comm (1 - (x 0 : ℝ)),
        harm_lt_iff (by linarith) (by linarith) (by linarith)]
      constructor <;> intro h <;> linarith
  continuous_potential := by
    have hc (i : Fin 2) : Continuous fun x : G₂.Profile => (1 - (x i : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp (continuous_apply i))
    exact continuous_const.sub (continuousOn_harm.comp_continuous ((hc 0).prodMk (hc 1))
      fun x => ⟨by linarith [(G₂_mem x 0).2], by linarith [(G₂_mem x 1).2]⟩)

/-- The potential is convex on `X`. -/
theorem G₂_convex : ConvexOn ℝ {q | ∀ i, q i ∈ G₂.actions i} G₂.potential := by
  refine ⟨?_, ?_⟩
  · have : {q : Fin 2 → ℝ | ∀ i, q i ∈ G₂.actions i} = univ.pi fun _ => Icc (0 : ℝ) 1 := by
      ext q; simp only [G₂, mem_ofPred_eq, mem_univ_pi]
    rw [this]
    exact convex_pi fun _ _ => convex_Icc 0 1
  · intro q hq q' hq' α β hα hβ hαβ
    have h₀ : 0 ≤ q 0 ∧ q 0 ≤ 1 := hq 0
    have h₁ : 0 ≤ q 1 ∧ q 1 ≤ 1 := hq 1
    have h₀' : 0 ≤ q' 0 ∧ q' 0 ≤ 1 := hq' 0
    have h₁' : 0 ≤ q' 1 ∧ q' 1 ≤ 1 := hq' 1
    simp only [G₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e (i : Fin 2) : 1 - (α * q i + β * q' i) = α * (1 - q i) + β * (1 - q' i) := by
      linear_combination (-1 : ℝ) * hαβ
    rw [e, e]
    have p₀ := mul_nonneg hα (sub_nonneg.mpr h₀.2)
    have p₁ := mul_nonneg hα (sub_nonneg.mpr h₁.2)
    have p₀' := mul_nonneg hβ (sub_nonneg.mpr h₀'.2)
    have p₁' := mul_nonneg hβ (sub_nonneg.mpr h₁'.2)
    obtain ⟨t, ht⟩ := exists_harm_eq (add_nonneg p₀ p₀') (add_nonneg p₁ p₁')
    have k₁ := mul_le_mul_of_nonneg_left
      (harm_le t (sub_nonneg.mpr h₀.2) (sub_nonneg.mpr h₁.2)) hα
    have k₂ := mul_le_mul_of_nonneg_left
      (harm_le t (sub_nonneg.mpr h₀'.2) (sub_nonneg.mpr h₁'.2)) hβ
    rw [ht]
    nlinarith

/-- The partial derivatives `1 - x₂` and `1 - x₁`. -/
def grad₂ (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := 1 - x (i + 1)

/-- The game satisfies Assumption 2 with every positive constant, for example `1`. -/
theorem G₂_assumption2 {c : ℝ} (hc : 0 < c) : G₂.Assumption2 grad₂ fun _ => c where
  hasGradient i x := by
    have e : (fun a => G₂.cost (update (G₂.val x) i a) i) =
        fun a => (1 - (x (i + 1) : ℝ)) * a := by
      funext a
      simp [G₂]
    rw [e]
    have h := ((hasDerivAt_id ((x i : ℝ))).const_mul (1 - (x (i + 1) : ℝ))).hasFDerivAt
    refine (h.congr_fderiv ?_).hasFDerivWithinAt
    ext
    simp [grad₂]
  convex i x := by
    have e : (fun a => G₂.cost (update (G₂.val x) i a) i) =
        fun a => (1 - (x (i + 1) : ℝ)) • a := by
      funext a
      simp [G₂]
    rw [e]
    exact (convexOn_id (convex_Icc 0 1)).smul (by linarith [(G₂_mem x (i + 1)).2])
  lipschitz i x a b := by
    have : ∀ a : G₂.actions i, grad₂ i (G₂.val (update x i a)) = 1 - x (i + 1) := by
      intro a
      simp only [grad₂, G₂_val_next]
    rw [this, this, sub_self, norm_zero]
    positivity
  L_pos _ := hc
  continuous_cost i := (continuous_const.sub (continuous_subtype_val.comp
    (continuous_apply (i + 1)))).mul (continuous_subtype_val.comp (continuous_apply i))
  continuous_grad i := continuous_const.sub (continuous_subtype_val.comp
    (continuous_apply (i + 1)))

/-- The profile `(c, c)`. -/
def diag (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : G₂.Profile := fun _ => ⟨c, hc⟩

/-- `(1, 1)`, a Nash equilibrium that does not minimize the potential. -/
def one : G₂.Profile := diag 1 (by norm_num)

/-- `(0, 0)`, the minimizer of the potential. -/
def zero : G₂.Profile := diag 0 (by norm_num)

/-- The pure Nash equilibria are `(0, 0)` and `(1, 1)`. -/
theorem G₂_nashSet : G₂.nashSet = {zero, one} := by
  ext x
  have key : x ∈ G₂.nashSet ↔ ∀ i (a : G₂.actions i),
      (1 - (x (i + 1) : ℝ)) * x i ≤ (1 - (x (i + 1) : ℝ)) * a := by
    rw [mem_nashSet]
    exact forall₂_congr fun i a => by rw [G₂_J_update, G₂_J]
  rw [key, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    have h₀ := G₂_mem x 0
    have h₁ := G₂_mem x 1
    have k₀ : (1 - (x 1 : ℝ)) * x 0 ≤ (1 - (x 1 : ℝ)) * 0 := h 0 ⟨0, by norm_num [G₂]⟩
    have k₁ : (1 - (x 0 : ℝ)) * x 1 ≤ (1 - (x 0 : ℝ)) * 0 := h 1 ⟨0, by norm_num [G₂]⟩
    rw [mul_zero] at k₀ k₁
    rcases h₁.2.eq_or_lt with e | hlt
    · right
      have e₀ : (x 0 : ℝ) = 1 := by rw [e] at k₁; linarith
      funext i
      fin_cases i
      · exact Subtype.ext e₀
      · exact Subtype.ext e
    · left
      have e₀ : (x 0 : ℝ) = 0 := by nlinarith
      have e₁ : (x 1 : ℝ) = 0 := by rw [e₀] at k₁; linarith
      funext i
      fin_cases i
      · exact Subtype.ext e₀
      · exact Subtype.ext e₁
  · rintro (rfl | rfl) i a
    · have : 0 ≤ (a : ℝ) := a.2.1
      simpa [zero, diag] using this
    · simp [one, diag]

/-- `M` steps of Algorithm 1 move player `i` by at most `M |∇_i J_i| / c`. -/
theorem gd_dist_le {c : ℝ} (i : Fin 2) (x : G₂.Profile) {γ : ℕ → ℝ}
    (hγ : ∀ m, γ m ∈ Ioc 0 c⁻¹) (m : ℕ) :
    dist (gd G₂_assumption1 grad₂ i x γ m) (x i) ≤ m * (c⁻¹ * (1 - x (i + 1))) := by
  have hg : 0 ≤ 1 - (x (i + 1) : ℝ) := by linarith [(G₂_mem x (i + 1)).2]
  induction m with
  | zero => simp [gd]
  | succ m ih =>
    set z := gd G₂_assumption1 grad₂ i x γ m
    have h₁ : dist (pgStep G₂_assumption1 grad₂ i (update x i z) (γ m)) z ≤
        c⁻¹ * (1 - x (i + 1)) := by
      have hz : z = MathlibExtras.metricProjection (G₂_assumption1.nonempty i)
          (G₂_assumption1.isCompact i).isComplete (G₂_assumption1.convex i) z :=
        (Subtype.ext (MathlibExtras.metricProjection_of_mem _ _ _ z.2)).symm
      have h₂ := (MathlibExtras.lipschitzWith_metricProjection (G₂_assumption1.nonempty i)
        (G₂_assumption1.isCompact i).isComplete (G₂_assumption1.convex i)).dist_le_mul
        ((update x i z i : ℝ) - γ m • grad₂ i (G₂.val (update x i z))) z
      rw [← hz] at h₂
      refine h₂.trans ?_
      have e : grad₂ i (G₂.val (update x i z)) = 1 - x (i + 1) := by
        simp only [grad₂, G₂_val_next]
      rw [e, update_self, NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        smul_eq_mul, abs_mul, abs_of_pos (hγ m).1, abs_of_nonneg hg]
      exact mul_le_mul_of_nonneg_right (hγ m).2 hg
    calc dist (gd G₂_assumption1 grad₂ i x γ (m + 1)) (x i)
        ≤ dist (gd G₂_assumption1 grad₂ i x γ (m + 1)) z + dist z (x i) := dist_triangle _ _ _
      _ ≤ c⁻¹ * (1 - x (i + 1)) + m * (c⁻¹ * (1 - x (i + 1))) := add_le_add h₁ ih
      _ = _ := by push_cast; ring

theorem coord_dist_le (x y : G₂.Profile) (i : Fin 2) : |(x i : ℝ) - y i| ≤ dist x y := by
  rw [← Real.dist_eq, ← Subtype.dist_eq]
  exact dist_le_pi_dist x y i

/-- **Theorem 2 fails as printed.** The game `G₂` satisfies Assumptions 1 and 2 and its
potential is convex, but the set of pure Nash equilibria is not uniformly globally
asymptotically stable for DAPD, for any number `M` of gradient steps and any `p`: runs that
start arbitrarily close to the equilibrium `(1, 1)` move away from it, to `(0, 0)`. -/
theorem theorem2_fails {M : ℕ} (hM : 0 < M) (p : ℕ) :
    G₂.Assumption1 ∧ G₂.Assumption2 grad₂ (fun _ => 1) ∧
    ConvexOn ℝ {q | ∀ i, q i ∈ G₂.actions i} G₂.potential ∧
    ¬ IsUGAS G₂.nashSet {x | ∃ s, G₂.IsRun (IsGDOutput G₂_assumption1 grad₂ (fun _ => 1) M) 0 p s ∧
      x = fun k => (s k).act} := by
  have h := G₂_assumption1
  have h2 := G₂_assumption2 one_pos
  refine ⟨h, h2, G₂_convex, fun hU => ?_⟩
  have hstab := hU.1
  have := h.compactSpace
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set ε : ℝ := 1 / (4 * (M + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεM : ε * (M + 1) = 1 / 4 := by rw [hεdef]; field_simp
  have hε8 : ε ≤ 1 / 4 := by nlinarith
  obtain ⟨δ, hδ, H⟩ := hstab ε hε
  -- start at `(1 - η, 1 - η)`
  obtain ⟨η, hη, hηδ, hηε⟩ : ∃ η > (0 : ℝ), η < δ ∧ η < ε :=
    ⟨min δ ε / 2, by positivity, by linarith [min_le_left δ ε, lt_min hδ hε],
      by linarith [min_le_right δ ε, lt_min hδ hε]⟩
  let x₀ : G₂.Profile := diag (1 - η) ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hs0⟩ := exists_isRun (R := IsGDOutput h grad₂ (fun _ => 1) M)
    (exists_isGDOutput h h2 M) 0 p x₀
  have h1N : one ∈ G₂.nashSet := by rw [G₂_nashSet]; simp
  have hd0 : dist x₀ one ≤ η := by
    refine (dist_pi_le_iff hη.le).mpr fun i => ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    simp [x₀, one, diag, abs_of_pos hη]
  have hclose : ∀ k, Metric.infDist (s k).act G₂.nashSet < ε := fun k =>
    H _ ⟨s, hs, rfl⟩ 0 (by simp only [hs0]; exact
      ((Metric.infDist_le_dist_of_mem h1N).trans hd0).trans_lt hηδ) k (Nat.zero_le k)
  -- one iteration is too short to jump from one equilibrium to the other
  have hnear : ∀ k, dist (s k).act one < ε := by
    intro k
    induction k with
    | zero => rw [hs0]; exact hd0.trans_lt hηε
    | succ k ih =>
      obtain ⟨z, hz, hdz⟩ := (Metric.infDist_lt_iff ⟨one, h1N⟩).mp (hclose (k + 1))
      rw [G₂_nashSet] at hz
      rcases hz with rfl | rfl
      · exfalso
        have hk (i : Fin 2) := abs_lt.mp ((coord_dist_le (s k).act one i).trans_lt ih)
        have hk' := abs_lt.mp ((coord_dist_le (s (k + 1)).act zero 0).trans_lt hdz)
        simp only [one, zero, diag] at hk hk'
        have hmove : dist ((s (k + 1)).act 0) ((s k).act 0) ≤ M * ε := by
          by_cases hu : (0 : Fin 2) ∈ G₂.updating p k (s k)
          · obtain ⟨γ, hγ, -, e⟩ := hs.act_update k 0 hu
            rw [e]
            refine (gd_dist_le 0 _ hγ M).trans ?_
            rw [inv_one, one_mul]
            exact mul_le_mul_of_nonneg_left (by linarith [(hk (0 + 1)).1]) hM'.le
          · rw [hs.act_stay k 0 hu, dist_self]; positivity
        rw [Subtype.dist_eq, Real.dist_eq] at hmove
        have := (abs_le.mp hmove).1
        have := (hk 0).1
        have := hk'.2
        nlinarith
      · exact hdz
  -- but the potential cannot increase back to its value at `(1, 1)`
  obtain ⟨Θ, hΘ⟩ := hs.isDescentRun h h2 hM
  have hφ : ∀ k, G₂.φ (s k).act ≤ G₂.φ x₀ := fun k => by
    have := hΘ.antitone h (isResidual_gd h h2 hM) (Nat.zero_le k)
    simpa only [hs0] using this
  have hK : IsCompact {y : G₂.Profile | G₂.φ y ≤ G₂.φ x₀ ∧ dist y one ≤ ε} :=
    ((isClosed_le h.continuous_potential continuous_const).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)).isCompact
  obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ := hK.exists_mapClusterPt_of_frequently (l := atTop)
    (f := fun k => (s k).act) (Frequently.of_forall fun k => ⟨hφ k, (hnear k).le⟩)
  have hzN := theorem1_clusterPt h h2 hM hs hz
  rw [G₂_nashSet] at hzN
  rcases hzN with rfl | rfl
  · have := coord_dist_le zero one 0
    simp only [zero, one, diag] at this hz₂
    norm_num at this
    linarith
  · have e₁ : G₂.φ one = 1 := by simp [G₂_φ, one, diag, harm]
    have e₂ : G₂.φ x₀ = 1 - η / 2 := by
      simp only [G₂_φ, x₀, diag, harm, sub_sub_cancel]
      field_simp
      ring
    rw [e₁, e₂] at hz₁
    linarith

/-- **The boundary clause of Lemma 2.** At `x = (1, 0)` the action of player 1 lies on the
boundary of `X₁ = [0, 1]`, but every projected gradient step moves it, and the player is not at
a best response. The correct condition is `pgStep_eq_iff`: no feasible direction is a descent
direction. -/
theorem lemma2_boundary :
    ∃ x : G₂.Profile, (x 0 : ℝ) ∈ frontier (G₂.actions 0) ∧ ¬ G₂.IsBest 0 x (x 0) ∧
      ∀ γ > (0 : ℝ), pgStep G₂_assumption1 grad₂ 0 x γ ≠ x 0 := by
  let x : G₂.Profile := fun i => if i = 0 then ⟨1, by norm_num [G₂]⟩ else ⟨0, by norm_num [G₂]⟩
  have hx : ∀ γ > (0 : ℝ), pgStep G₂_assumption1 grad₂ 0 x γ ≠ x 0 := by
    intro γ hγ e
    have := (pgStep_eq_iff _ _ _ hγ).mp e 0 (by norm_num [G₂])
    norm_num [grad₂, x, val] at this
  refine ⟨x, ?_, fun hb => ?_, hx⟩
  · change (1 : ℝ) ∈ frontier (Icc (0 : ℝ) 1)
    rw [frontier_Icc zero_le_one]
    simp
  · exact hx 1 one_pos
      ((pgStep_eq_iff_isBest _ (G₂_assumption2 one_pos) 0 x one_pos).mpr hb)

/-- **Tolerance.** For every `τ > 0` there is an admissible Lipschitz constant for which DAPD
(one gradient step, RR) started at `(1/2, 1/2)` stops after two iterations at a profile that is
not an equilibrium. So Theorem 1 needs `τ = 0`. -/
theorem theorem1_fails_with_tolerance {τ : ℝ} (hτ : 0 < τ) :
    ∃ c > (0 : ℝ), G₂.Assumption2 grad₂ (fun _ => c) ∧
      ∃ s, G₂.IsRun (IsGDOutput G₂_assumption1 grad₂ (fun _ => c) 1) τ 0 s ∧
        ¬ Tendsto (fun k => Metric.infDist (s k).act G₂.nashSet) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcτ, hc8⟩ : ∃ c > (0 : ℝ), c⁻¹ < τ ∧ c⁻¹ ≤ 1 / 8 := by
    refine ⟨(min (τ / 2) (1 / 8))⁻¹, by positivity, ?_, ?_⟩ <;> rw [inv_inv]
    · linarith [min_le_left (τ / 2) (1 / 8 : ℝ)]
    · exact min_le_right _ _
  have h2 := G₂_assumption2 hc
  refine ⟨c, hc, h2, ?_⟩
  obtain ⟨s, hs, hs0⟩ := exists_isRun (R := IsGDOutput G₂_assumption1 grad₂ (fun _ => c) 1)
    (exists_isGDOutput _ h2 1) τ 0 (diag (1 / 2) (by norm_num))
  refine ⟨s, hs, fun hlim => ?_⟩
  have hmove (k : ℕ) (i : Fin 2) (hi : i ∈ G₂.updating 0 k (s k)) :
      dist ((s (k + 1)).act i) ((s k).act i) ≤ c⁻¹ := by
    obtain ⟨γ, hγ, -, e⟩ := hs.act_update k i hi
    rw [e]
    refine (gd_dist_le i _ hγ 1).trans ?_
    rw [Nat.cast_one, one_mul]
    exact mul_le_of_le_one_right (inv_pos.mpr hc).le
      (by linarith [(G₂_mem (s k).act (i + 1)).1])
  have hflag (k : ℕ) (i : Fin 2) (hi : i ∈ G₂.updating 0 k (s k)) : ¬ (s (k + 1)).flag i :=
    fun hf => (hs.flag_update k i hi).mp hf ((hmove k i hi).trans_lt hcτ)
  have hsched (k : ℕ) (i : Fin 2) (hi : i ∈ G₂.updating 0 k (s k)) : (i : ℕ) = k % 2 := by
    simpa [scheduled] using hi.1
  have hmono (k : ℕ) (i : Fin 2) (hf : (s (k + 1)).flag i) : (s k).flag i := by
    by_cases hi : i ∈ G₂.updating 0 k (s k)
    · exact absurd hf (hflag k i hi)
    · exact (hs.flag_stay k i hi).mp hf
  -- after iteration `0` the flag of player 1 is down, after iteration `1` that of player 2
  have hsch0 : (0 : Fin 2) ∈ G₂.updating 0 0 (s 0) :=
    ⟨by simp [scheduled], 0, Or.inl rfl, hs.flag_zero 0⟩
  have f10 : ¬ (s 1).flag 0 := hflag 0 0 hsch0
  have f2 : ∀ i, ¬ (s 2).flag i := by
    intro i
    fin_cases i
    · exact fun hf => f10 (hmono 1 0 hf)
    · intro hf
      have hf1 : (s 1).flag 1 := hmono 1 1 hf
      exact hflag 1 1 ⟨by simp [scheduled], 1, Or.inl rfl, hf1⟩ hf
  have fk : ∀ k ≥ 2, (∀ i, ¬ (s k).flag i) ∧ (s k).act = (s 2).act := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨f2, rfl⟩
    | succ k _ ih =>
      refine ⟨fun i hf => ih.1 i (hmono k i hf), ?_⟩
      rw [← ih.2]
      exact funext fun i => hs.act_stay k i fun ⟨_, j, _, hj⟩ => ih.1 j hj
  -- the first coordinate has moved once, by at most `1/8`
  have h20 : dist ((s 2).act 0) ((s 0).act 0) ≤ 1 / 8 := by
    have e : (s 2).act 0 = (s 1).act 0 := hs.act_stay 1 0 fun hi => by
      have := hsched 1 0 hi
      simp at this
    rw [e]
    exact (hmove 0 0 hsch0).trans hc8
  rw [hs0, Subtype.dist_eq, Real.dist_eq] at h20
  have hb := abs_le.mp h20
  simp only [diag] at hb
  have hconst : Metric.infDist (s 2).act G₂.nashSet = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [(fk k hk).2]
  rw [← (isClosed_nashSet h2.continuous_cost).mem_iff_infDist_zero
    G₂_assumption1.nashSet_nonempty, G₂_nashSet] at hconst
  rcases hconst with e | e
  · rw [e] at hb
    simp only [zero, diag] at hb
    linarith [hb.1]
  · rw [e] at hb
    simp only [one, diag] at hb
    linarith [hb.2]

/-- Theorem 3 applies to `G₂`, with the ternary partition of `[0, 1]`, and runs exist. This
shows that the hypotheses of Theorem 3 can hold together. -/
theorem theorem3_applies {ε : ℝ} (hε : 0 < ε) (p : ℕ) (x₀ : G₂.Profile) :
    ∃ M s, G₂.IsRun (G₂.IsSOOUpdate (fun _ => Interval.ternary) M) 0 p s ∧ (s 0).act = x₀ ∧
      ∃ K, G₂.IsEpsNash ε (s K).act ∧ ∀ k ≥ K, (s k).act = (s K).act := by
  obtain ⟨M, hM⟩ := theorem3 G₂_assumption1 (G₂_assumption2 one_pos).continuous_cost le_rfl
    (fun _ => Interval.ternary) (fun _ => Interval.ternary_diam) hε
  obtain ⟨s, hs, hs0⟩ := exists_isRun
    (R := G₂.IsSOOUpdate (fun _ => Interval.ternary) M) (exists_isSOOUpdate _ M) 0 p x₀
  exact ⟨M, s, hs, hs0, hM M le_rfl p s hs⟩

/-! ### Ties in SOO -/

/-- The multi-affine function of the tie example. In the coordinates `sᵢ = (3xᵢ - 1/2) / 2`,
which are `0` at `xᵢ = 1/6` and `1` at `xᵢ = 5/6`, it equals `3` at six vertices of the cube
and `2` at the vertices `(0, 1, 0)` and `(1, 0, 1)`. -/
noncomputable def cube (s : Fin 3 → ℝ) : ℝ :=
  3 - (1 - s 0) * s 1 * (1 - s 2) - s 0 * (1 - s 1) * s 2

/-- The affine change of coordinates. -/
noncomputable def coord (t : ℝ) : ℝ := (3 * t - 1 / 2) / 2

/-- Three players who are all neighbours, with actions in `[0, 1]` and the same cost. -/
noncomputable def G₃ : GraphGame (Fin 3) fun _ => ℝ where
  graph := ⊤
  actions _ := Icc 0 1
  cost x _ := cube fun i => coord (x i)
  potential x := cube fun i => coord (x i)

theorem G₃_continuous_φ : Continuous G₃.φ := by
  have hc (i : Fin 3) : Continuous fun x : G₃.Profile => coord (x i) := by
    unfold coord
    exact ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const).div_const _
  change Continuous fun x : G₃.Profile => cube fun i => coord (x i)
  unfold cube
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  fun_prop

/-- The game satisfies Assumption 1. -/
theorem G₃_assumption1 : G₃.Assumption1 where
  nonempty _ := ⟨0, by norm_num [G₃]⟩
  isCompact _ := isCompact_Icc
  convex _ := convex_Icc 0 1
  local_cost i x y h := by
    have : x = y := funext fun j => h j (by
      rcases eq_or_ne j i with e | e
      · exact Or.inl e
      · exact Or.inr e.symm)
    rw [this]
  ordinal _ _ _ := Iff.rfl
  continuous_potential := G₃_continuous_φ

/-- The two action values `1/6` and `5/6`, the centres of two children of the root. -/
noncomputable def act₃ (b : Prop) [Decidable b] : Icc (0 : ℝ) 1 :=
  if b then Interval.ternary.center [2] else Interval.ternary.center [0]

theorem coord_act₃ (b : Prop) [Decidable b] : coord (act₃ b) = if b then 1 else 0 := by
  unfold act₃
  split_ifs <;> norm_num [Interval.ternary, Interval.ctr, coord]

/-- The cyclic run: player `i` is at the upper value while `i < k mod 6 ≤ i + 3`. -/
noncomputable def cyc (k : ℕ) : G₃.Profile :=
  fun i => act₃ ((i : ℕ) < k % 6 ∧ k % 6 ≤ i + 3)

theorem G₃_J (i : Fin 3) (x : G₃.Profile) : G₃.J i x = cube fun j => coord (x j) := rfl

theorem G₃_J_update (x : G₃.Profile) (i j : Fin 3) (a : G₃.actions i) :
    G₃.J j (update x i a) = cube fun l => if l = i then coord a else coord (x l) := by
  rw [G₃_J]
  congr 1
  funext l
  split_ifs with h
  · subst h; rw [update_self]
  · rw [update_of_ne h]

theorem mod_six (k : ℕ) : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨
    k % 6 = 5 := by lia

/-- The updating player is indifferent between all actions. -/
theorem cyc_tie (k : ℕ) (i : Fin 3) (hi : (i : ℕ) = k % 3) (a : G₃.actions i) :
    G₃.J i (update (cyc k) i a) = 3 := by
  rw [G₃_J_update]
  have hi' : (i : ℕ) = k % 6 % 3 := by lia
  rcases mod_six k with h | h | h | h | h | h
  all_goals
    rw [h] at hi'
    norm_num at hi'
    fin_cases i <;> simp at hi'
    simp [cube, cyc, h, coord_act₃]

/-- The next player to move can always gain `1`. -/
theorem cyc_gain (k : ℕ) : ∃ i, ∃ a : G₃.actions i,
    G₃.J i (cyc k) = 3 ∧ G₃.J i (update (cyc k) i a) = 2 := by
  rcases mod_six k with h | h | h | h | h | h
  · refine ⟨1, act₃ True, ?_, ?_⟩
    · rw [G₃_J]; norm_num [cube, cyc, h, coord_act₃]
    · refine (G₃_J_update (cyc k) 1 1 (act₃ True)).trans ?_
      norm_num [cube, cyc, h, coord_act₃]
  · refine ⟨2, act₃ True, ?_, ?_⟩
    · rw [G₃_J]; norm_num [cube, cyc, h, coord_act₃]
    · refine (G₃_J_update (cyc k) 2 2 (act₃ True)).trans ?_
      norm_num [cube, cyc, h, coord_act₃]
  · refine ⟨0, act₃ False, ?_, ?_⟩
    · rw [G₃_J]; norm_num [cube, cyc, h, coord_act₃]
    · refine (G₃_J_update (cyc k) 0 0 (act₃ False)).trans ?_
      norm_num [cube, cyc, h, coord_act₃]
  · refine ⟨1, act₃ False, ?_, ?_⟩
    · rw [G₃_J]; norm_num [cube, cyc, h, coord_act₃]
    · refine (G₃_J_update (cyc k) 1 1 (act₃ False)).trans ?_
      norm_num [cube, cyc, h, coord_act₃]
  · refine ⟨2, act₃ False, ?_, ?_⟩
    · rw [G₃_J]; norm_num [cube, cyc, h, coord_act₃]
    · refine (G₃_J_update (cyc k) 2 2 (act₃ False)).trans ?_
      norm_num [cube, cyc, h, coord_act₃]
  · refine ⟨0, act₃ True, ?_, ?_⟩
    · rw [G₃_J]; norm_num [cube, cyc, h, coord_act₃]
    · refine (G₃_J_update (cyc k) 0 0 (act₃ True)).trans ?_
      norm_num [cube, cyc, h, coord_act₃]

theorem cyc_stay (k : ℕ) (i : Fin 3) (hi : (i : ℕ) ≠ k % 3) : cyc (k + 1) i = cyc k i := by
  have h3 := i.2
  have : ((i : ℕ) < (k + 1) % 6 ∧ (k + 1) % 6 ≤ i + 3) ↔ ((i : ℕ) < k % 6 ∧ k % 6 ≤ i + 3) := by
    lia
  unfold cyc act₃
  exact if_congr this rfl rfl

/-- **Theorem 3 fails with arbitrary ties.** Let SOO return an arbitrary sample of lowest cost,
as in line 16 of Algorithm 2. For every budget `M ≥ 1` the game `G₃`, which satisfies
Assumption 1 and has continuous costs, has a run of DAPD with RR in which no profile is an
`ε`-Nash equilibrium for any `ε < 1`. The run cycles through six profiles. -/
theorem theorem3_fails_with_ties {M : ℕ} (hM : 0 < M) :
    G₃.Assumption1 ∧ (∀ i, Continuous (G₃.J i)) ∧
    ∃ s, G₃.IsRun (fun i x a => SOO.IsOutput Interval.ternary
        (fun b : G₃.actions i => G₃.J i (update x i b)) (x i) M a) 0 0 s ∧
      ∀ k, ∀ ε < (1 : ℝ), ¬ G₃.IsEpsNash ε (s k).act := by
  refine ⟨G₃_assumption1, fun _ => G₃_continuous_φ, fun k =>
    ⟨cyc k, fun i => if k ≤ i then ⊤ else 0, fun _ => True⟩, ?_, ?_⟩
  · have hupd (k : ℕ) (s : State G₃) (i : Fin 3) (hi : i ∈ G₃.updating 0 k s) :
        (i : ℕ) = k % 3 := by simpa [scheduled] using hi.1
    have hstay (k : ℕ) (b : Fin 3 → WithTop ℝ) (i : Fin 3)
        (hi : i ∉ G₃.updating 0 k ⟨cyc k, b, fun _ => True⟩) : (i : ℕ) ≠ k % 3 :=
      fun e => hi ⟨by simpa [scheduled] using e, i, Or.inl rfl, trivial⟩
    constructor
    · simp
    · simp
    · intro k i hi
      have hi' := hupd k _ i hi
      have hroot := SOO.nil_mem_tree ((fun b : G₃.actions i => G₃.J i (update (cyc k) i b)) ∘
        SOO.sample Interval.ternary (cyc k i)) M le_rfl hM
      refine ⟨?_, fun q _ => ?_⟩
      · by_cases hb : (i : ℕ) < (k + 1) % 6 ∧ (k + 1) % 6 ≤ i + 3
        · exact ⟨[2], SOO.cons_mem_nodes.mpr hroot, by simp [cyc, act₃, hb, SOO.sample]⟩
        · exact ⟨[0], SOO.cons_mem_nodes.mpr hroot, by simp [cyc, act₃, hb, SOO.sample]⟩
      · exact ((cyc_tie k i hi' _).trans (cyc_tie k i hi' _).symm).le
    · intro k i _
      simp [dist_nonneg]
    · intro k i hi
      have hi' := hupd k _ i hi
      have h₁ := cyc_tie k i hi' (cyc k i)
      rw [update_eq_self] at h₁
      have h₂ : ¬ k + 1 ≤ i := by have := Nat.mod_le k 3; lia
      simp only [h₁, cyc_tie k i hi', sub_self, h₂, ite_false, WithTop.coe_zero]
    · intro k i hi
      exact cyc_stay k i (hstay k _ i hi)
    · intro k i _
      rfl
    · intro k i hi
      have hi' := hstay k _ i hi
      have h3 := i.2
      have : k + 1 ≤ (i : ℕ) ↔ k ≤ i := by lia
      simp only [this]
  · intro k ε hε hnash
    obtain ⟨i, a, h₁, h₂⟩ := cyc_gain k
    have := isEpsNash_iff.mp hnash i a
    simp only [h₁, h₂] at this
    linarith

end DAPD.Counterexamples
