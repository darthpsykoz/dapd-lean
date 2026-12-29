import DAPD.Algorithm

/-!
# The formation control game of Section 5.2

Agents with positions in a common compact convex set `K` of a real inner product space (the
paper takes `K = [-1, 1]²`) minimize the costs (14). We prove the exact potential identity (16)
for the function (15), verify Assumptions 1 and 2, and apply Theorems 1 and 2.
-/

open GameTheoryLib Filter Topology Function Set
open scoped RealInnerProductSpace

namespace DAPD.Formation

open GraphGame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The function `exp ‖u‖² - 1` that measures all deviations in (14). -/
noncomputable def pen (u : F) : ℝ := Real.exp (‖u‖ ^ 2) - 1

/-- Its gradient `2 exp(‖u‖²) u`. -/
noncomputable def penGrad (u : F) : F := (2 * Real.exp (‖u‖ ^ 2)) • u

omit [InnerProductSpace ℝ F] in
theorem pen_neg (u : F) : pen (-u) = pen u := by simp [pen]

theorem hasFDerivAt_pen (u : F) : HasFDerivAt pen (innerSL ℝ (penGrad u)) u := by
  have h := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.exp).sub_const 1
  refine h.congr_fderiv ?_
  ext v
  simp [penGrad]
  ring

theorem convexOn_pen : ConvexOn ℝ univ (pen : F → ℝ) := by
  have h₁ : ConvexOn ℝ univ fun u : F => ‖u‖ ^ 2 :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have h₂ := Real.exp_le_exp.mpr (h₁.2 (mem_univ u) (mem_univ v) ha hb hab)
  have h₃ := convexOn_exp.2 (mem_univ (‖u‖ ^ 2)) (mem_univ (‖v‖ ^ 2)) ha hb hab
  simp only [smul_eq_mul, pen] at h₂ h₃ ⊢
  nlinarith

theorem continuous_penGrad : Continuous (penGrad : F → F) := by unfold penGrad; fun_prop

omit [InnerProductSpace ℝ F] in
theorem continuous_pen : Continuous (pen : F → ℝ) := by unfold pen; fun_prop

/-- `penGrad` is Lipschitz on bounded sets. -/
theorem penGrad_lipschitz {B : ℝ} {u v : F} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖penGrad u - penGrad v‖ ≤ 2 * Real.exp (B ^ 2) * (1 + 2 * B ^ 2) * ‖u - v‖ := by
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  have e : penGrad u - penGrad v = (2 * Real.exp (‖u‖ ^ 2)) • (u - v) +
      (2 * (Real.exp (‖u‖ ^ 2) - Real.exp (‖v‖ ^ 2))) • v := by
    simp only [penGrad]
    module
  have hu2 : ‖u‖ ^ 2 ≤ B ^ 2 := by gcongr
  have hv2 : ‖v‖ ^ 2 ≤ B ^ 2 := by gcongr
  have hexp : |Real.exp (‖u‖ ^ 2) - Real.exp (‖v‖ ^ 2)| ≤
      Real.exp (B ^ 2) * |‖u‖ ^ 2 - ‖v‖ ^ 2| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Iic (B ^ 2))
      (C := Real.exp (B ^ 2)) (fun _ _ => Real.differentiableAt_exp)
      (fun t ht => by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ht) (convex_Iic _) hv2 hu2
    simpa [Real.norm_eq_abs] using this
  have hsq : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * B * ‖u - v‖ := by
    have h₁ : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) := by ring
    rw [h₁, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le u v) (abs_nonneg _) (by linarith)
  have hE := Real.exp_pos (B ^ 2)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_mul, abs_of_pos two_pos]
  have t₁ : 2 * Real.exp (‖u‖ ^ 2) * ‖u - v‖ ≤ 2 * Real.exp (B ^ 2) * ‖u - v‖ := by gcongr
  have t₂ : 2 * |Real.exp (‖u‖ ^ 2) - Real.exp (‖v‖ ^ 2)| * ‖v‖ ≤
      2 * (Real.exp (B ^ 2) * (2 * B * ‖u - v‖)) * B := by
    gcongr
    exact hexp.trans (by gcongr)
  calc _ ≤ _ := add_le_add t₁ t₂
    _ = _ := by ring

attribute [local irreducible] pen penGrad

variable {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] (K : Set F)
  (w : Fin n → ℝ) (s : Fin n → F) (d : Fin n → Fin n → F)

/-- The formation control game: cost (14) and potential (15), with effort weights `w` (called
`r` in the paper), initial positions `s` and desired displacements `d`. -/
noncomputable def game : GraphGame (Fin n) fun _ => F where
  graph := graph
  actions _ := K
  cost x i := w i * pen (x i - s i) + ∑ j ∈ graph.neighborFinset i, pen (x i - x j - d i j)
  potential x := ∑ i, (w i * pen (x i - s i) +
    1 / 2 * ∑ j ∈ graph.neighborFinset i, pen (x i - x j - d i j))

/-- The partial gradient of the cost. -/
noncomputable def grad (i : Fin n) (x : Fin n → F) : F :=
  w i • penGrad (x i - s i) + ∑ j ∈ graph.neighborFinset i, penGrad (x i - x j - d i j)

variable {graph K w s d}

omit [InnerProductSpace ℝ F] in
theorem cost_def (x : Fin n → F) (i : Fin n) : (game graph K w s d).cost x i =
    w i * pen (x i - s i) + ∑ j ∈ graph.neighborFinset i, pen (x i - x j - d i j) := rfl

omit [InnerProductSpace ℝ F] in
theorem potential_def (x : Fin n → F) : (game graph K w s d).potential x =
    ∑ i, (w i * pen (x i - s i) +
      1 / 2 * ∑ j ∈ graph.neighborFinset i, pen (x i - x j - d i j)) := rfl

omit [InnerProductSpace ℝ F] in
theorem potential_eq : (game graph K w s d).potential = fun x =>
    ∑ i, (w i * pen (x i - s i) +
      1 / 2 * ∑ j ∈ graph.neighborFinset i, pen (x i - x j - d i j)) := rfl

omit [InnerProductSpace ℝ F] in
theorem J_def (x : (game graph K w s d).Profile) (i : Fin n) : (game graph K w s d).J i x =
    w i * pen ((x i : F) - s i) +
      ∑ j ∈ graph.neighborFinset i, pen ((x i : F) - x j - d i j) := rfl

theorem ne_of_mem_nbhd {i j : Fin n} (hj : j ∈ graph.neighborFinset i) : j ≠ i := by
  rintro rfl
  exact graph.loopless.irrefl j ((graph.mem_neighborFinset j j).mp hj)

omit [InnerProductSpace ℝ F] in
theorem cost_update (x : Fin n → F) (i : Fin n) (a : F) :
    (game graph K w s d).cost (update x i a) i =
      w i * pen (a - s i) + ∑ j ∈ graph.neighborFinset i, pen (a - x j - d i j) := by
  rw [cost_def, update_self]
  refine congrArg (w i * pen (a - s i) + ·) ?_
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_nbhd hj)]

theorem grad_update (x : Fin n → F) (i : Fin n) (a : F) :
    grad graph w s d i (update x i a) =
      w i • penGrad (a - s i) + ∑ j ∈ graph.neighborFinset i, penGrad (a - x j - d i j) := by
  rw [grad, update_self]
  refine congrArg (w i • penGrad (a - s i) + ·) ?_
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_nbhd hj)]

omit [InnerProductSpace ℝ F] in
/-- **Equation (16)**: `φ` is an exact potential when `d_ij = -d_ji`. -/
theorem exact_potential (hd : ∀ i j, d i j = -d j i) (x : Fin n → F) (i : Fin n) (a : F) :
    (game graph K w s d).potential (update x i a) - (game graph K w s d).potential x =
      (game graph K w s d).cost (update x i a) i - (game graph K w s d).cost x i := by
  -- write the interaction terms as a double sum over all pairs
  let t (y : Fin n → F) (k j : Fin n) : ℝ := if graph.Adj k j then pen (y k - y j - d k j) else 0
  have ht (y : Fin n → F) (k : Fin n) :
      ∑ j ∈ graph.neighborFinset k, pen (y k - y j - d k j) = ∑ j, t y k j := by
    simp only [t, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have hsymm (y : Fin n → F) (k j : Fin n) : t y k j = t y j k := by
    simp only [t, graph.adj_comm k j]
    split_ifs
    · rw [← pen_neg, hd k j]
      congr 1
      abel
    · rfl
  have hdiag (y : Fin n → F) (k : Fin n) : t y k k = 0 := by simp [t]
  set y := update x i a with hy
  have hoff : ∀ k ≠ i, ∀ j ≠ i, t y k j = t x k j := by
    intro k hk j hj
    simp only [t, hy, update_of_ne hk, update_of_ne hj]
  have hsplit (z : Fin n → F) : ∑ k, ∑ j, t z k j =
      2 * ∑ j, t z i j + ∑ k ∈ Finset.univ.erase i, ∑ j ∈ Finset.univ.erase i, t z k j := by
    have h₁ (k : Fin n) : ∑ j, t z k j = t z k i + ∑ j ∈ Finset.univ.erase i, t z k j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl fun k _ => h₁ k,
      Finset.sum_add_distrib]
    have h₂ : ∑ k ∈ Finset.univ.erase i, t z k i = ∑ j, t z i j := by
      rw [h₁ i, hdiag, zero_add]
      exact Finset.sum_congr rfl fun k _ => hsymm z k i
    rw [h₂]
    ring
  have hrest : ∑ k ∈ Finset.univ.erase i, ∑ j ∈ Finset.univ.erase i, t y k j =
      ∑ k ∈ Finset.univ.erase i, ∑ j ∈ Finset.univ.erase i, t x k j :=
    Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj =>
      hoff k (Finset.ne_of_mem_erase hk) j (Finset.ne_of_mem_erase hj)
  have hown (z : Fin n → F) : ∑ k, w k * pen (z k - s k) =
      w i * pen (z i - s i) + ∑ k ∈ Finset.univ.erase i, w k * pen (z k - s k) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hown' : ∑ k ∈ Finset.univ.erase i, w k * pen (y k - s k) =
      ∑ k ∈ Finset.univ.erase i, w k * pen (x k - s k) :=
    Finset.sum_congr rfl fun k hk => by rw [hy, update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [potential_def, cost_def, ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit y, hsplit x, hown y, hown x, hrest, hown']
  ring

omit [InnerProductSpace ℝ F] in
theorem continuous_potential : Continuous (game graph K w s d).potential := by
  have := continuous_pen (F := F)
  rw [potential_eq]
  fun_prop

/-- Assumption 1 holds for the formation control game. -/
theorem assumption1 (hne : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K)
    (hd : ∀ i j, d i j = -d j i) : (game graph K w s d).Assumption1 where
  nonempty _ := hne
  isCompact _ := hK
  convex _ := hc
  local_cost i x y h := by
    have hi := h i (Or.inl rfl)
    rw [J_def, J_def, hi]
    refine congrArg (w i * pen ((y i : F) - s i) + ·) ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (Or.inr ((graph.mem_neighborFinset i j).mp hj))]
  ordinal := by
    intro (x : (game graph K w s d).Profile) i (a : (game graph K w s d).actions i)
    change -(game graph K w s d).J i x < -(game graph K w s d).J i (update x i a) ↔
      -(game graph K w s d).φ x < -(game graph K w s d).φ (update x i a)
    have := exact_potential (graph := graph) (K := K) (w := w) (s := s) hd
      ((game graph K w s d).val x) i (a : F)
    simp only [J, φ, val_update]
    constructor <;> intro h <;> linarith
  continuous_potential := continuous_potential.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

/-- The potential is convex on the whole space when the weights are nonnegative. -/
theorem convex_potential (hw : ∀ i, 0 ≤ w i) (hc : Convex ℝ K) :
    ConvexOn ℝ {q | ∀ i, q i ∈ (game graph K w s d).actions i} (game graph K w s d).potential := by
  have hX : Convex ℝ {q : Fin n → F | ∀ i, q i ∈ (game graph K w s d).actions i} :=
    fun p hp q hq a b ha hb hab i => hc (hp i) (hq i) ha hb hab
  -- `pen` of an affine function is convex
  have haff (l : (Fin n → F) →ₗ[ℝ] F) (c : F) : ConvexOn ℝ univ fun x => pen (l x - c) := by
    have := (convexOn_pen (F := F)).comp_affineMap (l.toAffineMap - AffineMap.const ℝ _ c)
    simpa [Function.comp_def] using this
  refine ConvexOn.subset ?_ (subset_univ _) hX
  have h₁ (i : Fin n) : ConvexOn ℝ univ fun x : Fin n → F => w i * pen (x i - s i) :=
    (haff (LinearMap.proj i) (s i)).smul (hw i)
  have h₂ (i j : Fin n) : ConvexOn ℝ univ fun x : Fin n → F => pen (x i - x j - d i j) := by
    obtain ⟨l, hl⟩ : ∃ l : (Fin n → F) →ₗ[ℝ] F, ∀ x, l x = x i - x j :=
      ⟨LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => F) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => F) j, fun _ => rfl⟩
    simpa only [hl] using haff l (d i j)
  have hsum {ι : Type} (S : Finset ι) (f : ι → (Fin n → F) → ℝ)
      (hf : ∀ i, ConvexOn ℝ univ (f i)) : ConvexOn ℝ univ fun x => ∑ i ∈ S, f i x := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert a S ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
  have h₃ (i : Fin n) : ConvexOn ℝ univ fun x : Fin n → F =>
      1 / 2 * ∑ j ∈ graph.neighborFinset i, pen (x i - x j - d i j) :=
    (hsum (graph.neighborFinset i) _ fun j => h₂ i j).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [potential_eq]
  exact hsum Finset.univ _ fun i => (h₁ i).add (h₃ i)

theorem differentiable_potential : Differentiable ℝ (game graph K w s d).potential := by
  have hp : Differentiable ℝ (pen : F → ℝ) := fun u => (hasFDerivAt_pen u).differentiableAt
  have h₁ (i : Fin n) : Differentiable ℝ fun x : Fin n → F => pen (x i - s i) :=
    hp.comp (by fun_prop)
  have h₂ (i j : Fin n) : Differentiable ℝ fun x : Fin n → F => pen (x i - x j - d i j) :=
    hp.comp (by fun_prop)
  rw [potential_eq]
  fun_prop

/-- Assumption 2 holds for the formation control game, for a suitable constant `L`. -/
theorem assumption2 (hK : IsCompact K) (hc : Convex ℝ K) (hw : ∀ i, 0 ≤ w i) :
    ∃ L : Fin n → ℝ, (game graph K w s d).Assumption2 (grad graph w s d) L := by
  -- a common bound for all the arguments of `pen`
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  let S : ℝ := ∑ i, ‖s i‖ + ∑ i, ∑ j, ‖d i j‖
  let B : ℝ := 2 * |C| + S
  have hC' : ∀ a ∈ K, ‖a‖ ≤ |C| := fun a ha => (hC a ha).trans (le_abs_self C)
  have hSs (i : Fin n) : ‖s i‖ ≤ S := by
    have h₁ := Finset.single_le_sum (f := fun i => ‖s i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    have h₂ : 0 ≤ ∑ i, ∑ j, ‖d i j‖ := by positivity
    linarith
  have hSd (i j : Fin n) : ‖d i j‖ ≤ S := by
    have h₁ := Finset.single_le_sum (f := fun j => ‖d i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f := fun i => ∑ j, ‖d i j‖) (fun _ _ => by positivity)
      (Finset.mem_univ i)
    have h₃ : 0 ≤ ∑ i, ‖s i‖ := by positivity
    linarith
  have hBs (i : Fin n) (a : F) (ha : a ∈ K) : ‖a - s i‖ ≤ B := by
    have h₁ := norm_sub_le a (s i)
    have h₂ := hC' a ha
    have h₃ := hSs i
    have h₄ := abs_nonneg C
    simp only [B]
    linarith
  have hBd (i j : Fin n) (a b : F) (ha : a ∈ K) (hb : b ∈ K) : ‖a - b - d i j‖ ≤ B := by
    have h₁ := norm_sub_le (a - b) (d i j)
    have h₂ := norm_sub_le a b
    have h₃ := hC' a ha
    have h₄ := hC' b hb
    have h₅ := hSd i j
    simp only [B]
    linarith
  let Λ : ℝ := 2 * Real.exp (B ^ 2) * (1 + 2 * B ^ 2)
  have hΛ : 0 < Λ := by positivity
  refine ⟨fun i => (w i + (graph.neighborFinset i).card + 1) * Λ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    have e : (fun a => (game graph K w s d).cost (update ((game graph K w s d).val x) i a) i) =
        fun a => w i * pen (a - s i) + ∑ j ∈ graph.neighborFinset i, pen (a - x j - d i j) :=
      funext fun a => cost_update _ i a
    rw [e]
    have hshift (c a : F) : HasFDerivAt (fun a => pen (a - c)) (innerSL ℝ (penGrad (a - c))) a := by
      have := (hasFDerivAt_pen (a - c)).comp a ((hasFDerivAt_id a).sub_const c)
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    have h₁ := (hshift (s i) (x i)).const_mul (w i)
    have h₂ : HasFDerivAt (fun a => ∑ j ∈ graph.neighborFinset i, pen (a - x j - d i j))
        (∑ j ∈ graph.neighborFinset i, innerSL ℝ (penGrad ((x i : F) - x j - d i j))) (x i) := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      simpa only [sub_sub] using hshift (x j + d i j) (x i)
    refine ((h₁.add h₂).congr_fderiv ?_).hasFDerivWithinAt
    simp only [grad, map_add, map_sum, map_smul]
  · intro i x
    have e : (fun a => (game graph K w s d).cost (update ((game graph K w s d).val x) i a) i) =
        fun a => w i * pen (a - s i) + ∑ j ∈ graph.neighborFinset i, pen (a - x j - d i j) :=
      funext fun a => cost_update _ i a
    rw [e]
    have hshift (c : F) : ConvexOn ℝ univ fun a => pen (a - c) := by
      simpa [Function.comp_def, sub_eq_add_neg] using (convexOn_pen (F := F)).translate_left (-c)
    refine ConvexOn.subset ?_ (subset_univ _) hc
    refine ((hshift (s i)).smul (hw i)).add ?_
    have hsum (S : Finset (Fin n)) :
        ConvexOn ℝ univ fun a : F => ∑ j ∈ S, pen (a - x j - d i j) := by
      induction S using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert j S hj ih =>
        simp only [Finset.sum_insert hj]
        exact (by simpa only [sub_sub] using hshift (x j + d i j) :
          ConvexOn ℝ univ fun a : F => pen (a - x j - d i j)).add ih
    exact hsum _
  · intro i x a b
    rw [val_update, val_update, grad_update, grad_update, add_sub_add_comm, ← smul_sub,
      ← Finset.sum_sub_distrib]
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖w i • (penGrad ((a : F) - s i) - penGrad ((b : F) - s i))‖ ≤
        w i * (Λ * ‖(a : F) - b‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      have := penGrad_lipschitz (hBs i a a.2) (hBs i b b.2)
      rw [sub_sub_sub_cancel_right] at this
      exact mul_le_mul_of_nonneg_left this (hw i)
    have h₂ : ‖∑ j ∈ graph.neighborFinset i, (penGrad ((a : F) - x j - d i j) -
        penGrad ((b : F) - x j - d i j))‖ ≤
        (graph.neighborFinset i).card * (Λ * ‖(a : F) - b‖) := by
      rw [← nsmul_eq_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_)
      have := penGrad_lipschitz (hBd i j a (x j) a.2 (x j).2) (hBd i j b (x j) b.2 (x j).2)
      rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
    have h₃ : 0 ≤ Λ * ‖(a : F) - b‖ := by positivity
    calc _ ≤ _ := add_le_add h₁ h₂
      _ ≤ _ := by nlinarith
  · intro i
    have := hw i
    positivity
  · intro i
    have h₀ := continuous_pen (F := F)
    have hc (j : Fin n) : Continuous fun x : (game graph K w s d).Profile => (x j : F) :=
      continuous_subtype_val.comp (continuous_apply j)
    change Continuous fun x : (game graph K w s d).Profile => w i * pen ((x i : F) - s i) +
      ∑ j ∈ graph.neighborFinset i, pen ((x i : F) - x j - d i j)
    fun_prop
  · intro i
    have h₀ := continuous_penGrad (F := F)
    have hc (j : Fin n) : Continuous fun x : (game graph K w s d).Profile => (x j : F) :=
      continuous_subtype_val.comp (continuous_apply j)
    change Continuous fun x : (game graph K w s d).Profile => w i • penGrad ((x i : F) - s i) +
      ∑ j ∈ graph.neighborFinset i, penGrad ((x i : F) - x j - d i j)
    fun_prop

/-- **Theorem 1 for formation control.** From every initial formation, with either scheduler and
any number `M ≥ 1` of gradient steps, DAPD runs exist, and every run converges to the set of
pure Nash equilibria. -/
theorem converges (hne : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K)
    (hd : ∀ i j, d i j = -d j i) (hw : ∀ i, 0 ≤ w i) {M : ℕ} (hM : 0 < M) (p : ℕ) :
    ∃ L, (game graph K w s d).Assumption2 (grad graph w s d) L ∧
      (∀ x₀, ∃ r, (game graph K w s d).IsRun
        (IsGDOutput (assumption1 hne hK hc hd) (grad graph w s d) L M) 0 p r ∧ (r 0).act = x₀) ∧
      ∀ r, (game graph K w s d).IsRun
        (IsGDOutput (assumption1 hne hK hc hd) (grad graph w s d) L M) 0 p r →
        Tendsto (fun k => Metric.infDist (r k).act (game graph K w s d).nashSet) atTop (𝓝 0) := by
  obtain ⟨L, h2⟩ := assumption2 (graph := graph) (s := s) (d := d) hK hc hw
  exact ⟨L, h2, exists_isRun (exists_isGDOutput _ h2 M) 0 p,
    fun r hr => (theorem1 _ h2 hM hr).2⟩

/-- **Theorem 2 for formation control.** The potential is convex and differentiable, so the
corrected Theorem 2 applies. -/
theorem stable (hne : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K)
    (hd : ∀ i j, d i j = -d j i) (hw : ∀ i, 0 ≤ w i) {L : Fin n → ℝ}
    (h2 : (game graph K w s d).Assumption2 (grad graph w s d) L) {M : ℕ} (hM : 0 < M) (p : ℕ) :
    IsUGAS (game graph K w s d).nashSet {x | ∃ r, (game graph K w s d).IsRun
      (IsGDOutput (assumption1 hne hK hc hd) (grad graph w s d) L M) 0 p r ∧
        x = fun k => (r k).act} :=
  theorem2 _ h2 (convex_potential hw hc) differentiable_potential.differentiableOn hM p

end DAPD.Formation
