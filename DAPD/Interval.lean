import DAPD.SOO

/-!
# Ternary partition of the unit interval

The standard partition used by SOO with `R = 3`, for the examples.
-/

open Set

namespace DAPD

namespace Interval

/-- The centre of a node of the ternary tree. -/
noncomputable def ctr : List (Fin 3) → ℝ
  | [] => 1 / 2
  | j :: q => ctr q + ((j : ℕ) - 1 : ℝ) * (1 / 3) ^ (q.length + 1)

theorem ctr_bounds (q : List (Fin 3)) :
    (1 / 3 : ℝ) ^ q.length / 2 ≤ ctr q ∧ ctr q + (1 / 3 : ℝ) ^ q.length / 2 ≤ 1 := by
  induction q with
  | nil => norm_num [ctr]
  | cons j q ih =>
    have hw : 0 < (1 / 3 : ℝ) ^ q.length := by positivity
    simp only [ctr, List.length_cons, pow_succ]
    fin_cases j <;> norm_num <;> constructor <;> linarith [ih.1, ih.2]

/-- The ternary partition of `[0, 1]`. -/
noncomputable def ternary : Partition (Icc (0 : ℝ) 1) 3 where
  cell q := {x | |(x : ℝ) - ctr q| ≤ (1 / 3 : ℝ) ^ q.length / 2}
  center q := ⟨ctr q, by
    have h := ctr_bounds q
    have hw : 0 < (1 / 3 : ℝ) ^ q.length := by positivity
    constructor <;> linarith [h.1, h.2]⟩
  cell_nil := by
    ext x
    have h₁ := x.2.1
    have h₂ := x.2.2
    simp only [ctr, List.length_nil, pow_zero, mem_ofPred_eq, mem_univ, iff_true, abs_le]
    constructor <;> linarith
  cell_subset q x hx := by
    simp only [mem_ofPred_eq, abs_le] at hx
    have hw : 0 < (1 / 3 : ℝ) ^ q.length := by positivity
    simp only [mem_iUnion, mem_ofPred_eq, ctr, List.length_cons, pow_succ, abs_le]
    rcases le_total ((x : ℝ) - ctr q) (-((1 / 3 : ℝ) ^ q.length / 6)) with h | h
    · refine ⟨0, ?_⟩
      norm_num
      constructor <;> linarith [hx.1]
    rcases le_total ((x : ℝ) - ctr q) ((1 / 3 : ℝ) ^ q.length / 6) with h' | h'
    · refine ⟨1, ?_⟩
      norm_num
      constructor <;> linarith
    · refine ⟨2, ?_⟩
      norm_num
      constructor <;> linarith [hx.2]
  center_mem q := by
    simp only [mem_ofPred_eq, sub_self, abs_zero]
    positivity

/-- The cells shrink to points. -/
theorem ternary_diam (δ : ℝ) (hδ : 0 < δ) : ∃ d, ∀ q : List (Fin 3), d ≤ q.length →
    ∀ a ∈ ternary.cell q, ∀ b ∈ ternary.cell q, dist a b < δ := by
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨d, fun q hq a ha b hb => ?_⟩
  have h₁ : (1 / 3 : ℝ) ^ q.length ≤ (1 / 3 : ℝ) ^ d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  simp only [ternary, mem_ofPred_eq, abs_le] at ha hb
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

end Interval

end DAPD
