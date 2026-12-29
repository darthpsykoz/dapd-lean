import DAPD.Algorithm

/-!
# Simultaneous optimistic optimization (Algorithm 2) and Theorem 3

Nodes of the tree are lists in `Fin R`: the root is `[]` and the children of `q` are `j :: q`.
The depth of a node is its length. The depth function is the default `d_max(k) = √k`.
-/

open GameTheoryLib Filter Topology Function Set

namespace DAPD

/-- A hierarchical partition of `X` with branching factor `R`: every node has a cell and a
sample point in its cell, the root has cell `X`, and the children cover their parent. -/
structure Partition (X : Type*) (R : ℕ) where
  /-- The cell of a node. -/
  cell : List (Fin R) → Set X
  /-- The sample point of a node. -/
  center : List (Fin R) → X
  cell_nil : cell [] = univ
  cell_subset : ∀ q, cell q ⊆ ⋃ j, cell (j :: q)
  center_mem : ∀ q, center q ∈ cell q

namespace SOO

variable {X : Type*} {R : ℕ}

/-- The sample of a node. The sample of the root is the current action `x₀`. -/
def sample (P : Partition X R) (x₀ : X) (q : List (Fin R)) : X := if q = [] then x₀ else P.center q

/-- The nodes of the tree whose expanded nodes are `T`. -/
def nodes (T : Finset (List (Fin R))) : Finset (List (Fin R)) :=
  insert [] (T.biUnion fun q => Finset.univ.image (· :: q))

/-- The leaves at depth `d`, written `𝓛_d` in the paper. -/
def leaves (T : Finset (List (Fin R))) (d : ℕ) : Finset (List (Fin R)) :=
  (nodes T).filter fun q => q ∉ T ∧ q.length = d

/-- The depth of the tree. -/
def depth (T : Finset (List (Fin R))) : ℕ := (nodes T).sup List.length

open Classical in
/-- Lines 5 to 13 of Algorithm 2 at depth `d`. The state is the set of expanded nodes with
the current `J_min`, and the counter is `k = |T| + 1`. Ties in line 5 are broken arbitrarily. -/
noncomputable def visit (v : List (Fin R) → ℝ) (M : ℕ)
    (s : Finset (List (Fin R)) × WithTop ℝ) (d : ℕ) : Finset (List (Fin R)) × WithTop ℝ :=
  if h : s.1.card < M ∧ (leaves s.1 d).Nonempty then
    let q := ((leaves s.1 d).exists_min_image v h.2).choose
    if (v q : WithTop ℝ) ≤ s.2 then (insert q s.1, (v q : WithTop ℝ)) else s
  else s

/-- One pass of the loop, lines 3 to 14 of Algorithm 2. -/
noncomputable def sweep (v : List (Fin R) → ℝ) (M : ℕ) (T : Finset (List (Fin R))) :
    Finset (List (Fin R)) :=
  ((List.range (min (depth T) (Nat.sqrt (T.card + 1)) + 1)).foldl (visit v M) (T, ⊤)).1

/-- The expanded nodes when Algorithm 2 stops. `M` passes are enough, because every pass
expands at least one node until the budget is used, see `card_tree`. -/
noncomputable def tree (v : List (Fin R) → ℝ) (M : ℕ) : Finset (List (Fin R)) :=
  (sweep v M)^[M] ∅

/-- `a` is a possible output of **Algorithm 2** as printed: it minimizes `f` over the samples
in the tree, and ties are broken arbitrarily. -/
def IsOutput (P : Partition X R) (f : X → ℝ) (x₀ : X) (M : ℕ) (a : X) : Prop :=
  (∃ q ∈ nodes (tree (f ∘ sample P x₀) M), a = sample P x₀ q) ∧
    ∀ q ∈ nodes (tree (f ∘ sample P x₀) M), f a ≤ f (sample P x₀ q)

/-- Algorithm 2 with the rule that the current action is kept when no sample is better. -/
def IsStableOutput (P : Partition X R) (f : X → ℝ) (x₀ : X) (M : ℕ) (a : X) : Prop :=
  IsOutput P f x₀ M a ∧ (f a = f x₀ → a = x₀)

theorem nil_mem_nodes (T : Finset (List (Fin R))) : [] ∈ nodes T := Finset.mem_insert_self _ _

theorem cons_mem_nodes {T : Finset (List (Fin R))} {j : Fin R} {q : List (Fin R)} :
    j :: q ∈ nodes T ↔ q ∈ T := by
  simp [nodes]

theorem IsOutput.le {P : Partition X R} {f : X → ℝ} {x₀ a : X} {M : ℕ}
    (h : IsOutput P f x₀ M a) : f a ≤ f x₀ := by
  simpa [sample] using h.2 [] (nil_mem_nodes _)

/-- An output that keeps the current action in case of a tie always exists. -/
theorem exists_isStableOutput (P : Partition X R) (f : X → ℝ) (x₀ : X) (M : ℕ) :
    ∃ a, IsStableOutput P f x₀ M a := by
  obtain ⟨q, hq, hmin⟩ := (nodes (tree (f ∘ sample P x₀) M)).exists_min_image
    (f ∘ sample P x₀) ⟨[], nil_mem_nodes _⟩
  have h0 : sample P x₀ [] = x₀ := rfl
  by_cases e : f (sample P x₀ q) = f x₀
  · exact ⟨x₀, ⟨⟨[], nil_mem_nodes _, rfl⟩, fun q' hq' => e ▸ hmin q' hq'⟩, fun _ => rfl⟩
  · exact ⟨_, ⟨⟨q, hq, rfl⟩, hmin⟩, fun h => absurd h e⟩

/-! ### Which nodes are expanded -/

section Tree

variable (v : List (Fin R) → ℝ) (M : ℕ)

theorem subset_visit (s : Finset (List (Fin R)) × WithTop ℝ) (d : ℕ) :
    s.1 ⊆ (visit v M s d).1 := by
  unfold visit
  split_ifs with h
  · dsimp only
    split_ifs
    · exact Finset.subset_insert _ _
    · exact subset_rfl
  · exact subset_rfl

theorem visit_of_leaves_empty (s : Finset (List (Fin R)) × WithTop ℝ) {d : ℕ}
    (h : leaves s.1 d = ∅) : visit v M s d = s := by
  simp [visit, h]

/-- Whatever `visit` adds is a leaf at depth `d`, and only while the budget lasts. -/
theorem visit_cases (s : Finset (List (Fin R)) × WithTop ℝ) (d : ℕ) :
    (visit v M s d).1 = s.1 ∨
      s.1.card < M ∧ ∃ q ∉ s.1, q.length = d ∧ (visit v M s d).1 = insert q s.1 := by
  unfold visit
  split_ifs with h
  · have hq := ((leaves s.1 d).exists_min_image v h.2).choose_spec.1
    simp only [leaves, Finset.mem_filter] at hq
    dsimp only
    split_ifs
    · exact Or.inr ⟨h.1, _, hq.2.1, hq.2.2, by convert rfl <;> simp [leaves]⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- The first depth with a leaf is always expanded, because `J_min = ∞` there. -/
theorem visit_top {T : Finset (List (Fin R))} {d : ℕ} (hT : T.card < M)
    (hd : (leaves T d).Nonempty) :
    ∃ q ∉ T, q.length = d ∧ (visit v M (T, ⊤) d).1 = insert q T := by
  have h : (T, (⊤ : WithTop ℝ)).1.card < M ∧ (leaves (T, (⊤ : WithTop ℝ)).1 d).Nonempty := ⟨hT, hd⟩
  have hq := ((leaves T d).exists_min_image v hd).choose_spec.1
  simp only [leaves, Finset.mem_filter] at hq
  refine ⟨_, hq.2.1, hq.2.2, ?_⟩
  rw [visit, dite_eq_left h]
  simp only [le_top, ite_true]
  convert rfl <;> simp [leaves]

theorem subset_foldl (l : List ℕ) (s : Finset (List (Fin R)) × WithTop ℝ) :
    s.1 ⊆ (l.foldl (visit v M) s).1 := by
  induction l generalizing s with
  | nil => exact subset_rfl
  | cons d l ih => exact (subset_visit v M s d).trans (ih _)

theorem subset_sweep (T : Finset (List (Fin R))) : T ⊆ sweep v M T := subset_foldl v M _ (T, ⊤)

theorem card_foldl_le (l : List ℕ) (s : Finset (List (Fin R)) × WithTop ℝ) :
    (l.foldl (visit v M) s).1.card ≤ s.1.card + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons d l ih =>
    have h₁ := ih (visit v M s d)
    have h₂ : (visit v M s d).1.card ≤ s.1.card + 1 := by
      rcases visit_cases v M s d with e | ⟨-, q, hq, -, e⟩
      · rw [e]; lia
      · rw [e, Finset.card_insert_of_notMem hq]
    simp only [List.foldl_cons, List.length_cons]
    lia

theorem card_foldl_le_budget (l : List ℕ) (s : Finset (List (Fin R)) × WithTop ℝ)
    (hs : s.1.card ≤ M) : (l.foldl (visit v M) s).1.card ≤ M := by
  induction l generalizing s with
  | nil => exact hs
  | cons d l ih =>
    refine ih _ ?_
    rcases visit_cases v M s d with e | ⟨hlt, q, hq, -, e⟩
    · rwa [e]
    · rw [e, Finset.card_insert_of_notMem hq]
      exact hlt

theorem length_foldl (l : List ℕ) (s : Finset (List (Fin R)) × WithTop ℝ) (D : ℕ)
    (hs : ∀ q ∈ s.1, q.length ≤ D) (hl : ∀ d ∈ l, d ≤ D) :
    ∀ q ∈ (l.foldl (visit v M) s).1, q.length ≤ D := by
  induction l generalizing s with
  | nil => exact hs
  | cons d l ih =>
    refine ih _ ?_ fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')
    rcases visit_cases v M s d with e | ⟨-, q, -, hq, e⟩
    · rwa [e]
    · rw [e]
      intro q' hq'
      rcases Finset.mem_insert.mp hq' with rfl | h
      · exact hq ▸ hl d List.mem_cons_self
      · exact hs q' h

/-- The lists of length `d`. -/
def level (R d : ℕ) : Finset (List (Fin R)) :=
  Finset.univ.image (List.Vector.toList (α := Fin R) (n := d))

theorem mem_level {d : ℕ} {q : List (Fin R)} : q ∈ level R d ↔ q.length = d := by
  simp only [level, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨w, hw⟩ => hw ▸ w.toList_length, fun h => ⟨⟨q, h⟩, rfl⟩⟩

theorem card_level (d : ℕ) : (level R d).card = R ^ d := by
  rw [level, Finset.card_image_of_injective _ List.Vector.toList_injective, Finset.card_univ,
    card_vector, Fintype.card_fin]

/-- The lists of length less than `d`. -/
def below (R d : ℕ) : Finset (List (Fin R)) := (Finset.range d).biUnion (level R)

theorem mem_below {d : ℕ} {q : List (Fin R)} : q ∈ below R d ↔ q.length < d := by
  simp [below, mem_level]

theorem card_below (d : ℕ) : (below R d).card = ∑ e ∈ Finset.range d, R ^ e := by
  rw [below, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun e _ => card_level e
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro q ha hb
    exact hab ((mem_level.mp ha).symm.trans (mem_level.mp hb))

/-- With at least three children per node, there are enough nodes above depth `d` for the
depth limit `√k` to reach `d`. -/
theorem sq_le_card_below (hR : 3 ≤ R) (d : ℕ) : d ^ 2 ≤ (below R d).card + 1 := by
  have h3 : ∀ e : ℕ, 2 * e + 1 ≤ 3 ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ]; lia
  rw [card_below]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h₁ := h3 d
    have h₂ : 3 ^ d ≤ R ^ d := Nat.pow_le_pow_left hR d
    nlinarith

/-- An unfinished pass expands a node at the first depth `d` that is not complete. -/
theorem exists_sweep (hR : 3 ≤ R) {T : Finset (List (Fin R))} (hT : T.card < M) :
    ∃ d, below R d ⊆ T ∧ ∃ q ∉ T, q.length = d ∧ insert q T ⊆ sweep v M T := by
  have hex : ∃ d, ∃ q ∉ T, q.length = d := by
    by_contra! hcon
    have : below R (T.card + 2) ⊆ T := fun q hq => by
      by_contra hqT
      exact hcon _ q hqT rfl
    have h₁ := Finset.card_le_card this
    have h₂ := sq_le_card_below hR (T.card + 2)
    nlinarith
  classical
  let d := Nat.find hex
  obtain ⟨q₀, hq₀, hd₀⟩ := Nat.find_spec hex
  have hbelow : below R d ⊆ T := fun q hq => by
    by_contra hqT
    exact Nat.find_min hex (mem_below.mp hq) ⟨q, hqT, rfl⟩
  have hnode : q₀ ∈ nodes T := by
    cases q₀ with
    | nil => exact nil_mem_nodes T
    | cons j q =>
      refine cons_mem_nodes.mpr (hbelow (mem_below.mpr ?_))
      change q.length < Nat.find hex
      rw [← hd₀, List.length_cons]
      lia
  have hleaf : (leaves T d).Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hnode, hq₀, hd₀⟩⟩
  have hempty : ∀ e < d, leaves T e = ∅ := by
    intro e he
    refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
    simp only [leaves, Finset.mem_filter] at hq
    exact hq.2.1 (hbelow (mem_below.mpr (hq.2.2 ▸ he)))
  have hdepth : d ≤ depth T := by
    have := Finset.le_sup (f := List.length) hnode
    rwa [hd₀] at this
  have hsqrt : d ≤ Nat.sqrt (T.card + 1) := by
    rw [Nat.le_sqrt']
    exact (sq_le_card_below hR d).trans (Nat.succ_le_succ (Finset.card_le_card hbelow))
  obtain ⟨q, hq, hqd, hvisit⟩ := visit_top v M hT hleaf
  refine ⟨d, hbelow, q, hq, hqd, ?_⟩
  have key : ∀ m, (m ≤ d → (List.range m).foldl (visit v M) (T, ⊤) = (T, ⊤)) ∧
      (d < m → insert q T ⊆ ((List.range m).foldl (visit v M) (T, ⊤)).1) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · intro hm
        rw [ih.1 (by lia)]
        exact visit_of_leaves_empty v M (T, ⊤) (hempty m (by lia))
      · intro hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
        · exact (ih.2 h).trans (subset_visit v M _ _)
        · rw [ih.1 h.ge, ← h, hvisit]
  exact (key _).2 (by have := le_min hdepth hsqrt; lia)

/-- Algorithm 2 terminates with budget `M` when `R ≥ 3`: exactly `M` nodes are expanded. For
`R = 2` and `d_max(k) = √k` the printed loop can run forever, see the notes. -/
theorem card_tree (hR : 3 ≤ R) : (tree v M).card = M := by
  have h₁ : ∀ j, ((sweep v M)^[j] ∅).card ≤ M := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply']
      exact card_foldl_le_budget v M _ (_, ⊤) ih
  have h₂ : ∀ j ≤ M, j ≤ ((sweep v M)^[j] ∅).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [iterate_succ_apply']
      rcases (h₁ j).eq_or_lt with e | hlt
      · exact hj.trans (e.symm.le.trans (Finset.card_le_card (subset_sweep v M _)))
      · obtain ⟨-, -, q, hq, -, hsub⟩ := exists_sweep v M hR hlt
        have h₃ := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hq] at h₃
        have := ih (by lia)
        lia
  exact le_antisymm (h₁ M) (h₂ M le_rfl)

/-- With a positive budget the root is expanded. -/
theorem nil_mem_tree (hR : 3 ≤ R) (hM : 0 < M) : [] ∈ tree v M := by
  obtain ⟨d, hd, q, -, hqd, hsub⟩ := exists_sweep v M hR (T := ∅) (by simpa using hM)
  have h0 : d = 0 := by
    by_contra h
    simpa using hd (mem_below.mpr (Nat.pos_of_ne_zero h) : [] ∈ below R d)
  have hq : q = [] := List.length_eq_zero_iff.mp (hqd.trans h0)
  have h₁ : ∀ j, [] ∈ (sweep v M)^[j + 1] ∅ := by
    intro j
    induction j with
    | zero => exact hq ▸ hsub (Finset.mem_insert_self _ _)
    | succ j ih =>
      rw [iterate_succ_apply']
      exact subset_sweep v M _ ih
  have := h₁ (M - 1)
  rwa [Nat.sub_add_cancel hM] at this

/-- With a large enough budget, all nodes above depth `h` are expanded. -/
theorem below_subset_tree (hR : 3 ≤ R) (h : ℕ)
    (hM : ((below R h).card + 1) * (Nat.sqrt (M + 1) + 1) < M) : below R h ⊆ tree v M := by
  set B := (below R h).card
  have hBM : B + 1 ≤ M := by nlinarith [Nat.zero_le (Nat.sqrt (M + 1))]
  have hcard : ∀ j ≤ B + 1, ((sweep v M)^[j] ∅).card ≤ j * (Nat.sqrt (M + 1) + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h₁ := ih (by lia)
      have h₂ : ((sweep v M)^[j] ∅).card ≤ M :=
        h₁.trans ((Nat.mul_le_mul_right _ (by lia : j ≤ B + 1)).trans hM.le)
      rw [iterate_succ_apply']
      have h₃ := card_foldl_le v M (List.range (min (depth ((sweep v M)^[j] ∅))
        (Nat.sqrt (((sweep v M)^[j] ∅).card + 1)) + 1)) ((sweep v M)^[j] ∅, ⊤)
      rw [List.length_range] at h₃
      have h₄ := Nat.sqrt_le_sqrt (Nat.succ_le_succ h₂)
      have h₅ := min_le_right (depth ((sweep v M)^[j] ∅))
        (Nat.sqrt (((sweep v M)^[j] ∅).card + 1))
      have h₆ : (sweep v M ((sweep v M)^[j] ∅)).card ≤
          ((sweep v M)^[j] ∅).card + (Nat.sqrt (M + 1) + 1) := h₃.trans (by
            simp only [Nat.succ_eq_add_one] at h₄; lia)
      calc _ ≤ _ := h₆
        _ ≤ j * (Nat.sqrt (M + 1) + 1) + (Nat.sqrt (M + 1) + 1) := by lia
        _ = _ := by ring
  have hgrow : ∀ j ≤ B + 1, below R h ⊆ (sweep v M)^[j] ∅ ∨
      j ≤ (below R h ∩ (sweep v M)^[j] ∅).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [iterate_succ_apply']
      rcases ih (by lia) with h₁ | h₁
      · exact Or.inl (h₁.trans (subset_sweep v M _))
      by_cases hall : below R h ⊆ (sweep v M)^[j] ∅
      · exact Or.inl (hall.trans (subset_sweep v M _))
      right
      have hlt : ((sweep v M)^[j] ∅).card < M :=
        ((hcard j (by lia)).trans (Nat.mul_le_mul_right _ (by lia))).trans_lt hM
      obtain ⟨d, hd, q, hq, hqd, hsub⟩ := exists_sweep v M hR hlt
      have hdh : d < h := by
        by_contra! hle
        exact hall fun q' hq' => hd (mem_below.mpr ((mem_below.mp hq').trans_le hle))
      have hqb : q ∈ below R h := mem_below.mpr (hqd ▸ hdh)
      have h₂ : insert q (below R h ∩ (sweep v M)^[j] ∅) ⊆
          below R h ∩ sweep v M ((sweep v M)^[j] ∅) := by
        rw [Finset.insert_subset_iff]
        exact ⟨Finset.mem_inter.mpr ⟨hqb, hsub (Finset.mem_insert_self _ _)⟩,
          Finset.inter_subset_inter_left (subset_sweep v M _)⟩
      have h₃ := Finset.card_le_card h₂
      rw [Finset.card_insert_of_notMem fun h' => hq (Finset.mem_inter.mp h').2] at h₃
      lia
  have hdone : below R h ⊆ (sweep v M)^[B + 1] ∅ := by
    rcases hgrow (B + 1) le_rfl with h₁ | h₁
    · exact h₁
    · have := Finset.card_le_card (Finset.inter_subset_left (s₁ := below R h)
        (s₂ := (sweep v M)^[B + 1] ∅))
      lia
  have hmono : ∀ i, (sweep v M)^[B + 1] ∅ ⊆ (sweep v M)^[B + 1 + i] ∅ := by
    intro i
    induction i with
    | zero => exact subset_rfl
    | succ i ih =>
      rw [← add_assoc, iterate_succ_apply' _ (B + 1 + i)]
      exact ih.trans (subset_sweep v M _)
  have := hmono (M - (B + 1))
  rw [Nat.add_sub_cancel' hBM] at this
  exact hdone.trans this

/-- Nodes in the tree have depth at most `M + 1`. -/
theorem length_le_of_mem_nodes {q : List (Fin R)} (hq : q ∈ nodes (tree v M)) :
    q.length ≤ M + 1 := by
  have hT : ∀ j, (∀ q ∈ (sweep v M)^[j] ∅, q.length ≤ M) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply']
      set T := (sweep v M)^[j] ∅
      rcases lt_or_ge T.card M with hlt | hge
      · refine length_foldl v M _ (T, ⊤) M ih fun d hd => ?_
        have h₁ := List.mem_range.mp hd
        have h₂ := min_le_right (depth T) (Nat.sqrt (T.card + 1))
        have h₃ : Nat.sqrt (T.card + 1) ≤ T.card + 1 := Nat.sqrt_le_self _
        lia
      · -- the budget is used up
        have hfix : ∀ l : List ℕ, l.foldl (visit v M) (T, ⊤) = (T, ⊤) := by
          intro l
          induction l with
          | nil => rfl
          | cons d l ihl =>
            rw [List.foldl_cons, visit, dite_eq_right (fun h => h.1.not_ge hge), ihl]
        rw [sweep, hfix]
        exact ih
  cases q with
  | nil => simp
  | cons j q => exact Nat.succ_le_succ (hT M q (cons_mem_nodes.mp hq))

end Tree

/-! ### Accuracy -/

/-- Every point lies in a cell of each depth. -/
theorem exists_mem_cell (P : Partition X R) (z : X) (d : ℕ) :
    ∃ q : List (Fin R), q.length = d ∧ z ∈ P.cell q := by
  induction d with
  | zero => exact ⟨[], rfl, by simp [P.cell_nil]⟩
  | succ d ih =>
    obtain ⟨q, hq, hz⟩ := ih
    obtain ⟨j, hj⟩ := mem_iUnion.mp (P.cell_subset q hz)
    exact ⟨j :: q, by simp [hq], hj⟩

/-- A budget that is sufficient to expand all nodes above depth `h`. -/
theorem exists_budget (R h : ℕ) :
    ∃ M₀, ∀ M ≥ M₀, ((below R h).card + 1) * (Nat.sqrt (M + 1) + 1) < M := by
  set C := (below R h).card + 1
  refine ⟨(2 * C + 2) ^ 2, fun M hM => ?_⟩
  have h₁ : 2 * C + 2 ≤ Nat.sqrt (M + 1) := Nat.le_sqrt'.mpr (by lia)
  have h₂ := Nat.sqrt_le' (M + 1)
  nlinarith

/-- **Accuracy of SOO.** Suppose that `f` exceeds its value at a point `z` by at most `ε` at
the centres of the cells of depth `h + 1` that contain `z`. If the budget suffices to expand
all nodes up to depth `h`, then the output is `ε`-optimal with respect to `z`. For a global
minimizer `z` and a semi-metric as in Assumption 3, `ε` is the diameter of these cells. This
replaces Corollary 4.3 of Munos, the reference [12] of the paper. -/
theorem IsOutput.le_add (hR : 3 ≤ R) {P : Partition X R} {f : X → ℝ} {x₀ a z : X} {M h : ℕ}
    (ha : IsOutput P f x₀ M a)
    (hM : ((below R (h + 1)).card + 1) * (Nat.sqrt (M + 1) + 1) < M) {ε : ℝ}
    (hz : ∀ q : List (Fin R), q.length = h + 1 → z ∈ P.cell q → f (P.center q) ≤ f z + ε) :
    f a ≤ f z + ε := by
  obtain ⟨q, hq, hzq⟩ := exists_mem_cell P z (h + 1)
  cases q with
  | nil => simp at hq
  | cons j q =>
    have hT := below_subset_tree (f ∘ sample P x₀) M hR (h + 1) hM
    have hmem : q ∈ tree (f ∘ sample P x₀) M :=
      hT (mem_below.mpr (by rw [List.length_cons] at hq; lia))
    exact (ha.2 _ (cons_mem_nodes.mpr hmem)).trans (hz _ hq hzq)

end SOO

/-! ### Theorem 3 -/

namespace GraphGame

variable {n : ℕ} {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {G : GraphGame (Fin n) E}

/-- Convergence of DAPD for any optimizer that picks its output from a fixed finite set,
unless it keeps the current action, and moves only if this lowers the cost. If the outputs
are `ε`-optimal, the run stops after finitely many iterations at an `ε`-Nash equilibrium. -/
theorem IsRun.eventually_const (h : G.Assumption1) {R : ∀ i, G.Profile → G.actions i → Prop}
    {p : ℕ} {s : ℕ → State G} (hs : G.IsRun R 0 p s) (D : ∀ i, Set (G.actions i))
    (hD : ∀ i, (D i).Finite) (hmem : ∀ i x a, R i x a → a ∈ D i ∨ a = x i)
    (hle : ∀ i x a, R i x a → G.J i (update x i a) ≤ G.J i x)
    (htie : ∀ i x a, R i x a → G.J i (update x i a) = G.J i x → a = x i) {ε : ℝ}
    (hopt : ∀ i x a, R i x a → ∀ b, G.J i (update x i a) ≤ G.J i (update x i b) + ε) :
    ∃ K, G.IsEpsNash ε (s K).act ∧ ∀ k ≥ K, (s k).act = (s K).act := by
  classical
  let Θ (k : ℕ) : Finset (Fin n) := Finset.univ.filter (· ∈ G.updating p k (s k))
  have hΘ {k : ℕ} {i : Fin n} : i ∈ Θ k ↔ i ∈ G.updating p k (s k) := by simp [Θ]
  have hstep (k : ℕ) := h.potential_step (x := (s k).act) (y := (s (k + 1)).act) (S := Θ k)
    (fun i hi j hj => scheduled_indep p k _ (hΘ.mp hi).1 (hΘ.mp hj).1)
    (fun i hi => hs.act_stay k i fun h' => hi (hΘ.mpr h'))
    (fun i hi => hle i _ _ (hs.act_update k i (hΘ.mp hi)))
  have hanti : Antitone fun k => G.φ (s k).act := antitone_nat_of_succ_le fun k => (hstep k).1
  -- all profiles of the run lie in a finite set
  have hfin : (range fun k => (s k).act).Finite := by
    refine (Set.Finite.pi' fun i => (hD i).union (finite_singleton ((s 0).act i))).subset ?_
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact fun i => Or.inr rfl
    | succ k ih =>
      intro i
      by_cases hu : i ∈ G.updating p k (s k)
      · rcases hmem i _ _ (hs.act_update k i hu) with h₁ | h₁
        · exact Or.inl h₁
        · simp only [h₁]; exact ih i
      · simp only [hs.act_stay k i hu]; exact ih i
  obtain ⟨_, ⟨K, rfl⟩, hK⟩ := hfin.exists_minimalFor G.φ _ (range_nonempty _)
  have hφ : ∀ k ≥ K, G.φ (s k).act = G.φ (s K).act := fun k hk =>
    le_antisymm (hanti hk) (hK ⟨k, rfl⟩ (hanti hk))
  have hconst : ∀ k ≥ K, (s k).act = (s K).act := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih]
      have heq := (hstep k).2.mp ((hφ (k + 1) (by lia)).trans (hφ k hk).symm)
      funext i
      by_cases hi : i ∈ Θ k
      · exact htie i _ _ (hs.act_update k i (hΘ.mp hi)) (heq i hi)
      · exact hs.act_stay k i fun h' => hi (hΘ.mpr h')
  refine ⟨K, isEpsNash_iff.mpr fun i b => ?_, hconst⟩
  obtain ⟨l, -, hl⟩ := exists_scheduled (G := G) p K i
  have hu : i ∈ G.updating p (K + l) (s (K + l)) := by rw [hs.updating_eq]; exact hl _
  have := hopt i _ _ (hs.act_update _ i hu) b
  rwa [hconst _ (by lia : K + l + 1 ≥ K), hconst _ (by lia : K + l ≥ K), update_eq_self] at this

/-- The optimizer of the LS problem: SOO with budget `M` on `J_i(·, x_{-i})`, started from the
current action, which is kept unless a sample is strictly better. -/
def IsSOOUpdate {R : ℕ} (P : ∀ i, Partition (G.actions i) R) (M : ℕ) (i : Fin n)
    (x : G.Profile) (a : G.actions i) : Prop :=
  SOO.IsStableOutput (P i) (fun b => G.J i (update x i b)) (x i) M a

omit [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] in
/-- SOO updates always exist. -/
theorem exists_isSOOUpdate {R : ℕ} (P : ∀ i, Partition (G.actions i) R) (M : ℕ) (i : Fin n)
    (x : G.Profile) : ∃ a, G.IsSOOUpdate P M i x a :=
  SOO.exists_isStableOutput _ _ _ _

/-- **Theorem 3 for a fixed budget.** If the SOO updates with budget `M` are `ε`-optimal, then
DAPD stops after finitely many iterations at an `ε`-Nash equilibrium. Neither continuity nor
Assumption 3 is needed for this part. -/
theorem theorem3_of_accuracy (h : G.Assumption1) {R M p : ℕ}
    {P : ∀ i, Partition (G.actions i) R} {s : ℕ → State G}
    (hs : G.IsRun (G.IsSOOUpdate P M) 0 p s) {ε : ℝ}
    (hopt : ∀ i x a, G.IsSOOUpdate P M i x a →
      ∀ b, G.J i (update x i a) ≤ G.J i (update x i b) + ε) :
    ∃ K, G.IsEpsNash ε (s K).act ∧ ∀ k ≥ K, (s k).act = (s K).act := by
  refine hs.eventually_const h (fun i => (P i).center '' {q | q.length ≤ M + 1})
    (fun i => (List.finite_length_le _ _).image _) ?_ ?_ ?_ hopt
  · rintro i x a ⟨⟨⟨q, hq, rfl⟩, -⟩, -⟩
    by_cases h0 : q = []
    · exact Or.inr (by simp [SOO.sample, h0])
    · refine Or.inl ⟨q, SOO.length_le_of_mem_nodes _ M hq, by simp [SOO.sample, h0]⟩
  · intro i x a ha
    simpa using ha.1.le
  · intro i x a ha e
    exact ha.2 (by simpa using e)

/-- **Theorem 3** (convergence in LS). Let the costs be continuous on `X`, let the diameters of
the cells tend to zero with the depth, and let `R ≥ 3`. Then for every `ε > 0` there is a
budget `M₀` such that DAPD with any budget `M ≥ M₀`, and with either scheduler, stops after
finitely many iterations at an `ε`-Nash equilibrium. The budget does not depend on the run.

An update keeps the current action unless SOO finds a strictly better one. With arbitrary
ties the statement is false, see `Counterexamples.theorem3_fails_with_ties`. -/
theorem theorem3 (h : G.Assumption1) (hJ : ∀ i, Continuous (G.J i)) {R : ℕ} (hR : 3 ≤ R)
    (P : ∀ i, Partition (G.actions i) R)
    (hP : ∀ i, ∀ δ > (0 : ℝ), ∃ d, ∀ q : List (Fin R), d ≤ q.length →
      ∀ a ∈ (P i).cell q, ∀ b ∈ (P i).cell q, dist a b < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀, ∀ M ≥ M₀, ∀ p s, G.IsRun (G.IsSOOUpdate P M) 0 p s →
      ∃ K, G.IsEpsNash ε (s K).act ∧ ∀ k ≥ K, (s k).act = (s K).act := by
  have := h.compactSpace
  have hu (i : Fin n) : ∃ δ > (0 : ℝ), ∀ x y : G.Profile, dist x y < δ →
      dist (G.J i x) (G.J i y) < ε := by
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hJ i)) ε hε
    exact ⟨δ, hδ, fun x y hxy => H hxy⟩
  choose δ hδ hu using hu
  choose d hd using fun i => hP i (δ i) (hδ i)
  obtain ⟨M₀, hM₀⟩ := SOO.exists_budget R (Finset.univ.sup d + 1)
  refine ⟨M₀, fun M hM p s hs => theorem3_of_accuracy h hs ?_⟩
  intro i x a ha b
  refine ha.1.le_add hR (hM₀ M hM) fun q hq hbq => ?_
  have hdi : d i ≤ q.length := by
    have := Finset.le_sup (f := d) (Finset.mem_univ i)
    lia
  have h₁ := hd i q hdi _ ((P i).center_mem q) b hbq
  have h₂ : dist (update x i ((P i).center q)) (update x i b) < δ i := by
    rw [dist_pi_lt_iff (hδ i)]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using h₁
    · simpa [hj] using hδ i
  have h₃ := hu i _ _ h₂
  rw [Real.dist_eq] at h₃
  have := (abs_lt.mp h₃).2
  linarith

end GraphGame

end DAPD
