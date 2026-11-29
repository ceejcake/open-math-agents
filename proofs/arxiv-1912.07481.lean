import OMAStatements.S_arxiv_1912_07481

-- Proposition 3.1 and Lemma 3.3 of arXiv:1912.07481. A vector is extended by zero to all natural
-- indices, which gives (A v)_i = v_(n-1-i) - v_(n-i) and hence the tridiagonal action of A^2. The
-- geometric vector solves the system up to a residual in the last coordinate, and the error bound
-- follows from the quadratic form z . (A^2 + alpha I) z = |A z|^2 + alpha |z|^2.

namespace OMA.P_arxiv_1912_07481

open Matrix Finset
open OMA.S_arxiv_1912_07481

/-- Extension of a vector by zero. -/
noncomputable def w {n : ℕ} (v : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then v ⟨m, h⟩ else 0

theorem w_lt {n : ℕ} (v : Fin n → ℝ) {m : ℕ} (h : m < n) : w v m = v ⟨m, h⟩ := dif_pos h

theorem w_ge {n : ℕ} (v : Fin n → ℝ) {m : ℕ} (h : n ≤ m) : w v m = 0 := dif_neg (by omega)

theorem mv (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (A n *ᵥ v) i = w v (n - 1 - i.val) - w v (n - i.val) := by
  have hi := i.isLt
  have h1 : (A n *ᵥ v) i = ∑ l : Fin n, ((if l.val = n - 1 - i.val then w v l.val else 0) -
      (if l.val = n - i.val then w v l.val else 0)) := by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro l _
    have hw : w v l.val = v l := w_lt v l.isLt
    rw [hw]
    unfold A
    have hl := l.isLt
    have c1 : (i.val + l.val + 1 = n) ↔ (l.val = n - 1 - i.val) := by omega
    have c2 : (i.val + l.val = n) ↔ (l.val = n - i.val) := by omega
    simp only [c1, c2]
    split_ifs <;> first | omega | simp
  rw [h1, Fin.sum_univ_eq_sum_range (fun m => (if m = n - 1 - i.val then w v m else 0) -
      (if m = n - i.val then w v m else 0)) n, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  have h2 : n - 1 - i.val ∈ range n := by simp; omega
  rw [if_pos h2]
  congr 1
  split_ifs with h3
  · rfl
  · exact (w_ge v (by simp at h3; omega)).symm

theorem sq (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    ((A n ^ 2) *ᵥ v) i = (w v i.val - w v (i.val + 1)) -
      (if i.val = 0 then 0 else w v (i.val - 1) - w v i.val) := by
  have hi := i.isLt
  rw [pow_two, ← Matrix.mulVec_mulVec, mv]
  have e1 : w (A n *ᵥ v) (n - 1 - i.val) = w v i.val - w v (i.val + 1) := by
    have h : n - 1 - i.val < n := by omega
    have a : n - 1 - (n - 1 - i.val) = i.val := by omega
    have b : n - (n - 1 - i.val) = i.val + 1 := by omega
    rw [w_lt _ h, mv]
    simp only [a, b]
  have e2 : w (A n *ᵥ v) (n - i.val) =
      if i.val = 0 then 0 else w v (i.val - 1) - w v i.val := by
    split_ifs with h0
    · exact w_ge _ (by omega)
    · have h : n - i.val < n := by omega
      have a : n - 1 - (n - i.val) = i.val - 1 := by omega
      have b : n - (n - i.val) = i.val := by omega
      rw [w_lt _ h, mv]
      simp only [a, b]
  rw [e1, e2]

theorem part1 (n k : ℕ) (v : Fin n → ℝ) (_hk : 1 ≤ k) (_hkn : k + 1 ≤ n)
    (hv : ∀ i : Fin n, k ≤ i.val → v i = 0) (i : Fin n) (hi : k + 1 ≤ i.val) :
    ((A n ^ 2) *ᵥ v) i = 0 := by
  have hw : ∀ m, k ≤ m → w v m = 0 := by
    intro m hm
    by_cases h : m < n
    · rw [w_lt v h]
      exact hv _ hm
    · exact w_ge v (by omega)
  rw [sq, hw _ (by omega), hw _ (by omega), if_neg (by omega), hw _ (by omega)]
  simp

theorem q_facts (α : ℝ) (hα : 0 < α) :
    0 < q α ∧ q α < 1 ∧ 1 - (2 + α) * q α + q α ^ 2 = 0 ∧
      ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t := by
  have hD : (0 : ℝ) ≤ (2 + α) ^ 2 - 4 := by nlinarith
  have hs2 : Real.sqrt ((2 + α) ^ 2 - 4) ^ 2 = (2 + α) ^ 2 - 4 := Real.sq_sqrt hD
  have hs1 : Real.sqrt ((2 + α) ^ 2 - 4) < 2 + α := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hs3 : α < Real.sqrt ((2 + α) ^ 2 - 4) := by
    rw [Real.lt_sqrt hα.le]
    nlinarith
  have h0 : 0 < q α := by
    unfold q
    linarith
  have h1 : q α < 1 := by
    unfold q
    linarith
  have hq : 1 - (2 + α) * q α + q α ^ 2 = 0 := by
    unfold q
    linear_combination (1 / 4 : ℝ) * hs2
  refine ⟨h0, h1, hq, ?_⟩
  intro t ht
  have h : (t - q α) * (t + q α - (2 + α)) = 0 := by linear_combination ht - hq
  rcases mul_eq_zero.mp h with h | h <;> linarith

theorem res (n : ℕ) (α : ℝ) (hα : 0 < α) (m : ℕ) (hm : m < n) :
    (w (yhat n α) m - w (yhat n α) (m + 1)) -
        (if m = 0 then 0 else w (yhat n α) (m - 1) - w (yhat n α) m) + α * w (yhat n α) m =
      (if m = 0 then 1 else 0) + (if m + 1 = n then q α ^ (n + 1) / (1 - q α) else 0) := by
  obtain ⟨_, hq1, hq, _⟩ := q_facts α hα
  have hne : 1 - q α ≠ 0 := by linarith
  have hW : ∀ j, j < n → w (yhat n α) j = q α ^ (j + 1) / (1 - q α) := by
    intro j hj
    rw [w_lt _ hj]
    rfl
  rcases m with _ | j
  · by_cases h : 0 + 1 = n
    · subst h
      rw [hW 0 (by omega), w_ge _ (by omega)]
      simp only [if_true]
      field_simp
      linear_combination (-1 : ℝ) * hq
    · rw [hW 0 (by omega), hW 1 (by omega), if_neg h]
      simp only [if_true]
      field_simp
      linear_combination (-1 : ℝ) * hq
  · by_cases h : j + 1 + 1 = n
    · subst h
      rw [hW (j + 1) (by omega), w_ge _ (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl, Nat.add_sub_cancel, hW j (by omega)]
      field_simp
      linear_combination (-(q α ^ (j + 1))) * hq
    · rw [hW (j + 1) (by omega), hW (j + 1 + 1) (by omega), if_neg (by omega), if_neg (by omega),
        if_neg h, Nat.add_sub_cancel, hW j (by omega)]
      field_simp
      linear_combination (-(q α ^ (j + 1))) * hq

theorem A_transpose (n : ℕ) : (A n)ᵀ = A n := by
  ext i j
  simp [A, Matrix.transpose_apply, add_comm]

theorem quad (n : ℕ) (α : ℝ) (z : Fin n → ℝ) :
    z ⬝ᵥ ((A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z) =
      (A n *ᵥ z) ⬝ᵥ (A n *ᵥ z) + α * (z ⬝ᵥ z) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, pow_two, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, A_transpose]

theorem self_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

theorem ker (n : ℕ) (α : ℝ) (hα : 0 < α) (z : Fin n → ℝ)
    (hz : (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = 0) : z = 0 := by
  have h := quad n α z
  rw [hz, dotProduct_zero] at h
  have h1 := self_nonneg (A n *ᵥ z)
  have h2 := self_nonneg z
  have h3 : z ⬝ᵥ z = 0 := by nlinarith
  exact dotProduct_self_eq_zero.mp h3

theorem part2 (n : ℕ) (α : ℝ) (hn : 0 < n) (hα : 0 < α) :
    ∃ y : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y = e1 n ∧
      (∀ z : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = e1 n → z = y) ∧
      Real.sqrt (∑ i, (yhat n α i - y i) ^ 2) ≤ q α ^ (n + 1) / (α * (1 - q α)) := by
  obtain ⟨hq0, hq1, hq, _⟩ := q_facts α hα
  set M : Matrix (Fin n) (Fin n) ℝ := A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ) with hM
  have hinj : Function.Injective M.mulVec := by
    intro a b hab
    have : M *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hab
    exact sub_eq_zero.mp (ker n α hα _ this)
  have hsurj : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨y, hy⟩ := hsurj (e1 n)
  refine ⟨y, hy, fun z hz => hinj (hz.trans hy.symm), ?_⟩
  set r : ℝ := q α ^ (n + 1) / (1 - q α) with hr
  have hr0 : 0 ≤ r := div_nonneg (pow_nonneg hq0.le _) (by linarith)
  set d : Fin n → ℝ := yhat n α - y with hd
  have hMd : M *ᵥ d = fun i => if i.val + 1 = n then r else 0 := by
    rw [hd, Matrix.mulVec_sub, hy]
    funext i
    have h := res n α hα i.val i.isLt
    rw [Pi.sub_apply, hM, Matrix.add_mulVec, Pi.add_apply, sq, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [w_lt _ i.isLt] at h ⊢
    unfold e1
    simp only [Fin.eta] at h ⊢
    linarith
  have hlast : d ⬝ᵥ (M *ᵥ d) = r * d ⟨n - 1, by omega⟩ := by
    rw [hMd]
    unfold dotProduct
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · have : n - 1 + 1 = n := by omega
      simp [this, mul_comm]
    · intro b _ hb
      have : b.val + 1 ≠ n := by
        intro h
        apply hb
        ext
        simp
        omega
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hquad := quad n α d
  rw [← hM, hlast] at hquad
  have hS : d ⬝ᵥ d = ∑ i, (yhat n α i - y i) ^ 2 := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [hd, Pi.sub_apply]
    ring
  rw [← hS]
  have hS0 := self_nonneg d
  have hA0 := self_nonneg (A n *ᵥ d)
  have hdl : d ⟨n - 1, by omega⟩ ≤ Real.sqrt (d ⬝ᵥ d) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [hS]
    have := Finset.single_le_sum (f := fun i => (yhat n α i - y i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))
    simpa [hd] using this
  have hss : Real.sqrt (d ⬝ᵥ d) * Real.sqrt (d ⬝ᵥ d) = d ⬝ᵥ d := Real.mul_self_sqrt hS0
  have hs0 := Real.sqrt_nonneg (d ⬝ᵥ d)
  have htar : q α ^ (n + 1) / (α * (1 - q α)) = r / α := by
    rw [hr]
    have : 1 - q α ≠ 0 := by linarith
    field_simp
  rw [htar, le_div_iff₀ hα]
  by_contra hcon
  rw [not_le] at hcon
  have hpos : 0 < Real.sqrt (d ⬝ᵥ d) := by
    by_contra h
    have : Real.sqrt (d ⬝ᵥ d) = 0 := le_antisymm (not_lt.mp h) hs0
    rw [this] at hcon
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hdl hr0, mul_lt_mul_of_pos_right hcon hpos]

theorem main_proof : type_of% @OMA.S_arxiv_1912_07481.main :=
  ⟨part1, fun n α hn hα => ⟨q_facts α hα, part2 n α hn hα⟩⟩

end OMA.P_arxiv_1912_07481

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07481.main :=
  OMA.P_arxiv_1912_07481.main_proof
