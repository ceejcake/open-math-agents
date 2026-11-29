import OMAStatements.S_arxiv_2302_14043

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14043.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ g ω γ x xh h
    refine ⟨?_, ?_⟩
    · intro k xs
      have h1 := (h k).1
      have e1 : x (k + 1) - xs = (x k - xs) - ω • g k (xh k) := by rw [h1]; abel
      have e2 : x (k + 1) - xh k = (x k - xh k) - ω • g k (xh k) := by rw [h1]; abel
      have e3 : xh k - xs = (x k - xs) - (x k - xh k) := by abel
      have e4 : xh k - x k = -(x k - xh k) := by abel
      rw [e1, e2, e3, e4, norm_neg]
      generalize x k - xs = a
      generalize x k - xh k = b
      generalize g k (xh k) = c
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm a c, real_inner_comm b c]
      ring
    · intro k
      have a := (h k).2
      have b := (h (k + 1)).1
      have c := (h (k + 1)).2
      rw [c, b, a, smul_sub]
      abel
  · intro L μ δ ω hL hμ hδ hω hωL
    have hωL' : ω * L ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hωL
      linarith
    have h0 : 0 ≤ ω * L := by positivity
    have h1 : ω * μ ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left hμ hω) hωL'
    have h2 : (ω * L) ^ 2 ≤ 1 / 16 := by nlinarith
    have h3 : 0 ≤ ω ^ 2 * δ := by positivity
    constructor <;> nlinarith
