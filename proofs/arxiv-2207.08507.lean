import OMAStatements.S_arxiv_2207_08507

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507.main := by
  intro F _ _ _ hF a b ha0 hsq hne S hS himg
  have h3 : (3 : F) = 0 := by
    have h := Nat.cast_card_eq_zero F
    rw [hF] at h
    have h' : (3 : F) ^ 3 = 0 := by rw [← h]; norm_num
    exact pow_eq_zero_iff (by norm_num) |>.mp h'
  have ha13 : a ^ 13 = 1 := by
    obtain ⟨c, rfl⟩ := hsq
    have hc : c ≠ 0 := fun h => ha0 (by simp [h])
    have h := FiniteField.pow_card_sub_one_eq_one c hc
    rw [hF] at h
    rw [← h]; ring
  have hmem : ∀ x ∈ S, a * x + b ∈ S := by
    intro x hx
    rw [← himg]
    exact Finset.mem_image_of_mem _ hx
  let f : Function.End S := fun x => ⟨a * x.1 + b, hmem x.1 x.2⟩
  have hiter : ∀ (n : ℕ) (x : S),
      ((f ^ n) x).1 = a ^ n * x.1 + b * ∑ i ∈ Finset.range n, a ^ i := by
    intro n
    induction n with
    | zero => intro x; change x.1 = _; simp
    | succ n ih =>
      intro x
      rw [pow_succ']
      change a * ((f ^ n) x).1 + b = _
      rw [ih x, Finset.sum_range_succ']
      simp only [pow_succ', ← Finset.mul_sum]
      ring
  have hcard : Fintype.card S = 17 := by simpa using hS
  by_cases ha : a = 1
  · have hb : b ≠ 0 := by
      rcases hne with h | h
      · exact absurd ha h
      · exact h
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hf : f ^ 3 ^ 1 = 1 := by
      funext x
      apply Subtype.ext
      rw [pow_one, hiter 3 x]
      subst ha
      simp only [one_pow, Finset.sum_const, Finset.card_range, one_mul]
      change x.1 + b * (3 • (1 : F)) = x.1
      rw [nsmul_eq_mul, mul_one]
      push_cast
      rw [h3]; ring
    have h := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 3) (n := 1) hf
    have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨x, hx⟩ => hb ?_⟩
      have hx' : a * x.1 + b = x.1 := congrArg Subtype.val hx
      rw [ha, one_mul] at hx'
      exact add_eq_left.mp hx'
    rw [h0, hcard] at h
    exact absurd h (by decide)
  · have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have hsum : ∑ i ∈ Finset.range 13, a ^ i = 0 := by
      have h := geom_sum_mul a 13
      rw [ha13, sub_self] at h
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) ha
    have hf : f ^ 13 ^ 1 = 1 := by
      funext x
      apply Subtype.ext
      rw [pow_one, hiter 13 x, ha13, hsum]
      change _ = x.1
      simp
    have h := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 13) (n := 1) hf
    have h1 : Fintype.card (Function.fixedPoints f) ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
      have hx' : a * x.1 + b = x.1 := congrArg Subtype.val hx
      have hy' : a * y.1 + b = y.1 := congrArg Subtype.val hy
      have h : (a - 1) * (x.1 - y.1) = 0 := by linear_combination hx' - hy'
      rcases mul_eq_zero.mp h with h | h
      · exact absurd (sub_eq_zero.mp h) ha
      · exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h))
    rw [hcard] at h
    unfold Nat.ModEq at h
    omega
