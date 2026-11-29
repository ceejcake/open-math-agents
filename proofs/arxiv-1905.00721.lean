import OMAStatements.S_arxiv_1905_00721

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00721.main := by
  intro d hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_⟩
  · intro v h0 hrec
    have hge : ∀ k, (d : ℝ) + 1 ≤ v k := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [hrec k, le_div_iff₀ (by linarith)]
        have h2 : (d : ℝ) + 1 ≤ (d : ℝ) * v k := by nlinarith
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 1) (sub_nonneg.2 h2)]
    have hstep : ∀ k, |v (k + 1) - (d : ℝ) * ((d : ℝ) + 1)|
        ≤ (1 / 2) * |v k - (d : ℝ) * ((d : ℝ) + 1)| := by
      intro k
      have hk := hge k
      have hpos : (0 : ℝ) < (d : ℝ) + 1 + v k := by linarith
      have e : v (k + 1) - (d : ℝ) * ((d : ℝ) + 1)
          = (((d : ℝ) + 1) / ((d : ℝ) + 1 + v k)) * (v k - (d : ℝ) * ((d : ℝ) + 1)) := by
        rw [hrec k]; field_simp; ring
      rw [e, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hpos]
      linarith
    have hbound : ∀ k, |v k - (d : ℝ) * ((d : ℝ) + 1)|
        ≤ (1 / 2) ^ k * |v 0 - (d : ℝ) * ((d : ℝ) + 1)| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc _ ≤ (1 / 2) * |v k - (d : ℝ) * ((d : ℝ) + 1)| := hstep k
          _ ≤ (1 / 2) * ((1 / 2) ^ k * |v 0 - (d : ℝ) * ((d : ℝ) + 1)|) := by gcongr
          _ = _ := by ring
    have hlim : Tendsto v atTop (𝓝 ((d : ℝ) * ((d : ℝ) + 1))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hz : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * |v 0 - (d : ℝ) * ((d : ℝ) + 1)|) atTop
          (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_const |v 0 - (d : ℝ) * ((d : ℝ) + 1)|
        simpa using this
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa using hbound k) hz
    refine ⟨hlim, ?_⟩
    have hne : (d : ℝ) + 1 + (d : ℝ) * ((d : ℝ) + 1) ≠ 0 := by nlinarith
    have h1 := ((tendsto_const_nhds (x := (d : ℝ) + 1)).mul hlim).div
      ((tendsto_const_nhds (x := (d : ℝ) + 1)).add hlim) hne
    have e : ((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) + 1)) / ((d : ℝ) + 1 + (d : ℝ) * ((d : ℝ) + 1))
        = (d : ℝ) := by
      field_simp; ring
    rw [e] at h1
    exact h1
  · have hf : (((d + 1).factorial : ℕ) : ℝ) = ((d : ℝ) + 1) * ((d.factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfp : (1 : ℝ) ≤ ((d.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos d
    have hfd : (d : ℝ) ≤ ((d.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.self_le_factorial d
    have hpos : (0 : ℝ) < 1 + ((d.factorial : ℕ) : ℝ) := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold OMA.S_arxiv_1905_00721.harmonicDegree
      rw [hf]
      have : ((d : ℝ) + 1) * ((d.factorial : ℕ) : ℝ) + ((d : ℝ) + 1) ≠ 0 := by nlinarith
      field_simp
      ring
    · rw [le_div_iff₀ hpos, hf]; nlinarith
    · rw [div_lt_iff₀ hpos, hf]; nlinarith
  · intro n v hn hv
    unfold OMA.S_arxiv_1905_00721.harmonicDegree
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 hv)]
