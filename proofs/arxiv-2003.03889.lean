import OMAStatements.S_arxiv_2003_03889
import Mathlib

-- Lemmas 3.6, 3.10 and 3.12 of arXiv:2003.03889. The image of D and the M-orthogonal complement
-- of o both have dimension s - 1 and the first lies in the second, so they agree; everything else
-- is direct computation with F u = u - (<o, u>_M / <o, o>_M) o.

namespace OMA.Proof_arxiv_2003_03889

open Matrix OMA.S_arxiv_2003_03889

theorem main_proof : ∀ (s : ℕ) (D M : Matrix (Fin s) (Fin s) ℝ) (tL tR : Fin s → ℝ),
    IsSBP D M tL tR → NullspaceConsistent D →
    Set.BijOn (fun v => D *ᵥ v) {v | tL ⬝ᵥ v = 0} (Set.range fun v => D *ᵥ v) ∧
    ∀ o : Fin s → ℝ, o ≠ 0 → adjoint M D *ᵥ o = 0 →
      (filter M o * filter M o = filter M o ∧
        M * filter M o = (filter M o)ᵀ * M ∧
        (∀ u, filter M o *ᵥ u = u ↔ u ∈ Set.range fun v => D *ᵥ v) ∧
        ∀ u, 0 ≤ u ⬝ᵥ M *ᵥ (filter M o *ᵥ u)) ∧
      ∀ J : (Fin s → ℝ) → (Fin s → ℝ), (∀ v, tL ⬝ᵥ v = 0 → J (D *ᵥ v) = v) →
        (∀ f, D *ᵥ J (filter M o *ᵥ f) = filter M o *ᵥ f) ∧
        ∀ (u₀ : ℝ) (f u : Fin s → ℝ),
          u = u₀ • 1 + J (filter M o *ᵥ f) → D *ᵥ u = filter M o *ᵥ f := by
  intro s D M tL tR hSBP hD
  obtain ⟨hM, -, hD1, hL1, -⟩ := hSBP
  have hMT : Mᵀ = M := by
    have := hM.isHermitian
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  have hker : ∀ v, D *ᵥ v = 0 → ∃ c : ℝ, v = c • 1 := by
    intro v hv
    have hv' : v ∈ LinearMap.ker D.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; exact hv
    rw [hD, Submodule.mem_span_singleton] at hv'
    obtain ⟨c, hc⟩ := hv'
    exact ⟨c, hc.symm⟩
  have hsurj : ∀ v, ∃ w, tL ⬝ᵥ w = 0 ∧ D *ᵥ w = D *ᵥ v := by
    intro v
    refine ⟨v - (tL ⬝ᵥ v) • 1, ?_, ?_⟩
    · rw [dotProduct_sub, dotProduct_smul, hL1]; simp
    · rw [mulVec_sub, mulVec_smul, hD1]; simp
  refine ⟨⟨fun v _ => ⟨v, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro v hv w hw h
    have hv0 : tL ⬝ᵥ v = 0 := hv
    have hw0 : tL ⬝ᵥ w = 0 := hw
    have h' : D *ᵥ v = D *ᵥ w := h
    obtain ⟨c, hc⟩ := hker (v - w) (by rw [mulVec_sub, h', sub_self])
    have h0 : tL ⬝ᵥ (v - w) = 0 := by rw [dotProduct_sub, hv0, hw0, sub_self]
    rw [hc, dotProduct_smul, hL1, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul] at hc
    exact sub_eq_zero.mp hc
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw, hwv⟩ := hsurj v
    exact ⟨w, hw, hwv⟩
  intro o ho hadj
  have hc : 0 < o ⬝ᵥ M *ᵥ o := by
    have := hM.dotProduct_mulVec_pos ho
    simpa using this
  set c := o ⬝ᵥ M *ᵥ o with hcdef
  -- D^T M o = 0
  have hDMo : Dᵀ *ᵥ (M *ᵥ o) = 0 := by
    have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    have h1 : M *ᵥ (adjoint M D *ᵥ o) = 0 := by rw [hadj, mulVec_zero]
    rw [adjoint, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hunit, Matrix.one_mul, ← mulVec_mulVec] at h1
    exact h1
  have hDo : ∀ v, o ⬝ᵥ M *ᵥ (D *ᵥ v) = 0 := by
    intro v
    rw [dotProduct_mulVec, ← mulVec_transpose, hMT, dotProduct_mulVec, ← mulVec_transpose, hDMo,
      zero_dotProduct]
  have hF : ∀ u, filter M o *ᵥ u = u - ((o ⬝ᵥ M *ᵥ u) / c) • o := by
    intro u
    rw [filter, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, vecMulVec_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    rw [← hcdef]
    ring
  have hphiF : ∀ u, o ⬝ᵥ M *ᵥ (filter M o *ᵥ u) = 0 := by
    intro u
    rw [hF, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← hcdef, smul_eq_mul]
    field_simp
    ring
  have hfix : ∀ u, filter M o *ᵥ u = u ↔ o ⬝ᵥ M *ᵥ u = 0 := by
    intro u
    rw [hF]
    constructor
    · intro h
      have h2 : ((o ⬝ᵥ M *ᵥ u) / c) • o = 0 := by
        have := sub_eq_self.mp h
        exact this
      rcases smul_eq_zero.mp h2 with h3 | h3
      · rcases div_eq_zero_iff.mp h3 with h4 | h4
        · exact h4
        · exact absurd h4 hc.ne'
      · exact absurd h3 ho
    · intro h
      rw [h, zero_div, zero_smul, sub_zero]
  -- the image of D is the M-orthogonal complement of o
  let phi : (Fin s → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => o ⬝ᵥ M *ᵥ u
      map_add' := by intro x y; rw [mulVec_add, dotProduct_add]
      map_smul' := by intro r x; rw [mulVec_smul, dotProduct_smul]; rfl }
  have hphi : ∀ u, phi u = o ⬝ᵥ M *ᵥ u := fun u => rfl
  have hone : (1 : Fin s → ℝ) ≠ 0 := by
    intro h
    rw [h, dotProduct_zero] at hL1
    exact zero_ne_one hL1
  have hle : LinearMap.range D.mulVecLin ≤ LinearMap.ker phi := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, hphi, mulVecLin_apply]
    exact hDo v
  have hr1 := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have hr2 := LinearMap.finrank_range_add_finrank_ker phi
  have hk1 : Module.finrank ℝ (LinearMap.ker D.mulVecLin) = 1 := by
    rw [hD]; exact finrank_span_singleton hone
  have hk2 : Module.finrank ℝ (LinearMap.range phi) = 1 := by
    have : LinearMap.range phi = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r / c) • o, ?_⟩
      rw [hphi, mulVec_smul, dotProduct_smul, ← hcdef, smul_eq_mul]
      field_simp
    rw [this, finrank_top, Module.finrank_self]
  have heq : LinearMap.range D.mulVecLin = LinearMap.ker phi :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hrange : ∀ u, o ⬝ᵥ M *ᵥ u = 0 → ∃ v, D *ᵥ v = u := by
    intro u hu
    have : u ∈ LinearMap.range D.mulVecLin := by
      rw [heq, LinearMap.mem_ker, hphi]; exact hu
    obtain ⟨v, hv⟩ := this
    exact ⟨v, by rw [← hv, mulVecLin_apply]⟩
  have hidem : filter M o * filter M o = filter M o := by
    apply Matrix.mulVec_injective
    funext u
    rw [← mulVec_mulVec]
    exact (hfix _).mpr (hphiF u)
  have hsymm : M * filter M o = (filter M o)ᵀ * M := by
    have hvv : (vecMulVec o o)ᵀ = vecMulVec o o := by
      ext i j
      simp [vecMulVec_apply, mul_comm]
    rw [filter, transpose_sub, transpose_one, transpose_smul, transpose_mul, hMT, hvv,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  refine ⟨⟨hidem, hsymm, ?_, ?_⟩, ?_⟩
  · intro u
    rw [hfix]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := hrange u h
      exact ⟨v, hv⟩
    · rintro ⟨v, rfl⟩
      exact hDo v
  · intro u
    have h1 : u ⬝ᵥ M *ᵥ (filter M o *ᵥ u)
        = (filter M o *ᵥ u) ⬝ᵥ M *ᵥ (filter M o *ᵥ u) := by
      have h2 : M *ᵥ (filter M o *ᵥ (filter M o *ᵥ u))
          = (filter M o)ᵀ *ᵥ (M *ᵥ (filter M o *ᵥ u)) := by
        rw [mulVec_mulVec, hsymm, ← mulVec_mulVec]
      conv_lhs => rw [← hidem, ← mulVec_mulVec, h2, dotProduct_mulVec, vecMul_transpose]
    rw [h1]
    have := hM.posSemidef.dotProduct_mulVec_nonneg (filter M o *ᵥ u)
    simpa using this
  · intro J hJ
    have hDJF : ∀ f, D *ᵥ J (filter M o *ᵥ f) = filter M o *ᵥ f := by
      intro f
      obtain ⟨v, hv⟩ := hrange _ (hphiF f)
      obtain ⟨w, hw, hwv⟩ := hsurj v
      rw [← hv, ← hwv, hJ w hw]
    refine ⟨hDJF, ?_⟩
    intro u₀ f u hu
    rw [hu, mulVec_add, mulVec_smul, hD1, smul_zero, zero_add, hDJF]

end OMA.Proof_arxiv_2003_03889

open OMA.Proof_arxiv_2003_03889 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_03889.main := main_proof
