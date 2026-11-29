import OMAStatements.S_arxiv_2008_13423
import Mathlib

-- Lemma 4.1 of arXiv:2008.13423. Every element of G is a * b with a in A and b in B. An element x
-- of N_A(H ∩ A) sends h = a * b in H to (x a x⁻¹) * ([x, b] * b), which lies in H; conversely an
-- element a * b of N_G(H) has b in H, so a normalizes H and (A being normal) also H ∩ A.

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13423.main := by
  intro G _ A B H hA hdisj hsup hBH hcomm
  have hdec : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
    intro g
    have hg : g ∈ ((A ⊔ B : Subgroup G) : Set G) := by rw [hsup]; trivial
    rw [Subgroup.normal_mul] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    exact ⟨a, ha, b, hb, rfl⟩
  -- elements of N_A(H ∩ A) conjugate H into H
  have hconj : ∀ x ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A, ∀ h ∈ H,
      x * h * x⁻¹ ∈ H := by
    intro x hx h hh
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec h
    have hbH : b ∈ H := hBH hb
    have haH : a ∈ H := by
      have := H.mul_mem hh (H.inv_mem hbH)
      simpa using this
    have h1 : x * a * x⁻¹ ∈ H ⊓ A :=
      (Subgroup.mem_normalizer_iff.mp hx.1 a).mp ⟨haH, ha⟩
    have h2 : x * b * x⁻¹ * b⁻¹ * b ∈ H := H.mul_mem (hcomm x hx b hb) hbH
    have h3 := H.mul_mem h1.1 h2
    have e : x * a * x⁻¹ * (x * b * x⁻¹ * b⁻¹ * b) = x * (a * b) * x⁻¹ := by group
    rwa [e] at h3
  have hNle : Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A ≤
      Subgroup.normalizer (H : Set G) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro h
    refine ⟨hconj x hx h, fun hh => ?_⟩
    have := hconj x⁻¹ (Subgroup.inv_mem _ hx) _ hh
    simpa [mul_assoc] using this
  have hBle : B ≤ Subgroup.normalizer (H : Set G) := hBH.trans Subgroup.le_normalizer
  have hBA : B ≤ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) := by
    intro b hb
    rw [Subgroup.mem_normalizer_iff]
    intro k
    rw [Subgroup.mem_inf, Subgroup.mem_inf, ← Subgroup.mem_normalizer_iff.mp (hBle hb) k,
      hA.mem_comm_iff, inv_mul_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [Subgroup.mem_normalizer_iff]
    intro n
    rw [Subgroup.mem_inf, Subgroup.mem_inf]
    have hb' := Subgroup.le_normalizer (hBA hb)
    rw [← Subgroup.mem_normalizer_iff.mp hb' n, hA.mem_comm_iff, inv_mul_cancel_left]
  · exact le_bot_iff.mp (hdisj ▸ inf_le_inf_right B inf_le_right)
  · apply le_antisymm
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
      have haN : a ∈ Subgroup.normalizer (H : Set G) := by
        have := Subgroup.mul_mem _ hx (Subgroup.inv_mem _ (hBle hb))
        simpa using this
      have haK : a ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) := by
        rw [Subgroup.mem_normalizer_iff]
        intro k
        rw [Subgroup.mem_inf, Subgroup.mem_inf, ← Subgroup.mem_normalizer_iff.mp haN k,
          hA.mem_comm_iff, inv_mul_cancel_left]
      exact Subgroup.mul_mem_sup (Subgroup.mem_inf.mpr ⟨haK, ha⟩) hb
    · exact sup_le hNle hBle
