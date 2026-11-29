import OMAStatements.S_arxiv_2402_15311
import Mathlib

-- Lemma 3.2 of arXiv:2402.15311. Put w = u - v. If w is negative somewhere at time t0, let ts be
-- the last time in [0, t0] at which all w_i are nonnegative. At ts, an index with w_i > 0 stays
-- positive just after ts by continuity; an index with w_i = 0 is a minimum, so the strict
-- inequality gives a positive right derivative and w_i > 0 just after ts. So all w_i are
-- nonnegative just after ts, contradicting the choice of ts.

namespace OMA.Proof_arxiv_2402_15311

open Set Filter Topology

theorem main_proof {V : Type*} [Finite V] (N : V → Finset V) (a : ℝ → V → V → ℝ)
    (u v du dv : ℝ → V → ℝ)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ i : V, ∀ j ∈ N i, 0 ≤ a t i j)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => u s i) (du t i) (Set.Ici 0) t)
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => v s i) (dv t i) (Set.Ici 0) t)
    (hineq : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      dv t i - ∑ j ∈ N i, a t i j * (v t j - v t i) <
        du t i - ∑ j ∈ N i, a t i j * (u t j - u t i))
    (h0 : ∀ i : V, v 0 i ≤ u 0 i) :
    ∀ t : ℝ, 0 ≤ t → ∀ i : V, v t i ≤ u t i := by
  intro t0 ht0 i0
  by_contra hneg
  rw [not_le] at hneg
  -- derivative of w_i within [t, ∞)
  have hw : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => u s i - v s i) (du t i - dv t i) (Ici t) t := by
    intro t ht i
    exact ((hu t ht i).sub (hv t ht i)).mono (Ici_subset_Ici.mpr ht)
  have hcont : ∀ i : V, ContinuousOn (fun s : ℝ => u s i - v s i) (Icc 0 t0) := by
    intro i s hs
    exact (((hu s hs.1 i).sub (hv s hs.1 i)).continuousWithinAt).mono Icc_subset_Ici_self
  set S : Set ℝ := Icc 0 t0 ∩ ⋂ i : V, (fun s : ℝ => u s i - v s i) ⁻¹' Ici 0 with hS
  have hSclosed : IsClosed S := by
    have : S = ⋂ i : V, (Icc 0 t0 ∩ (fun s : ℝ => u s i - v s i) ⁻¹' Ici 0) := by
      rw [hS]
      ext x
      simp only [mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨h1, h2⟩ i
        exact ⟨h1, h2 i⟩
      · intro h
        exact ⟨(h i0).1, fun i => (h i).2⟩
    rw [this]
    exact isClosed_iInter fun i => (hcont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_refl _, ht0⟩, ?_⟩
    simp only [mem_iInter, mem_preimage, mem_Ici]
    intro i
    linarith [h0 i]
  have hbdd : BddAbove S := ⟨t0, fun x hx => hx.1.2⟩
  have hts : sSup S ∈ S := hSclosed.csSup_mem ⟨0, h0S⟩ hbdd
  set ts := sSup S with hts_def
  have hts0 : 0 ≤ ts := hts.1.1
  have htsw : ∀ i : V, 0 ≤ u ts i - v ts i := by
    intro i
    have := hts.2
    simp only [mem_iInter, mem_preimage, mem_Ici] at this
    exact this i
  have htslt : ts < t0 := by
    rcases lt_or_eq_of_le hts.1.2 with h | h
    · exact h
    · exfalso
      have := htsw i0
      rw [h] at this
      linarith
  -- each w_i is nonnegative just to the right of ts
  have hev : ∀ i : V, ∀ᶠ t in 𝓝[>] ts, 0 ≤ u t i - v t i := by
    intro i
    rcases lt_or_eq_of_le (htsw i) with hpos | hzero
    · have hc : ContinuousWithinAt (fun s : ℝ => u s i - v s i) (Ici ts) ts :=
        (hw ts hts0 i).continuousWithinAt
      have h1 : ∀ᶠ t in 𝓝[≥] ts, 0 < u t i - v t i := hc.eventually (lt_mem_nhds hpos)
      have h2 : ∀ᶠ t in 𝓝[>] ts, 0 < u t i - v t i :=
        h1.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
      exact h2.mono fun t ht => ht.le
    · have hsum : 0 ≤ ∑ j ∈ N i, a ts i j * ((u ts j - v ts j) - (u ts i - v ts i)) := by
        refine Finset.sum_nonneg fun j hj => mul_nonneg (ha ts hts0 i j hj) ?_
        rw [← hzero]
        linarith [htsw j]
      have hsplit : ∑ j ∈ N i, a ts i j * ((u ts j - v ts j) - (u ts i - v ts i)) =
          ∑ j ∈ N i, a ts i j * (u ts j - u ts i) - ∑ j ∈ N i, a ts i j * (v ts j - v ts i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hder : 0 < du ts i - dv ts i := by
        have := hineq ts hts0 i
        linarith
      have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hw ts hts0 i))
      have hIci : Ici ts \ {ts} = Ioi ts := by
        ext x
        simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
        constructor
        · rintro ⟨h1, h2⟩
          exact lt_of_le_of_ne h1 (Ne.symm h2)
        · intro h
          exact ⟨h.le, h.ne.symm⟩
      rw [hIci] at hslope
      have h1 : ∀ᶠ t in 𝓝[>] ts, 0 < slope (fun s : ℝ => u s i - v s i) ts t :=
        hslope.eventually (lt_mem_nhds hder)
      filter_upwards [h1, self_mem_nhdsWithin] with t ht htgt
      rw [slope_def_field] at ht
      have hpos : 0 < t - ts := sub_pos.mpr htgt
      have h3 : 0 < (u t i - v t i) - (u ts i - v ts i) := by
        by_contra hcon
        rw [not_lt] at hcon
        have := div_nonpos_of_nonpos_of_nonneg hcon hpos.le
        linarith
      linarith
  have hall : ∀ᶠ t in 𝓝[>] ts, ∀ i : V, 0 ≤ u t i - v t i := eventually_all.mpr hev
  have hIoc : ∀ᶠ t in 𝓝[>] ts, t ∈ Ioc ts t0 := Ioc_mem_nhdsGT htslt
  obtain ⟨t, ht1, ht2⟩ := (hall.and hIoc).exists
  have htS : t ∈ S := by
    refine ⟨⟨hts0.trans ht2.1.le, ht2.2⟩, ?_⟩
    simp only [mem_iInter, mem_preimage, mem_Ici]
    exact ht1
  have := le_csSup hbdd htS
  linarith [ht2.1]

end OMA.Proof_arxiv_2402_15311

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  exact OMA.Proof_arxiv_2402_15311.main_proof N a u v du dv ha hu hv hineq h0
