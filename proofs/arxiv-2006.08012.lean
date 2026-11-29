import OMAStatements.S_arxiv_2006_08012
import Mathlib

-- Lemma 2.2 of arXiv:2006.08012. If the support S of a vertex P had more than k(n-1)+1 elements,
-- the linear map sending a vector on S to its total mass and its marginal entries (all but the last
-- entry of each marginal) would have a nonzero kernel element x. All marginals of x vanish, so
-- P + e x and P - e x lie in the polytope for small e > 0, and P is their midpoint: contradiction.

namespace OMA.Proof_arxiv_2006_08012

open Finset OMA.S_arxiv_2006_08012

theorem no_dir {n k : ℕ} {μ : Fin k → Fin n → ℝ} {P : (Fin k → Fin n) → ℝ}
    (hP : P ∈ (transportPolytope μ).extremePoints ℝ) (x : (Fin k → Fin n) → ℝ)
    (hx0 : ∀ j, P j = 0 → x j = 0) (hm : ∀ i l, marginal x i l = 0) : x = 0 := by
  by_contra hne
  obtain ⟨⟨hpos, hmar⟩, hext⟩ := hP
  obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hS : (univ.filter (fun j : Fin k → Fin n => P j ≠ 0)).Nonempty :=
    ⟨j0, by
      rw [mem_filter]
      exact ⟨mem_univ _, fun h => hj0 (hx0 _ h)⟩⟩
  obtain ⟨jm, hjm, hmin⟩ := exists_min_image _ P hS
  have hδ : 0 < P jm := lt_of_le_of_ne (hpos _) (Ne.symm (mem_filter.1 hjm).2)
  have hM : 0 < ∑ j, |x j| :=
    lt_of_lt_of_le (abs_pos.2 hj0) (single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ j0))
  have hε : 0 < P jm / ∑ j, |x j| := div_pos hδ hM
  have hb : ∀ j, P jm / (∑ j, |x j|) * |x j| ≤ P j := by
    intro j
    by_cases h : P j = 0
    · simp [hx0 j h, h]
    · have h1 : |x j| ≤ ∑ j, |x j| :=
        single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ j)
      have h2 : P jm ≤ P j := hmin j (mem_filter.2 ⟨mem_univ _, h⟩)
      calc P jm / (∑ j, |x j|) * |x j| ≤ P jm / (∑ j, |x j|) * ∑ j, |x j| :=
            mul_le_mul_of_nonneg_left h1 hε.le
        _ = P jm := div_mul_cancel₀ _ hM.ne'
        _ ≤ P j := h2
  have hmem : ∀ s : ℝ, |s| = 1 →
      (fun j => P j + s * (P jm / ∑ j, |x j|) * x j) ∈ transportPolytope μ := by
    intro s hs
    refine ⟨fun j => ?_, fun i l => ?_⟩
    · have h1 : |s * (P jm / ∑ j, |x j|) * x j| ≤ P j := by
        rw [abs_mul, abs_mul, hs, abs_of_pos hε, one_mul]
        exact hb j
      have h2 := neg_abs_le (s * (P jm / ∑ j, |x j|) * x j)
      show 0 ≤ P j + s * (P jm / ∑ j, |x j|) * x j
      linarith
    · have h1 := hm i l
      have h2 := hmar i l
      unfold marginal at h1 h2 ⊢
      rw [sum_add_distrib, ← mul_sum, h1, h2]
      ring
  have h := hext (hmem 1 (by simp)) (hmem (-1) (by simp))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring⟩
  have h3 := congrFun h j0
  simp only [one_mul, add_eq_left, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact hε.ne' h3
  · exact hj0 h3

end OMA.Proof_arxiv_2006_08012

open Finset OMA.S_arxiv_2006_08012 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hP
  rcases n with _ | m
  · have hsub : Subsingleton (Fin k → Fin 0) := ⟨fun a b => funext fun i => (a i).elim0⟩
    exact (card_le_one.2 fun a _ b _ => Subsingleton.elim a b).trans (by omega)
  · by_contra hlt
    push Not at hlt
    have hmk : (m + 1) * k - k + 1 = k * m + 1 := by
      rw [Nat.succ_mul, Nat.add_sub_cancel, Nat.mul_comm]
    rw [hmk] at hlt
    let S : Finset (Fin k → Fin (m + 1)) := univ.filter (fun j => P j ≠ 0)
    let B : ({j // j ∈ S} → ℝ) →ₗ[ℝ] (Option (Fin k × Fin m) → ℝ) :=
      { toFun := fun x o => o.elim (∑ j, x j)
          (fun il => ∑ j : {j // j ∈ S}, if j.1 il.1 = il.2.castSucc then x j else 0)
        map_add' := by
          intro x y
          ext o
          cases o with
          | none => simp [sum_add_distrib]
          | some il =>
            simp only [Option.elim_some, Pi.add_apply, ← sum_add_distrib]
            exact sum_congr rfl fun j _ => by split_ifs <;> simp
        map_smul' := by
          intro c x
          ext o
          cases o with
          | none => simp [mul_sum]
          | some il =>
            simp only [Option.elim_some, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
            exact sum_congr rfl fun j _ => by split_ifs <;> simp }
    have hker : LinearMap.ker B ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe]
      exact hlt
    obtain ⟨x, hxk, hxne⟩ := (Submodule.ne_bot_iff _).1 hker
    rw [LinearMap.mem_ker] at hxk
    let y : (Fin k → Fin (m + 1)) → ℝ := fun j => if h : j ∈ S then x ⟨j, h⟩ else 0
    have hy0 : ∀ j, j ∉ S → y j = 0 := fun j h => dif_neg h
    have hyS : ∀ j : {j // j ∈ S}, y j.1 = x j := fun j => by
      show (if h : j.1 ∈ S then x ⟨j.1, h⟩ else 0) = x j
      rw [dif_pos j.2]
    have key : ∀ (p : (Fin k → Fin (m + 1)) → Prop) [DecidablePred p],
        ∑ j ∈ univ.filter p, y j = ∑ j : {j // j ∈ S}, if p j.1 then x j else 0 := by
      intro p _
      rw [sum_filter, ← sum_subset (subset_univ S)
        (fun j _ hj => by rw [hy0 j hj, ite_self]),
        ← sum_coe_sort S (fun j => if p j then y j else 0)]
      exact sum_congr rfl fun j _ => by rw [hyS]
    have htot : ∑ j, y j = 0 := by
      have h1 := key (fun _ => True)
      have h2 := congrFun hxk none
      simp only [filter_true, if_true] at h1
      rw [h1]
      exact h2
    have hcast : ∀ (i : Fin k) (l : Fin m), marginal y i l.castSucc = 0 := by
      intro i l
      have h2 := congrFun hxk (some (i, l))
      unfold marginal
      rw [key (fun j => j i = l.castSucc)]
      exact h2
    have hmarg : ∀ i l, marginal y i l = 0 := by
      intro i l
      induction l using Fin.lastCases with
      | cast l => exact hcast i l
      | last =>
        have h1 : ∑ l : Fin (m + 1), marginal y i l = ∑ j, y j :=
          sum_fiberwise univ (fun j : Fin k → Fin (m + 1) => j i) y
        rw [Fin.sum_univ_castSucc, htot, sum_eq_zero (fun l _ => hcast i l), zero_add] at h1
        exact h1
    have hy : y = 0 := OMA.Proof_arxiv_2006_08012.no_dir hP y
      (fun j hj => hy0 j (fun hjS => (mem_filter.1 hjS).2 hj)) hmarg
    apply hxne
    funext j
    rw [← hyS j, hy]
    rfl
