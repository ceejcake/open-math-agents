import OMAStatements.S_arxiv_2511_16403
import Mathlib

-- Lemma 1.1.5 of arXiv:2511.16403. Take F the field with q^(p-1) elements; p divides q^(p-1)-1, so
-- the unit group has an element g of order p. Multiplication by powers of g gives an action of
-- C_p on the additive group of F in which every nontrivial element has no nonzero fixed point,
-- and this makes C_p a Frobenius complement in the semidirect product.

open OMA.S_arxiv_2511_16403 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16403.main := by
  intro p q hp hq hpq
  classical
  have := Fact.mk hq
  have := Fact.mk hp
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  let F := GaloisField q (p - 1)
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q ^ (p - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q (p - 1) hp1
  have hdvd : p ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units, hcard]
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 (Ne.symm hpq)
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).1 h.symm
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hgp : g ^ p = 1 := by
    have h := pow_orderOf_eq_one g
    rwa [hg] at h
  let ψ : Multiplicative (ZMod p) →* Fˣ :=
    MonoidHom.mk' (fun d => g ^ (Multiplicative.toAdd d).val) (by
      intro a b
      simp only [toAdd_mul, ZMod.val_add, ← pow_add]
      conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) p,
        pow_add, pow_mul, hgp, one_pow, mul_one])
  have hψ : ∀ d : Multiplicative (ZMod p), d ≠ 1 → ψ d ≠ 1 := by
    intro d hd h
    apply hd
    have h1 : g ^ (Multiplicative.toAdd d).val = 1 := h
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hg] at h2
    have h3 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _)
    have h4 : Multiplicative.toAdd d = 0 := (ZMod.val_eq_zero _).1 h3
    exact Multiplicative.toAdd.injective h4
  let φ : Multiplicative (ZMod p) →* MulAut (Multiplicative F) :=
    MonoidHom.mk' (fun d => AddEquiv.toMultiplicative (DistribMulAction.toAddAut Fˣ F (ψ d)))
      (by intro a b; rw [map_mul, map_mul]; rfl)
  have hφ : ∀ d (x : Multiplicative F),
      φ d x = Multiplicative.ofAdd (((ψ d : Fˣ) : F) * Multiplicative.toAdd x) := fun d x => rfl
  have hfix : ∀ d (x : Multiplicative F), d ≠ 1 → φ d x = x → x = 1 := by
    intro d x hd hx
    rw [hφ] at hx
    have h1 : ((ψ d : Fˣ) : F) * Multiplicative.toAdd x = Multiplicative.toAdd x :=
      congrArg Multiplicative.toAdd hx
    have h2 : (((ψ d : Fˣ) : F) - 1) * Multiplicative.toAdd x = 0 := by rw [sub_mul, h1]; simp
    have h3 : ((ψ d : Fˣ) : F) - 1 ≠ 0 := fun h => hψ d hd (Units.ext (sub_eq_zero.1 h))
    have h4 : Multiplicative.toAdd x = 0 := (mul_eq_zero.1 h2).resolve_left h3
    exact Multiplicative.toAdd.injective h4
  refine ⟨Multiplicative F, inferInstance, inferInstance, φ, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Multiplicative.toAdd.injective
    have : CharP F q := inferInstance
    simp [toAdd_pow, CharP.cast_eq_zero]
  · intro h
    have hm : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) :
        Multiplicative F ⋊[φ] Multiplicative (ZMod p)) ∈
        (SemidirectProduct.inr : Multiplicative (ZMod p) →* _ ⋊[φ] _).range := ⟨_, rfl⟩
    rw [h, Subgroup.mem_bot] at hm
    have h1 := congrArg SemidirectProduct.right hm
    simp only [SemidirectProduct.right_inr, SemidirectProduct.one_right] at h1
    exact one_ne_zero (Multiplicative.ofAdd.injective h1)
  · intro h
    have hm : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) :
        Multiplicative F ⋊[φ] Multiplicative (ZMod p)) ∈
        (SemidirectProduct.inr : Multiplicative (ZMod p) →* _ ⋊[φ] _).range := by
      rw [h]; trivial
    obtain ⟨c, hc⟩ := hm
    have h1 := congrArg SemidirectProduct.left hc
    simp only [SemidirectProduct.left_inr, SemidirectProduct.left_inl] at h1
    exact one_ne_zero (Multiplicative.ofAdd.injective h1.symm)
  · rintro x hx _ ⟨d, rfl⟩ ⟨e, he⟩
    by_contra hd
    have hd' : d ≠ 1 := fun h => hd (by rw [h, map_one])
    have h1 := congrArg SemidirectProduct.left he
    simp only [SemidirectProduct.left_inr, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.mul_right, SemidirectProduct.right_inr, map_one, mul_one] at h1
    have h2 : φ d x.left = x.left := by
      have h3 : x.left * (φ d) (x.left)⁻¹ = 1 := by
        rw [h1, ← MulAut.mul_apply, ← map_mul, mul_comm x.right d, mul_inv_cancel_right]
      rw [map_inv] at h3
      exact (mul_inv_eq_one.1 h3).symm
    have h4 := hfix d x.left hd' h2
    apply hx
    refine ⟨x.right, ?_⟩
    ext
    · simp [h4]
    · simp
