import OMAStatements.S_arxiv_2607_06434
import Mathlib

-- Lemmas 3.4 and 3.5 of arXiv:2607.06434. Multiplication by a generator g of the units of ZMod p
-- is a single cycle on the p - 1 nonzero residues, hence odd. Translations are squares of
-- translations, hence even, so the sign of x ↦ a * x + b is the sign of multiplication by a,
-- a character of the cyclic unit group that is -1 on g, hence 1 exactly on the squares. The
-- matrix diag(g, 1) acts on the projective line as multiplication by g fixing infinity.

namespace OMA.Proof_arxiv_2607_06434

open Equiv OMA.S_arxiv_2607_06434

/-- Multiplication by a unit, as a homomorphism to permutations. -/
def mulHom (p : ℕ) : (ZMod p)ˣ →* Perm (ZMod p) := MulAction.toPermHom (ZMod p)ˣ (ZMod p)

theorem mulHom_apply {p : ℕ} (a : (ZMod p)ˣ) (x : ZMod p) : mulHom p a x = a * x := rfl

theorem sign_gen {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ u, u ∈ Subgroup.zpowers g) : Perm.sign (mulHom p g) = -1 := by
  have hp1 : p.Prime := Fact.out
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hg1 : g ≠ 1 := by
    intro h
    have hall : ∀ u : (ZMod p)ˣ, u = 1 := by
      intro u
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      rw [← hk, h, one_zpow]
    have : Fintype.card (ZMod p)ˣ ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    have := hp1.two_le
    omega
  have hfix : ∀ y : ZMod p, mulHom p g y ≠ y ↔ y ≠ 0 := by
    intro y
    rw [mulHom_apply]
    constructor
    · rintro h rfl
      exact h (mul_zero _)
    · intro hy h
      have h2 : ((g : ZMod p) - 1) * y = 0 := by rw [sub_mul, h, one_mul, sub_self]
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact hg1 (Units.ext (sub_eq_zero.mp h3))
      · exact hy h3
  have hcyc : (mulHom p g).IsCycle := by
    rw [Perm.isCycle_iff_sameCycle (x := (1 : ZMod p)) ((hfix 1).mpr one_ne_zero)]
    intro y
    rw [hfix]
    constructor
    · rintro ⟨i, hi⟩ rfl
      rw [← map_zpow, mulHom_apply, mul_one] at hi
      exact (g ^ i).ne_zero hi
    · intro hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 y hy))
      refine ⟨k, ?_⟩
      rw [← map_zpow, mulHom_apply, mul_one, hk]
      rfl
  have hsupp : (mulHom p g).support = Finset.univ.erase 0 := by
    ext y
    simp [Perm.mem_support, hfix]
  rw [hcyc.sign, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card]
  have hodd : Odd p := hp1.odd_of_ne_two hp
  obtain ⟨m, hm⟩ := hodd
  have : p - 1 = 2 * m := by omega
  rw [this, pow_mul]
  simp

theorem sign_affine {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : (ZMod p)ˣ) (b : ZMod p) :
    Perm.sign (affinePerm a b) = Perm.sign (mulHom p a) := by
  have hp1 : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq hp1 Nat.prime_two).mp this)
  have hdecomp : affinePerm a b
      = Equiv.addRight (b / 2) * Equiv.addRight (b / 2) * mulHom p a := by
    ext x
    simp only [affinePerm, Perm.mul_apply, mulHom_apply, Equiv.coe_addRight, Equiv.coe_fn_mk]
    field_simp
    ring
  rw [hdecomp, map_mul, map_mul, Int.units_mul_self, one_mul]

theorem sign_one_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : (ZMod p)ˣ) :
    Perm.sign (mulHom p a) = 1 ↔ IsSquare a := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hs := sign_gen hp g hg
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
    rw [map_zpow, map_zpow, hs] at h
    rcases Int.even_or_odd k with ⟨m, hm⟩ | hk
    · exact ⟨g ^ m, by rw [hm, zpow_add]⟩
    · rw [hk.neg_one_zpow] at h
      exact absurd h (by decide)
  · rintro ⟨r, rfl⟩
    rw [map_mul, map_mul, Int.units_mul_self]

end OMA.Proof_arxiv_2607_06434

open Equiv OMA.S_arxiv_2607_06434 OMA.Proof_arxiv_2607_06434 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06434.main := by
  intro p _ hp
  refine ⟨fun a b => ?_, ?_⟩
  · rw [Perm.mem_alternatingGroup, sign_affine hp, sign_one_iff hp]
  · classical
    intro hle
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hs := sign_gen hp g hg
    let D : GL (Fin 2) (ZMod p) :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(g : ZMod p), 0; 0, 1]
        (by simp [Matrix.det_fin_two])
    have hD := hle ⟨D, rfl⟩
    rw [Perm.mem_alternatingGroup] at hD
    have key : Perm.sign (MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p)) D)
        = Perm.sign (Equiv.optionCongr (mulHom p g)) := by
      refine Perm.sign_eq_sign_of_equiv _ _ (Equiv.refl _) ?_
      intro x
      cases x with
      | infty =>
        show D • (OnePoint.infty : OnePoint (ZMod p)) = _
        rw [OnePoint.smul_infty_eq_ite]
        simp [D]
        rfl
      | coe k =>
        show D • (k : OnePoint (ZMod p)) = _
        rw [OnePoint.smul_some_eq_ite]
        simp [D]
        rfl
    rw [key, Equiv.optionCongr_sign, hs] at hD
    exact absurd hD (by decide)
