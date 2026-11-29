import OMAStatements.S_arxiv_2209_12103
import Mathlib

-- Theorem 3.2 of arXiv:2209.12103, combinatorial part. A triangle gives nonzero x, z with
-- (x + z)^3 = x^3 + z^3, so 3 x z (x + z) = 0, impossible for p ≠ 3. A common neighbour of u ≠ v
-- is determined by a root x of a quadratic with leading coefficient 3 d (d the first coordinate
-- of v - u, which is nonzero); two distinct roots sum to d, so there are at most two.

open OMA.S_arxiv_2209_12103 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12103.main := by
  intro p hpf hp
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_three).mp h')
  have key : ∀ u w : ZMod p × ZMod p, (cubicCayley p).Adj u w ↔
      ∃ x : ZMod p, x ≠ 0 ∧ w - u = (x, x ^ 3) := fun u w => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
    obtain ⟨x, hx, hx'⟩ := (key _ _).mp hab
    obtain ⟨y, hy, hy'⟩ := (key _ _).mp hac
    obtain ⟨z, hz, hz'⟩ := (key _ _).mp hbc
    have e : c - a = (b - a) + (c - b) := by abel
    rw [hx', hy', hz'] at e
    have e1 : y = x + z := congrArg Prod.fst e
    have e2 : y ^ 3 = x ^ 3 + z ^ 3 := congrArg Prod.snd e
    have : 3 * x * z * y = 0 := by
      rw [e1] at e2 ⊢
      linear_combination e2
    simp [h3, hx, hy, hz] at this
  · intro u v huv
    by_contra hcon
    rw [not_le, Set.two_lt_ncard_iff] at hcon
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hcon
    set d := (v - u).1 with hd
    have hd0 : d ≠ 0 := by
      intro h0
      obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := ha
      have e : v - u = (a - u) - (a - v) := by abel
      rw [hx', hy'] at e
      have e1 : d = x - y := congrArg Prod.fst e
      have exy : x = y := by rw [h0] at e1; exact sub_eq_zero.mp e1.symm
      apply huv
      have : v - u = 0 := by rw [e, exy]; simp
      exact (sub_eq_zero.mp this).symm
    -- each common neighbour gives a root
    have root : ∀ w, ((cubicCayley p).Adj u w ∧ (cubicCayley p).Adj v w) →
        ∃ x : ZMod p, w = u + (x, x ^ 3) ∧
          3 * d * x ^ 2 - 3 * d ^ 2 * x + d ^ 3 = (v - u).2 := by
      rintro w ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
      refine ⟨x, by rw [← hx']; abel, ?_⟩
      have e : v - u = (w - u) - (w - v) := by abel
      rw [hx', hy'] at e
      have e1 : d = x - y := congrArg Prod.fst e
      have e2 : (v - u).2 = x ^ 3 - y ^ 3 := congrArg Prod.snd e
      have ey : y = x - d := by rw [e1]; ring
      rw [e2, ey]; ring
    obtain ⟨x, rfl, hx⟩ := root a ha
    obtain ⟨y, rfl, hy⟩ := root b hb
    obtain ⟨z, rfl, hz⟩ := root c hc
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have hxz : x ≠ z := fun h => hac (by rw [h])
    have hyz : y ≠ z := fun h => hbc (by rw [h])
    have sum : ∀ s t : ZMod p, s ≠ t →
        3 * d * s ^ 2 - 3 * d ^ 2 * s + d ^ 3 = (v - u).2 →
        3 * d * t ^ 2 - 3 * d ^ 2 * t + d ^ 3 = (v - u).2 → s + t = d := by
      intro s t hst hs ht
      have : 3 * d * ((s - t) * (s + t - d)) = 0 := by linear_combination hs - ht
      have h2 : s + t - d = 0 := by
        simpa [h3, hd0, sub_ne_zero.mpr hst] using this
      exact sub_eq_zero.mp h2
    have s1 := sum x y hxy hx hy
    have s2 := sum x z hxz hx hz
    exact hyz (add_left_cancel (s1.trans s2.symm))
  · intro u
    have hset : {w | (cubicCayley p).Adj u w} =
        (fun x : ZMod p => u + (x, x ^ 3)) '' ({0}ᶜ : Set (ZMod p)) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, key]
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, by rw [← h]; abel⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by abel⟩
    have hinj : Function.Injective (fun x : ZMod p => u + (x, x ^ 3)) := by
      intro x y h
      exact congrArg Prod.fst (add_left_cancel h)
    rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_compl, Set.ncard_singleton,
      Nat.card_eq_fintype_card, ZMod.card]
