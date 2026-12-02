import OMAStatements.S_oeis_a320260

/-!
# Sun's parity conjecture for A320260

For a prime `p = 4m + 3` and `0 ≤ r ≤ 2m + 1`, the residue of `j(j+1)` with `j = 2m + 1 - r` is
the residue of `r² - (m + 1)`, so `T p` counts the non-inversions of `r ↦ (r² - (m+1)) mod p`.
We compare this order with the order of the folded squares `r ↦ min(r² mod p, p - r² mod p)`,
a permutation of `0..2m+1`. A Zolotarev-style product shows that the sign of the folded squares
is `∏ (a² + c²)`, whose value is fixed by counting the pairs with `a² + c²` a non-residue
(a Jacobi sum computation). The pairs on which the two orders disagree are counted by
cutting the squares at `m + 1` and at `p / 2`; the resulting class-number-like terms cancel
modulo two after the doubling permutation `z ↦ ±2z`.

Reference: F. Petrov and Z.-W. Sun, Proof of some conjectures involving quadratic residues,
arXiv:1907.12981, Theorem 1.3(i); Z.-W. Sun, arXiv:1809.07766, (1.6).
-/

namespace A320260
open Finset
open scoped Classical

/-- Ordered pairs `a < c` of elements of `S`. -/
def pairs (S : Finset ℕ) : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun x => x.1 < x.2

theorem mem_pairs {S : Finset ℕ} {x : ℕ × ℕ} : x ∈ pairs S ↔ x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 < x.2 := by
  simp [pairs, and_assoc]

theorem card_xor {α : Type*} (s : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    ((s.filter P).card + (s.filter Q).card) % 2 = (s.filter fun x => ¬(P x ↔ Q x)).card % 2 := by
  simp only [card_filter]
  have h : ∀ x ∈ s, ((if P x then 1 else 0) + (if Q x then 1 else 0) : ℕ) =
      (if ¬(P x ↔ Q x) then 1 else 0) + 2 * (if P x ∧ Q x then 1 else 0) := by
    intro x _; by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]
  rw [← sum_add_distrib, sum_congr rfl h, sum_add_distrib, ← mul_sum]; omega

/-- Reindexing a product over pairs through an injective map, for a symmetric factor. -/
theorem prod_pairs_image {M : Type*} [CommMonoid M] (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f S) (g : ℕ → ℕ → M) (hg : ∀ u v, g u v = g v u) :
    ∏ x ∈ pairs S, g (f x.1) (f x.2) = ∏ x ∈ pairs (S.image f), g x.1 x.2 := by
  apply prod_bij (fun x _ => (min (f x.1) (f x.2), max (f x.1) (f x.2)))
  · rintro ⟨a, c⟩ h
    rw [mem_pairs] at h ⊢
    obtain ⟨ha, hc, hac⟩ := h
    have hne : f a ≠ f c := fun e => hac.ne (hf ha hc e)
    refine ⟨?_, ?_, min_lt_max.mpr hne⟩
    · rcases min_choice (f a) (f c) with h | h <;> rw [h] <;> exact mem_image_of_mem f ‹_›
    · rcases max_choice (f a) (f c) with h | h <;> rw [h] <;> exact mem_image_of_mem f ‹_›
  · rintro ⟨a, c⟩ h ⟨a', c'⟩ h' e
    rw [mem_pairs] at h h'
    obtain ⟨ha, hc, hac⟩ := h
    obtain ⟨ha', hc', hac'⟩ := h'
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨e1, e2⟩ := e
    rcases le_total (f a) (f c) with h1 | h1 <;> rcases le_total (f a') (f c') with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] at e1 e2
    · exact ⟨hf ha ha' e1, hf hc hc' e2⟩
    · have := hf ha hc' e1; have := hf hc ha' e2; omega
    · have := hf hc ha' e1; have := hf ha hc' e2; omega
    · exact ⟨hf ha ha' e2, hf hc hc' e1⟩
  · rintro ⟨u, v⟩ h
    rw [mem_pairs] at h
    obtain ⟨hu, hv, huv⟩ := h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    rcases lt_trichotomy a c with h | h | h
    · exact ⟨(a, c), mem_pairs.mpr ⟨ha, hc, h⟩, by simp [min_eq_left huv.le, max_eq_right huv.le]⟩
    · subst h; exact absurd huv (lt_irrefl _)
    · exact ⟨(c, a), mem_pairs.mpr ⟨hc, ha, h⟩, by simp [min_eq_right huv.le, max_eq_left huv.le]⟩
  · rintro ⟨a, c⟩ _
    rcases le_total (f a) (f c) with h1 | h1
    · simp [min_eq_left h1, max_eq_right h1]
    · simp [min_eq_right h1, max_eq_left h1, hg]

theorem sum_pairs_image {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f S) (g : ℕ → ℕ → M) (hg : ∀ u v, g u v = g v u) :
    ∑ x ∈ pairs S, g (f x.1) (f x.2) = ∑ x ∈ pairs (S.image f), g x.1 x.2 := by
  apply sum_bij (fun x _ => (min (f x.1) (f x.2), max (f x.1) (f x.2)))
  · rintro ⟨a, c⟩ h
    rw [mem_pairs] at h ⊢
    obtain ⟨ha, hc, hac⟩ := h
    have hne : f a ≠ f c := fun e => hac.ne (hf ha hc e)
    refine ⟨?_, ?_, min_lt_max.mpr hne⟩
    · rcases min_choice (f a) (f c) with h | h <;> rw [h] <;> exact mem_image_of_mem f ‹_›
    · rcases max_choice (f a) (f c) with h | h <;> rw [h] <;> exact mem_image_of_mem f ‹_›
  · rintro ⟨a, c⟩ h ⟨a', c'⟩ h' e
    rw [mem_pairs] at h h'
    obtain ⟨ha, hc, hac⟩ := h
    obtain ⟨ha', hc', hac'⟩ := h'
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨e1, e2⟩ := e
    rcases le_total (f a) (f c) with h1 | h1 <;> rcases le_total (f a') (f c') with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] at e1 e2
    · exact ⟨hf ha ha' e1, hf hc hc' e2⟩
    · have := hf ha hc' e1; have := hf hc ha' e2; omega
    · have := hf hc ha' e1; have := hf ha hc' e2; omega
    · exact ⟨hf ha ha' e2, hf hc hc' e1⟩
  · rintro ⟨u, v⟩ h
    rw [mem_pairs] at h
    obtain ⟨hu, hv, huv⟩ := h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    rcases lt_trichotomy a c with h | h | h
    · exact ⟨(a, c), mem_pairs.mpr ⟨ha, hc, h⟩, by simp [min_eq_left huv.le, max_eq_right huv.le]⟩
    · subst h; exact absurd huv (lt_irrefl _)
    · exact ⟨(c, a), mem_pairs.mpr ⟨hc, ha, h⟩, by simp [min_eq_right huv.le, max_eq_left huv.le]⟩
  · rintro ⟨a, c⟩ _
    rcases le_total (f a) (f c) with h1 | h1
    · simp [min_eq_left h1, max_eq_right h1]
    · simp [min_eq_right h1, max_eq_left h1, hg]

theorem card_pairs_image (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f S)
    (P : ℕ → ℕ → Prop) (hP : ∀ u v, P u v ↔ P v u) :
    ((pairs S).filter fun x => P (f x.1) (f x.2)).card =
      ((pairs (S.image f)).filter fun x => P x.1 x.2).card := by
  simp only [card_filter]
  exact sum_pairs_image S f hf (fun u v => if P u v then 1 else 0) (fun u v => by simp [hP u v])

/-- Zolotarev-style sign identity for a permutation of `S`. -/
theorem zolotarev {R : Type*} [CommRing R] (S : Finset ℕ) (σ : ℕ → ℕ) (hσ : Set.InjOn σ S)
    (himg : S.image σ = S) (F : ℕ → R) :
    ∏ x ∈ pairs S, (F (σ x.2) - F (σ x.1)) =
      (-1) ^ ((pairs S).filter fun x => σ x.2 < σ x.1).card * ∏ x ∈ pairs S, (F x.2 - F x.1) := by
  have h : ∀ x ∈ pairs S, F (σ x.2) - F (σ x.1) = (if σ x.2 < σ x.1 then -1 else 1) *
      (F (max (σ x.1) (σ x.2)) - F (min (σ x.1) (σ x.2))) := by
    intro x _
    split_ifs with h1
    · rw [max_eq_left h1.le, min_eq_right h1.le]; ring
    · rw [max_eq_right (not_lt.mp h1), min_eq_left (not_lt.mp h1)]; ring
  rw [prod_congr rfl h, prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
  congr 1
  have := prod_pairs_image S σ hσ (fun u v => F (max u v) - F (min u v))
    (fun u v => by rw [max_comm, min_comm])
  rw [this, himg]
  apply prod_congr rfl
  intro x hx
  have := (mem_pairs.mp hx).2.2
  rw [max_eq_right this.le, min_eq_left this.le]

section Facts
variable {p : ℕ} [Fact p.Prime]

theorem isSq_iff (a : ZMod p) : IsSquare a ↔ quadraticChar (ZMod p) a ≠ -1 := by
  rw [Ne, quadraticChar_neg_one_iff_not_isSquare, not_not]

theorem chi_neg_one (h4 : p % 4 = 3) : quadraticChar (ZMod p) (-1) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr (by rw [ZMod.exists_sq_eq_neg_one_iff]; omega)

theorem isSq_neg (h4 : p % 4 = 3) {x : ZMod p} (hx : x ≠ 0) : IsSquare (-x) ↔ ¬IsSquare x := by
  rw [isSq_iff, isSq_iff, show -x = -1 * x by ring, map_mul, chi_neg_one h4]
  rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

theorem isSq_mul {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x * y) ↔ (IsSquare x ↔ IsSquare y) := by
  rw [isSq_iff, isSq_iff, isSq_iff, map_mul]
  rcases quadraticChar_dichotomy hx with h | h <;> rcases quadraticChar_dichotomy hy with h' | h' <;>
    rw [h, h'] <;> norm_num

theorem isSq_sq_mul {a : ZMod p} (ha : a ≠ 0) (x : ZMod p) : IsSquare (a ^ 2 * x) ↔ IsSquare x := by
  rw [isSq_iff, isSq_iff, map_mul, quadraticChar_sq_one' ha, one_mul]

theorem euler {x : ZMod p} (hx : x ≠ 0) : x ^ (p / 2) = if IsSquare x then 1 else -1 := by
  split_ifs with h
  · exact (ZMod.euler_criterion p hx).mp h
  · rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with h' | h'
    · exact absurd ((ZMod.euler_criterion p hx).mpr h') h
    · exact h'

theorem cast_ne_zero {x : ℕ} (h0 : 0 < x) (hx : x < p) : (x : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd h0 h; omega

theorem cast_inj {x y : ℕ} (hx : x < p) (hy : y < p) (h : (x : ZMod p) = y) : x = y := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- `x` is a square modulo `p`. -/
def E (p x : ℕ) : Prop := IsSquare ((x : ℕ) : ZMod p)

theorem E_zero : E p 0 := ⟨0, by simp⟩

theorem E_sub (h4 : p % 4 = 3) {x : ℕ} (h0 : 0 < x) (hx : x < p) : E p (p - x) ↔ ¬E p x := by
  unfold E; rw [Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub]
  exact isSq_neg h4 (cast_ne_zero h0 hx)

end Facts

section Setup
variable {p m : ℕ} [Fact p.Prime]

def sq (p r : ℕ) : ℕ := r * r % p
def sh (m x : ℕ) : ℕ := if x < m + 1 then x + (3 * m + 2) else x - (m + 1)
def fold (m x : ℕ) : ℕ := if x ≤ 2 * m + 1 then x else 4 * m + 3 - x
def S (m : ℕ) : Finset ℕ := range (2 * m + 2)
noncomputable def V (p : ℕ) : Finset ℕ := (range p).filter (E p)

theorem sq_lt (hp : 0 < p) (r : ℕ) : sq p r < p := Nat.mod_lt _ hp

theorem cast_sq (r : ℕ) : ((sq p r : ℕ) : ZMod p) = (r : ZMod p) ^ 2 := by
  rw [sq, ZMod.natCast_mod]; push_cast; ring

theorem E_sq (r : ℕ) : E p (sq p r) := ⟨r, by rw [cast_sq]; ring⟩

theorem hp0 (hpm : p = 4 * m + 3) : (4 * (m : ZMod p) + 3) = 0 := by
  have : ((4 * m + 3 : ℕ) : ZMod p) = 0 := by rw [← hpm]; exact ZMod.natCast_self p
  push_cast at this; exact this

theorem sq_inj (hpm : p = 4 * m + 3) {r s : ℕ} (hr : r ≤ 2 * m + 1) (hs : s ≤ 2 * m + 1)
    (h : sq p r = sq p s) : r = s := by
  have h2 : (r : ZMod p) ^ 2 = (s : ZMod p) ^ 2 := by rw [← cast_sq, ← cast_sq, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · exact cast_inj (by omega) (by omega) h3
  · have : ((r + s : ℕ) : ZMod p) = 0 := by push_cast; rw [h3]; ring
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases Nat.eq_zero_or_pos (r + s) with h4 | h4
    · omega
    · have := Nat.le_of_dvd h4 this; omega

theorem mem_V {x : ℕ} : x ∈ V p ↔ x < p ∧ E p x := by simp [V]

theorem image_sq (hpm : p = 4 * m + 3) : (S m).image (sq p) = V p := by
  ext x
  simp only [mem_image, S, mem_range, mem_V]
  constructor
  · rintro ⟨r, -, rfl⟩; exact ⟨sq_lt (by omega) r, E_sq r⟩
  · rintro ⟨hx, y, hy⟩
    have hv := ZMod.val_lt y
    have hyc : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
    by_cases hle : y.val ≤ 2 * m + 1
    · refine ⟨y.val, by omega, cast_inj (sq_lt (by omega) _) hx ?_⟩
      rw [cast_sq, hyc, hy]; ring
    · refine ⟨p - y.val, by omega, cast_inj (sq_lt (by omega) _) hx ?_⟩
      rw [cast_sq, Nat.cast_sub hv.le, ZMod.natCast_self, hyc, hy]; ring

theorem fold_inj (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) {u v : ℕ} (hu : u ∈ V p) (hv : v ∈ V p)
    (h : fold m u = fold m v) : u = v := by
  rw [mem_V] at hu hv
  unfold fold at h
  split_ifs at h with h1 h2 h2
  · exact h
  · have hh := (E_sub h4 (x := v) (by omega) hv.1).mp (by rw [show p - v = u by omega]; exact hu.2)
    exact absurd hv.2 hh
  · have hh := (E_sub h4 (x := u) (by omega) hu.1).mp (by rw [show p - u = v by omega]; exact hv.2)
    exact absurd hu.2 hh
  · omega

theorem sh_lt (hpm : p = 4 * m + 3) {x : ℕ} (hx : x < p) : sh m x < p := by
  unfold sh; split_ifs <;> omega

theorem cast_sh (hpm : p = 4 * m + 3) (x : ℕ) : ((sh m x : ℕ) : ZMod p) = (x : ZMod p) - (m + 1) := by
  have h0 := hp0 hpm (p := p)
  unfold sh; split_ifs with h
  · push_cast; linear_combination h0
  · rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem key (hpm : p = 4 * m + 3) {j : ℕ} (hj : j ≤ 2 * m + 1) :
    j * (j + 1) % p = sh m (sq p (2 * m + 1 - j)) := by
  apply cast_inj (Nat.mod_lt _ (by omega)) (sh_lt hpm (sq_lt (by omega) _))
  rw [ZMod.natCast_mod, cast_sh hpm, cast_sq, Nat.cast_sub hj]; push_cast
  linear_combination ((j : ZMod p) - m) * hp0 hpm

theorem T_eq (hpm : p = 4 * m + 3) : OMA.S_oeis_a320260.T p =
    ((pairs (S m)).filter fun x => sh m (sq p x.1) < sh m (sq p x.2)).card := by
  have k0 := key hpm (p := p) (j := 0) (by omega)
  simp only [zero_mul, Nat.zero_mod, Nat.sub_zero] at k0
  unfold OMA.S_oeis_a320260.T
  apply card_nbij' (fun x => (2 * m + 1 - x.2, 2 * m + 1 - x.1))
    (fun x => (2 * m + 1 - x.2, 2 * m + 1 - x.1))
  · rintro ⟨j, k⟩ h
    simp only [coe_filter, mem_product, mem_Ioo, Set.mem_setOf_eq] at h
    simp only [coe_filter, mem_pairs, S, mem_range, Set.mem_setOf_eq]
    obtain ⟨⟨⟨hj0, hjp⟩, hk0, hkp⟩, hjk, h2k, hlt⟩ := h
    rw [← key hpm (by omega), ← key hpm (by omega)]
    exact ⟨⟨by omega, by omega, by omega⟩, hlt⟩
  · rintro ⟨a, c⟩ h
    simp only [coe_filter, mem_pairs, S, mem_range, Set.mem_setOf_eq] at h
    simp only [coe_filter, mem_product, mem_Ioo, Set.mem_setOf_eq]
    obtain ⟨⟨ha, hc, hac⟩, hlt⟩ := h
    have hcn : c ≠ 2 * m + 1 := by rintro rfl; rw [← k0] at hlt; omega
    rw [key hpm (j := 2 * m + 1 - c) (by omega), key hpm (j := 2 * m + 1 - a) (by omega),
      show 2 * m + 1 - (2 * m + 1 - c) = c by omega, show 2 * m + 1 - (2 * m + 1 - a) = a by omega]
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, hlt⟩
  · rintro ⟨j, k⟩ h
    simp only [coe_filter, mem_product, mem_Ioo, Set.mem_setOf_eq] at h
    simp only [Prod.mk.injEq]; omega
  · rintro ⟨a, c⟩ h
    simp only [coe_filter, mem_pairs, S, mem_range, Set.mem_setOf_eq] at h
    simp only [Prod.mk.injEq]; omega

theorem fold_le (hpm : p = 4 * m + 3) {x : ℕ} (hx : x < p) : fold m x ≤ 2 * m + 1 := by
  unfold fold; split_ifs <;> omega

theorem Pi_inj (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    Set.InjOn (fun r => fold m (sq p r)) (S m) := by
  intro r hr s hs h
  simp only [S, coe_range, Set.mem_Iio] at hr hs
  have hV : ∀ t, sq p t ∈ V p := fun t => mem_V.mpr ⟨sq_lt (by omega) t, E_sq t⟩
  exact sq_inj hpm (by omega) (by omega) (fold_inj h4 hpm (hV r) (hV s) h)

theorem Pi_image (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    (S m).image (fun r => fold m (sq p r)) = S m := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨r, -, rfl⟩ := mem_image.mp hx
    simp only [S, mem_range]; have := fold_le hpm (sq_lt (p := p) (by omega) r); omega
  · rw [card_image_of_injOn (Pi_inj h4 hpm)]

theorem cast_Pi_sq (hpm : p = 4 * m + 3) (r : ℕ) :
    ((fold m (sq p r) : ℕ) : ZMod p) ^ 2 = (r : ZMod p) ^ 4 := by
  unfold fold; split_ifs with h
  · rw [cast_sq]; ring
  · rw [Nat.cast_sub (by have := sq_lt (p := p) (by omega) r; omega)]
    have : ((4 * m + 3 : ℕ) : ZMod p) = 0 := by rw [← hpm]; exact ZMod.natCast_self p
    rw [this, cast_sq]; ring

theorem swap_iff {a b c d : ℕ} (h1 : a ≠ b) (h2 : c ≠ d) :
    (¬((a < b) ↔ (c < d))) ↔ ¬((b < a) ↔ (d < c)) := by omega

/-- The flip predicate between the shifted order and the folded order. -/
def phi (m u v : ℕ) : Prop := ¬((sh m u < sh m v) ↔ (fold m u < fold m v))

theorem flips (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    ((pairs (S m)).filter fun x => ¬((sh m (sq p x.1) < sh m (sq p x.2)) ↔
      (fold m (sq p x.1) < fold m (sq p x.2)))).card =
    ((pairs (V p)).filter fun x => phi m x.1 x.2).card := by
  have hV : ∀ t, sq p t ∈ V p := fun t => mem_V.mpr ⟨sq_lt (by omega) t, E_sq t⟩
  have hinj : Set.InjOn (sq p) (S m) := by
    intro r hr s hs h
    simp only [S, coe_range, Set.mem_Iio] at hr hs
    exact sq_inj hpm (by omega) (by omega) h
  have := card_pairs_image (S m) (sq p) hinj (fun u v => phi m (min u v) (max u v))
    (fun u v => by rw [min_comm, max_comm])
  rw [image_sq hpm] at this
  convert this using 2
  · apply filter_congr
    rintro ⟨a, c⟩ hx
    obtain ⟨ha, hc, hac⟩ := mem_pairs.mp hx
    simp only [S, mem_range] at ha hc
    have hne : sq p a ≠ sq p c := fun e => hac.ne (sq_inj hpm (by omega) (by omega) e)
    have hfne : fold m (sq p a) ≠ fold m (sq p c) := fun e => hne (fold_inj h4 hpm (hV a) (hV c) e)
    have hsne : sh m (sq p a) ≠ sh m (sq p c) := by
      have := sq_lt (p := p) (by omega) a; have := sq_lt (p := p) (by omega) c
      unfold sh; split_ifs <;> omega
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [phi, min_eq_left h.le, max_eq_right h.le]
    · simp only [phi, min_eq_right h.le, max_eq_left h.le]
      exact swap_iff hsne hfne
  · apply filter_congr
    rintro ⟨u, v⟩ hx
    have := (mem_pairs.mp hx).2.2
    simp only [min_eq_left this.le, max_eq_right this.le]

theorem parity (h2 : (-1 : ZMod p) ≠ 1) {a b : ℕ} (h : (-1 : ZMod p) ^ a = (-1) ^ b) :
    a % 2 = b % 2 := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
    rw [ha.neg_one_pow, hb.neg_one_pow] at h
  · rw [Nat.even_iff] at ha hb; omega
  · exact absurd h.symm h2
  · exact absurd h h2
  · rw [Nat.odd_iff] at ha hb; omega

theorem inv_parity (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    ((pairs (S m)).filter fun x => fold m (sq p x.2) < fold m (sq p x.1)).card % 2 =
    ((pairs (S m)).filter fun x => ¬IsSquare ((x.1 : ZMod p) ^ 2 + (x.2 : ZMod p) ^ 2)).card % 2 := by
  haveI : Fact (2 < p) := ⟨by omega⟩
  have hZ := zolotarev (S m) (fun r => fold m (sq p r)) (Pi_inj h4 hpm) (Pi_image h4 hpm)
    (fun x => (x : ZMod p) ^ 2)
  simp only [cast_Pi_sq hpm] at hZ
  have hsplit : ∀ x ∈ pairs (S m), ((x.2 : ZMod p) ^ 4 - (x.1 : ZMod p) ^ 4) =
      ((x.2 : ZMod p) ^ 2 - (x.1 : ZMod p) ^ 2) * ((x.1 : ZMod p) ^ 2 + (x.2 : ZMod p) ^ 2) :=
    fun x _ => by ring
  rw [prod_congr rfl hsplit, prod_mul_distrib, mul_comm] at hZ
  have hne : ∏ x ∈ pairs (S m), ((x.2 : ZMod p) ^ 2 - (x.1 : ZMod p) ^ 2) ≠ 0 := by
    rw [prod_ne_zero_iff]
    rintro ⟨a, c⟩ hx h
    obtain ⟨ha, hc, hac⟩ := mem_pairs.mp hx
    simp only [S, mem_range] at ha hc
    rw [sub_eq_zero, ← cast_sq, ← cast_sq] at h
    have := sq_inj hpm (by omega) (by omega) (cast_inj (sq_lt (by omega) _) (sq_lt (by omega) _) h)
    omega
  have hPr := mul_right_cancel₀ hne hZ
  -- hPr : ∏ (a^2 + c^2) = (-1)^inv
  have hpow : (∏ x ∈ pairs (S m), ((x.1 : ZMod p) ^ 2 + (x.2 : ZMod p) ^ 2)) ^ (p / 2) =
      ∏ x ∈ pairs (S m), ((x.1 : ZMod p) ^ 2 + (x.2 : ZMod p) ^ 2) := by
    rw [hPr, ← pow_mul, mul_comm, pow_mul, show p / 2 = 2 * m + 1 by omega,
      (odd_two_mul_add_one m).neg_one_pow]
  rw [← prod_pow] at hpow
  have heul : ∀ x ∈ pairs (S m), ((x.1 : ZMod p) ^ 2 + (x.2 : ZMod p) ^ 2) ^ (p / 2) =
      if ¬IsSquare ((x.1 : ZMod p) ^ 2 + (x.2 : ZMod p) ^ 2) then -1 else 1 := by
    rintro ⟨a, c⟩ hx
    obtain ⟨ha, hc, hac⟩ := mem_pairs.mp hx
    simp only [S, mem_range] at ha hc
    have hc0 : ((c : ℕ) : ZMod p) ^ 2 ≠ 0 := pow_ne_zero _ (cast_ne_zero (by omega) (by omega))
    have hnz : ((a : ℕ) : ZMod p) ^ 2 + (c : ZMod p) ^ 2 ≠ 0 := by
      intro h
      have h' : ((a : ℕ) : ZMod p) ^ 2 = -((c : ZMod p) ^ 2) := by linear_combination h
      exact (isSq_neg h4 hc0).mp (h' ▸ ⟨(a : ZMod p), by ring⟩) ⟨(c : ZMod p), by ring⟩
    rw [euler hnz]; split_ifs <;> simp_all
  rw [prod_congr rfl heul, prod_ite, prod_const, prod_const_one, mul_one, hPr] at hpow
  exact (parity ZMod.neg_one_ne_one hpow).symm

theorem half (hpm : p = 4 * m + 3) (Q : ZMod p → Prop) [DecidablePred Q] (hQ : ∀ t, Q (-t) ↔ Q t) (h0 : ¬Q 0) :
    (univ.filter Q).card = 2 * ((S m).filter fun c : ℕ => Q (c : ZMod p)).card := by
  set A := (S m).filter fun c : ℕ => Q (c : ZMod p)
  have hA : ∀ c ∈ A, c ≤ 2 * m + 1 := fun c hc => by
    simp only [A, mem_filter, S, mem_range] at hc; omega
  have e : univ.filter Q = A.image (fun c : ℕ => (c : ZMod p)) ∪ A.image (fun c : ℕ => -(c : ZMod p)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, A, S, mem_range]
    constructor
    · intro ht
      have hv := ZMod.val_lt t
      have hyc : ((t.val : ℕ) : ZMod p) = t := ZMod.natCast_zmod_val t
      by_cases hle : t.val ≤ 2 * m + 1
      · exact Or.inl ⟨t.val, ⟨by omega, by rwa [hyc]⟩, hyc⟩
      · have hc : ((p - t.val : ℕ) : ZMod p) = -t := by
          rw [Nat.cast_sub hv.le, ZMod.natCast_self, hyc, zero_sub]
        exact Or.inr ⟨p - t.val, ⟨by omega, by rw [hc, hQ]; exact ht⟩, by rw [hc, neg_neg]⟩
    · rintro (⟨c, ⟨-, hc⟩, rfl⟩ | ⟨c, ⟨-, hc⟩, rfl⟩)
      · exact hc
      · rwa [hQ]
  rw [e, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, two_mul]
  · intro c hc c' hc' h
    exact cast_inj (by have := hA c hc; omega) (by have := hA c' hc'; omega) (neg_inj.mp h)
  · intro c hc c' hc' h
    exact cast_inj (by have := hA c hc; omega) (by have := hA c' hc'; omega) h
  · rw [disjoint_left]
    rintro t ht ht'
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    obtain ⟨c', hc', h⟩ := mem_image.mp ht'
    have h1 := hA c hc; have h2 := hA c' hc'
    have : ((c' + c : ℕ) : ZMod p) = 0 := by push_cast; rw [← h]; ring
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases Nat.eq_zero_or_pos (c' + c) with h3 | h3
    · have hc0 : c = 0 := by omega
      subst hc0
      simp only [A, mem_filter, Nat.cast_zero] at hc
      exact h0 hc.2
    · have := Nat.le_of_dvd h3 this; omega

theorem scale {a : ZMod p} (ha : a ≠ 0) :
    (univ.filter fun t : ZMod p => ¬IsSquare (a ^ 2 + t ^ 2)).card =
    (univ.filter fun t : ZMod p => ¬IsSquare (1 + t ^ 2)).card := by
  apply card_nbij' (fun t => a⁻¹ * t) (fun s => a * s)
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    rwa [← isSq_sq_mul ha, show a ^ 2 * (1 + (a⁻¹ * t) ^ 2) = a ^ 2 + t ^ 2 by field_simp]
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs ⊢
    rwa [show a ^ 2 + (a * s) ^ 2 = a ^ 2 * (1 + s ^ 2) by ring, isSq_sq_mul ha]
  · intro t _; simp only; field_simp
  · intro s _; simp only; field_simp

theorem char_sum (h4 : p % 4 = 3) :
    ∑ t : ZMod p, quadraticChar (ZMod p) (1 + t ^ 2) = -1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  set χ := quadraticChar (ZMod p)
  have h1 : ∑ t : ZMod p, χ (1 + t ^ 2) = ∑ s : ZMod p, (χ s + 1) * χ (1 + s) := by
    have : ∀ t : ZMod p, χ (1 + t ^ 2) = ∑ s : ZMod p, if t ^ 2 = s then χ (1 + s) else 0 := by
      intro t; rw [sum_ite_eq]; simp
    rw [sum_congr rfl fun t _ => this t, sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← quadraticChar_card_sqrts hF s, Set.toFinset_setOf]
  have h2 : ∑ s : ZMod p, χ (1 + s) = 0 := by
    rw [Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) (fun s => χ (1 + s)) (fun s => χ s) (fun s => rfl)]
    exact quadraticChar_sum_zero hF
  have h3 : ∑ s : ZMod p, χ s * χ (1 + s) = -1 := by
    rw [← Fintype.sum_equiv (Equiv.neg (ZMod p)) (fun x => χ (-x) * χ (1 + -x)) _ (fun x => rfl)]
    have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF) (F := ZMod p)
    rw [(quadraticChar_isQuadratic (ZMod p)).inv, jacobiSum] at hJ
    have : ∀ x : ZMod p, χ (-x) * χ (1 + -x) = χ (-1) * (χ x * χ (1 - x)) := by
      intro x; rw [show -x = -1 * x by ring, map_mul, show 1 + -1 * x = 1 - x by ring]; ring
    rw [sum_congr rfl fun x _ => this x, ← mul_sum, hJ, chi_neg_one h4]; norm_num
  rw [h1]
  simp only [add_mul, one_mul, sum_add_distrib, h2, h3, add_zero]

theorem Zc (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    (univ.filter fun t : ZMod p => ¬IsSquare (1 + t ^ 2)).card = 2 * m + 2 := by
  have hs := char_sum h4 (p := p)
  have hpt : ∀ t : ZMod p, quadraticChar (ZMod p) (1 + t ^ 2) =
      if ¬IsSquare (1 + t ^ 2) then -1 else 1 := by
    intro t
    have hnz : (1 : ZMod p) + t ^ 2 ≠ 0 := by
      intro h
      have h' : t ^ 2 = -1 := by linear_combination h
      exact (by rw [ZMod.exists_sq_eq_neg_one_iff]; omega : ¬IsSquare (-1 : ZMod p)) (h' ▸ ⟨t, by ring⟩)
    split_ifs with h
    · exact (quadraticChar_one_iff_isSquare hnz).mpr h
    · exact quadraticChar_neg_one_iff_not_isSquare.mpr h
  rw [sum_congr rfl fun t _ => hpt t, sum_ite, sum_const, sum_const] at hs
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (ZMod p)))
    (fun t : ZMod p => ¬IsSquare (1 + t ^ 2))
  rw [card_univ, ZMod.card] at hc
  simp only [nsmul_eq_mul, mul_neg, mul_one] at hs
  have hc' : ((univ.filter fun t : ZMod p => ¬IsSquare (1 + t ^ 2)).card : ℤ) +
      ((univ.filter fun t : ZMod p => ¬¬IsSquare (1 + t ^ 2)).card : ℤ) = 4 * m + 3 := by
    exact_mod_cast hc.trans hpm
  omega

theorem row (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) {a : ℕ} (h0 : 0 < a) (ha : a < p) :
    ((S m).filter fun c : ℕ => ¬IsSquare ((a : ZMod p) ^ 2 + (c : ZMod p) ^ 2)).card = m + 1 := by
  have hh := half hpm (fun t : ZMod p => ¬IsSquare ((a : ZMod p) ^ 2 + t ^ 2))
    (fun t => by simp only [neg_sq]) (by simp only [not_not]; exact ⟨(a : ZMod p), by ring⟩)
  rw [scale (cast_ne_zero h0 ha), Zc h4 hpm] at hh
  omega

theorem M_count (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    2 * ((pairs (S m)).filter fun x => ¬IsSquare ((x.1 : ZMod p) ^ 2 + (x.2 : ZMod p) ^ 2)).card
      + (if IsSquare (2 : ZMod p) then 0 else 2 * m + 1) = (2 * m + 1) * (m + 1) := by
  set Q : ℕ × ℕ → Prop := fun x => ¬IsSquare ((x.1 : ZMod p) ^ 2 + (x.2 : ZMod p) ^ 2) with hQ
  have hS0 : ((S m).filter fun a => ¬a = 0).card = 2 * m + 1 := by
    rw [filter_ne', card_erase_of_mem (by simp [S])]; simp [S]
  have total : ((S m ×ˢ S m).filter Q).card = (2 * m + 1) * (m + 1) := by
    rw [card_filter, sum_product]
    have : ∀ a ∈ S m, (∑ c ∈ S m, if Q (a, c) then 1 else 0) = if a = 0 then 0 else m + 1 := by
      intro a ha
      simp only [S, mem_range] at ha
      rw [← card_filter]
      split_ifs with h0
      · subst h0
        rw [card_eq_zero, filter_eq_empty_iff]
        intro c _
        simp only [hQ, Nat.cast_zero, not_not]
        exact ⟨(c : ZMod p), by ring⟩
      · exact row h4 hpm (by omega) (by omega)
    rw [sum_congr rfl this, sum_ite, sum_const_zero, sum_const, smul_eq_mul, zero_add, hS0]
  have split : ((S m ×ˢ S m).filter Q).card = ((S m ×ˢ S m).filter fun x => x.1 < x.2 ∧ Q x).card +
      ((S m ×ˢ S m).filter fun x => x.2 < x.1 ∧ Q x).card +
      ((S m ×ˢ S m).filter fun x => x.1 = x.2 ∧ Q x).card := by
    simp only [card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hM : (pairs (S m)).filter Q = (S m ×ˢ S m).filter fun x => x.1 < x.2 ∧ Q x := by
    unfold pairs; rw [filter_filter]
  have hswap : ((S m ×ˢ S m).filter fun x => x.2 < x.1 ∧ Q x).card =
      ((S m ×ˢ S m).filter fun x => x.1 < x.2 ∧ Q x).card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨a, c⟩ h
      simp only [coe_filter, mem_product, Set.mem_setOf_eq, Prod.swap_prod_mk, hQ] at h ⊢
      rw [add_comm]; tauto
    · rintro ⟨a, c⟩ h
      simp only [coe_filter, mem_product, Set.mem_setOf_eq, Prod.swap_prod_mk, hQ] at h ⊢
      rw [add_comm]; tauto
    · intro x _; simp
    · intro x _; simp
  have hdiag : ((S m ×ˢ S m).filter fun x => x.1 = x.2 ∧ Q x).card =
      if IsSquare (2 : ZMod p) then 0 else 2 * m + 1 := by
    have e : ((S m ×ˢ S m).filter fun x => x.1 = x.2 ∧ Q x).card =
        ((S m).filter fun a => ¬a = 0 ∧ ¬IsSquare (2 : ZMod p)).card := by
      apply card_nbij' (fun x => x.1) (fun a => (a, a))
      · rintro ⟨a, c⟩ h
        simp only [coe_filter, mem_product, Set.mem_setOf_eq, hQ, S, mem_range] at h ⊢
        obtain ⟨⟨ha, -⟩, rfl, hq⟩ := h
        refine ⟨ha, ?_, ?_⟩
        · rintro rfl; apply hq; exact ⟨0, by simp⟩
        · intro h2; apply hq
          have ha0 : ((a : ℕ) : ZMod p) ≠ 0 :=
            cast_ne_zero (Nat.pos_of_ne_zero (by rintro rfl; apply hq; exact ⟨0, by simp⟩)) (by omega)
          rw [show ((a : ℕ) : ZMod p) ^ 2 + (a : ZMod p) ^ 2 = (a : ZMod p) ^ 2 * 2 by ring, isSq_sq_mul ha0]
          exact h2
      · intro a h
        simp only [coe_filter, mem_product, Set.mem_setOf_eq, hQ, S, mem_range] at h ⊢
        obtain ⟨ha, h0, h2⟩ := h
        refine ⟨⟨ha, ha⟩, by simp, ?_⟩
        rw [show ((a : ℕ) : ZMod p) ^ 2 + (a : ZMod p) ^ 2 = (a : ZMod p) ^ 2 * 2 by ring,
          isSq_sq_mul (cast_ne_zero (by omega) (by omega))]
        exact h2
      · rintro ⟨a, c⟩ h
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at h
        simp [h.2.1]
      · intro a _; rfl
    rw [e]
    split_ifs with h2
    · simp [h2]
    · simpa [h2] using hS0
  rw [split, hswap, hdiag, ← hM] at total
  simp only [hQ] at total
  omega

def g (m z : ℕ) : ℕ := if z ≤ m then 2 * z else 4 * m + 3 - 2 * z

theorem double_card (P : ℕ → Prop) [DecidablePred P] :
    ((Icc 1 (2 * m + 1)).filter fun z => P (g m z)).card = ((Icc 1 (2 * m + 1)).filter P).card := by
  have hb : ∀ z, 1 ≤ z → z ≤ 2 * m + 1 → 1 ≤ g m z ∧ g m z ≤ 2 * m + 1 := by
    intro z h1 h2; unfold g; split_ifs <;> omega
  let h : ℕ → ℕ := fun y => if y % 2 = 0 then y / 2 else (4 * m + 3 - y) / 2
  have hhg : ∀ z, 1 ≤ z → z ≤ 2 * m + 1 → h (g m z) = z := by
    intro z h1 h2; simp only [h, g]; split_ifs <;> omega
  have hgh : ∀ y, 1 ≤ y → y ≤ 2 * m + 1 → g m (h y) = y := by
    intro y h1 h2; simp only [h, g]; split_ifs <;> omega
  have hhb : ∀ y, 1 ≤ y → y ≤ 2 * m + 1 → 1 ≤ h y ∧ h y ≤ 2 * m + 1 := by
    intro y h1 h2; simp only [h]; split_ifs <;> omega
  apply card_nbij' (g m) h
  · intro z hz
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hz ⊢
    exact ⟨hb z hz.1.1 hz.1.2, hz.2⟩
  · intro y hy
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hy ⊢
    exact ⟨hhb y hy.1.1 hy.1.2, by rw [hgh y hy.1.1 hy.1.2]; exact hy.2⟩
  · intro z hz
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hz
    exact hhg z hz.1.1 hz.1.2
  · intro y hy
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hy
    exact hgh y hy.1.1 hy.1.2

theorem E_g (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) {z : ℕ} (hz1 : 1 ≤ z) (hz : z ≤ 2 * m + 1) :
    E p (g m z) ↔ if z ≤ m then (E p z ↔ IsSquare (2 : ZMod p))
      else ¬(E p z ↔ IsSquare (2 : ZMod p)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne_zero (p := p) (x := 2) (by omega) (by omega); simpa using this
  have hz0 : ((z : ℕ) : ZMod p) ≠ 0 := cast_ne_zero (by omega) (by omega)
  have hmul : E p (2 * z) ↔ (E p z ↔ IsSquare (2 : ZMod p)) := by
    unfold E; push_cast; rw [isSq_mul h2 hz0]; exact iff_comm
  unfold g
  split_ifs with h
  · exact hmul
  · rw [show 4 * m + 3 - 2 * z = p - 2 * z by omega, E_sub h4 (by omega) (by omega), hmul]

theorem split_le (P : ℕ → Prop) [DecidablePred P] (J : Finset ℕ) :
    (J.filter P).card = (J.filter fun z => z ≤ m ∧ P z).card + (J.filter fun z => ¬z ≤ m ∧ P z).card := by
  rw [← card_filter_add_card_filter_not (s := J.filter P) (fun z => z ≤ m), filter_filter, filter_filter]
  congr 2 <;> ext z <;> simp [and_comm]

theorem doubling (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    let J := Icc 1 (2 * m + 1)
    let K := (J.filter fun z => z ≤ m ∧ E p z).card
    let Kn := (J.filter fun z => z ≤ m ∧ ¬E p z).card
    let A2 := (J.filter fun z => ¬z ≤ m ∧ E p z).card
    let An := (J.filter fun z => ¬z ≤ m ∧ ¬E p z).card
    K + Kn = m ∧ A2 + An = m + 1 ∧ (J.filter fun z => ¬E p z).card = Kn + An ∧
    (IsSquare (2 : ZMod p) → Kn + An = Kn + A2 ∧
      (J.filter fun z => ¬E p z ∧ z % 2 = 1).card = A2) ∧
    (¬IsSquare (2 : ZMod p) → Kn + An = K + An ∧
      (J.filter fun z => ¬E p z ∧ z % 2 = 1).card = An) := by
  intro J K Kn A2 An
  have hJm : (J.filter fun z => z ≤ m).card = m := by
    rw [show (J.filter fun z => z ≤ m) = Icc 1 m by ext; simp [J]; omega]; simp
  have hJm' : (J.filter fun z => ¬z ≤ m).card = m + 1 := by
    rw [show (J.filter fun z => ¬z ≤ m) = Icc (m + 1) (2 * m + 1) by ext; simp [J]; omega]; simp; omega
  have hN := split_le (m := m) (fun z => ¬E p z) J
  have hKK : K + Kn = m := by
    rw [← hJm, ← card_filter_add_card_filter_not (s := J.filter fun z => z ≤ m) (E p),
      filter_filter, filter_filter]
  have hAA : A2 + An = m + 1 := by
    rw [← hJm', ← card_filter_add_card_filter_not (s := J.filter fun z => ¬z ≤ m) (E p),
      filter_filter, filter_filter]
  have hD := double_card (m := m) (fun z => ¬E p z)
  have hO := double_card (m := m) (fun z => ¬E p z ∧ z % 2 = 1)
  rw [split_le (m := m)] at hD hO
  have hgo : ∀ z ∈ J, (g m z % 2 = 1 ↔ ¬z ≤ m) := by
    intro z hz; simp only [J, mem_Icc] at hz; unfold g; split_ifs <;> omega
  refine ⟨hKK, hAA, hN, fun h2 => ⟨?_, ?_⟩, fun h2 => ⟨?_, ?_⟩⟩
  · rw [← hN, ← hD]; congr 1
    · congr 1; apply filter_congr; intro z hz
      simp only [J, mem_Icc] at hz; rw [E_g h4 hpm hz.1 hz.2]; simp_all
    · congr 1; apply filter_congr; intro z hz
      simp only [J, mem_Icc] at hz; rw [E_g h4 hpm hz.1 hz.2]; split_ifs <;> simp_all
  · rw [← hO, show (J.filter fun z => z ≤ m ∧ ¬E p (g m z) ∧ g m z % 2 = 1) = ∅ by
      rw [filter_eq_empty_iff]; intro z hz; have := hgo z hz; omega, card_empty, zero_add]
    congr 1; apply filter_congr; intro z hz
    have := hgo z hz
    simp only [J, mem_Icc] at hz; rw [E_g h4 hpm hz.1 hz.2]; split_ifs <;> simp_all
  · rw [← hN, ← hD]; congr 1
    · congr 1; apply filter_congr; intro z hz
      simp only [J, mem_Icc] at hz; rw [E_g h4 hpm hz.1 hz.2]; simp_all
    · congr 1; apply filter_congr; intro z hz
      simp only [J, mem_Icc] at hz; rw [E_g h4 hpm hz.1 hz.2]; split_ifs <;> simp_all
  · rw [← hO, show (J.filter fun z => z ≤ m ∧ ¬E p (g m z) ∧ g m z % 2 = 1) = ∅ by
      rw [filter_eq_empty_iff]; intro z hz; have := hgo z hz; omega, card_empty, zero_add]
    congr 1; apply filter_congr; intro z hz
    have := hgo z hz
    simp only [J, mem_Icc] at hz; rw [E_g h4 hpm hz.1 hz.2]; split_ifs <;> simp_all

theorem no_sum (h4 : p % 4 = 3) {u v : ℕ} (hu : u ∈ V p) (hv : v ∈ V p) (huv : u < v) :
    u + v ≠ p := by
  rw [mem_V] at hu hv
  intro h
  have := (E_sub h4 (x := u) (by omega) hu.1).mp (by rw [show p - u = v by omega]; exact hv.2)
  exact this hu.2

theorem phi_iff (hpm : p = 4 * m + 3) {u v : ℕ} (huv : u < v) (hvp : v < p) (hs : u + v ≠ p) :
    phi m u v ↔ ¬((u ≤ 2 * m + 1 ∧ 2 * m + 1 < v ∧ u + v < p) ↔
      ((u < m + 1 ∧ m + 1 ≤ v ∧ v ≤ 2 * m + 1) ∨ (m + 1 ≤ u ∧ u ≤ 2 * m + 1 ∧ 2 * m + 1 < v) ∨
        2 * m + 1 < u)) := by
  unfold phi sh fold; split_ifs <;> omega

theorem regions (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    ((pairs (V p)).filter fun x => phi m x.1 x.2).card % 2 =
    (((pairs (V p)).filter fun x => x.1 ≤ 2 * m + 1 ∧ 2 * m + 1 < x.2 ∧ x.1 + x.2 < p).card +
      ((V p).filter fun u => u < m + 1).card * ((V p).filter fun u => m + 1 ≤ u ∧ u ≤ 2 * m + 1).card +
      ((V p).filter fun u => m + 1 ≤ u ∧ u ≤ 2 * m + 1).card * ((V p).filter fun u => 2 * m + 1 < u).card +
      ((pairs (V p)).filter fun x => 2 * m + 1 < x.1).card) % 2 := by
  rw [filter_congr (fun x hx => phi_iff hpm (mem_pairs.mp hx).2.2 (mem_V.mp (mem_pairs.mp hx).2.1).1
    (no_sum h4 (mem_pairs.mp hx).1 (mem_pairs.mp hx).2.1 (mem_pairs.mp hx).2.2))]
  have hx := card_xor (pairs (V p)) (fun x : ℕ × ℕ => x.1 ≤ 2 * m + 1 ∧ 2 * m + 1 < x.2 ∧ x.1 + x.2 < p)
    (fun x : ℕ × ℕ => (x.1 < m + 1 ∧ m + 1 ≤ x.2 ∧ x.2 ≤ 2 * m + 1) ∨
      (m + 1 ≤ x.1 ∧ x.1 ≤ 2 * m + 1 ∧ 2 * m + 1 < x.2) ∨ 2 * m + 1 < x.1)
  have h3 : ((pairs (V p)).filter fun x : ℕ × ℕ => (x.1 < m + 1 ∧ m + 1 ≤ x.2 ∧ x.2 ≤ 2 * m + 1) ∨
      (m + 1 ≤ x.1 ∧ x.1 ≤ 2 * m + 1 ∧ 2 * m + 1 < x.2) ∨ 2 * m + 1 < x.1).card =
      ((pairs (V p)).filter fun x : ℕ × ℕ => x.1 < m + 1 ∧ m + 1 ≤ x.2 ∧ x.2 ≤ 2 * m + 1).card +
      ((pairs (V p)).filter fun x : ℕ × ℕ => m + 1 ≤ x.1 ∧ x.1 ≤ 2 * m + 1 ∧ 2 * m + 1 < x.2).card +
      ((pairs (V p)).filter fun x : ℕ × ℕ => 2 * m + 1 < x.1).card := by
    simp only [card_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro x _; split_ifs <;> omega
  have e1 : ((pairs (V p)).filter fun x : ℕ × ℕ => x.1 < m + 1 ∧ m + 1 ≤ x.2 ∧ x.2 ≤ 2 * m + 1) =
      ((V p).filter fun u => u < m + 1) ×ˢ ((V p).filter fun u => m + 1 ≤ u ∧ u ≤ 2 * m + 1) := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_pairs, mem_product]
    constructor
    · rintro ⟨⟨hu, hv, -⟩, h1, h2, h3⟩; exact ⟨⟨hu, h1⟩, hv, h2, h3⟩
    · rintro ⟨⟨hu, h1⟩, hv, h2, h3⟩; exact ⟨⟨hu, hv, by omega⟩, h1, h2, h3⟩
  have e2 : ((pairs (V p)).filter fun x : ℕ × ℕ => m + 1 ≤ x.1 ∧ x.1 ≤ 2 * m + 1 ∧ 2 * m + 1 < x.2) =
      ((V p).filter fun u => m + 1 ≤ u ∧ u ≤ 2 * m + 1) ×ˢ ((V p).filter fun u => 2 * m + 1 < u) := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_pairs, mem_product]
    constructor
    · rintro ⟨⟨hu, hv, -⟩, h1, h2, h3⟩; exact ⟨⟨hu, h1, h2⟩, hv, h3⟩
    · rintro ⟨⟨hu, h1, h2⟩, hv, h3⟩; exact ⟨⟨hu, hv, by omega⟩, h1, h2, h3⟩
  rw [← hx, h3, e1, e2, card_product, card_product]
  omega

theorem GP (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    ((pairs (V p)).filter fun x => x.1 ≤ 2 * m + 1 ∧ 2 * m + 1 < x.2 ∧ x.1 + x.2 < p).card +
      ((pairs (V p)).filter fun x => 2 * m + 1 < x.1).card =
    ∑ z ∈ (Icc 1 (2 * m + 1)).filter (fun z => ¬E p z), z := by
  set NR := (Icc 1 (2 * m + 1)).filter (fun z => ¬E p z)
  have g1 : ((pairs (V p)).filter fun x => x.1 ≤ 2 * m + 1 ∧ 2 * m + 1 < x.2 ∧ x.1 + x.2 < p).card =
      (((range (2 * m + 2)).filter (E p) ×ˢ NR).filter fun x : ℕ × ℕ => x.1 < x.2).card := by
    apply card_nbij' (fun x => (x.1, p - x.2)) (fun x => (x.1, p - x.2))
    · rintro ⟨u, v⟩ h
      simp only [coe_filter, mem_pairs, mem_V, Set.mem_setOf_eq] at h
      simp only [coe_filter, mem_product, mem_filter, mem_range, NR, mem_Icc, Set.mem_setOf_eq]
      obtain ⟨⟨⟨hu, eu⟩, ⟨hv, ev⟩, -⟩, h1, h2, h3⟩ := h
      refine ⟨⟨⟨by omega, eu⟩, ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rw [E_sub h4 (by omega) hv, not_not]; exact ev
    · rintro ⟨k, z⟩ h
      simp only [coe_filter, mem_product, mem_filter, mem_range, NR, mem_Icc, Set.mem_setOf_eq] at h
      simp only [coe_filter, mem_pairs, mem_V, Set.mem_setOf_eq]
      obtain ⟨⟨⟨hk, ek⟩, ⟨hz1, hz2⟩, ez⟩, hkz⟩ := h
      exact ⟨⟨⟨by omega, ek⟩, ⟨by omega, (E_sub h4 (by omega) (by omega)).mpr ez⟩, by omega⟩,
        by omega, by omega, by omega⟩
    · rintro ⟨u, v⟩ h
      simp only [coe_filter, mem_pairs, mem_V, Set.mem_setOf_eq] at h
      obtain ⟨⟨⟨hu, -⟩, ⟨hv, -⟩, -⟩, -⟩ := h
      show (u, p - (p - v)) = (u, v); congr 1; omega
    · rintro ⟨k, z⟩ h
      simp only [coe_filter, mem_product, mem_filter, mem_range, NR, mem_Icc, Set.mem_setOf_eq] at h
      obtain ⟨⟨⟨hk, -⟩, ⟨hz1, hz2⟩, -⟩, -⟩ := h
      show (k, p - (p - z)) = (k, z); congr 1; omega
  have g2 : ((pairs (V p)).filter fun x => 2 * m + 1 < x.1).card =
      ((NR ×ˢ NR).filter fun x : ℕ × ℕ => x.1 < x.2).card := by
    apply card_nbij' (fun x => (p - x.2, p - x.1)) (fun x => (p - x.2, p - x.1))
    · rintro ⟨u, v⟩ h
      simp only [coe_filter, mem_pairs, mem_V, Set.mem_setOf_eq] at h
      simp only [coe_filter, mem_product, mem_filter, NR, mem_Icc, Set.mem_setOf_eq]
      obtain ⟨⟨⟨hu, eu⟩, ⟨hv, ev⟩, huv⟩, h1⟩ := h
      refine ⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      · rw [E_sub h4 (by omega) hv, not_not]; exact ev
      · rw [E_sub h4 (by omega) hu, not_not]; exact eu
    · rintro ⟨k, z⟩ h
      simp only [coe_filter, mem_product, mem_filter, NR, mem_Icc, Set.mem_setOf_eq] at h
      simp only [coe_filter, mem_pairs, mem_V, Set.mem_setOf_eq]
      obtain ⟨⟨⟨⟨hk1, hk2⟩, ek⟩, ⟨hz1, hz2⟩, ez⟩, hkz⟩ := h
      exact ⟨⟨⟨by omega, (E_sub h4 (by omega) (by omega)).mpr ez⟩,
        ⟨by omega, (E_sub h4 (by omega) (by omega)).mpr ek⟩, by omega⟩, by omega⟩
    · rintro ⟨u, v⟩ h
      simp only [coe_filter, mem_pairs, mem_V, Set.mem_setOf_eq] at h
      obtain ⟨⟨⟨hu, -⟩, ⟨hv, -⟩, -⟩, -⟩ := h
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨k, z⟩ h
      simp only [coe_filter, mem_product, mem_filter, NR, mem_Icc, Set.mem_setOf_eq] at h
      obtain ⟨⟨⟨⟨hk1, hk2⟩, -⟩, ⟨hz1, hz2⟩, -⟩, -⟩ := h
      simp only [Prod.mk.injEq]; omega
  have hall := card_filter_add_card_filter_not
    (s := (range (2 * m + 2) ×ˢ NR).filter fun x : ℕ × ℕ => x.1 < x.2) (fun x => E p x.1)
  rw [filter_filter, filter_filter] at hall
  have a1 : ((range (2 * m + 2) ×ˢ NR).filter fun x : ℕ × ℕ => x.1 < x.2 ∧ E p x.1) =
      ((range (2 * m + 2)).filter (E p) ×ˢ NR).filter fun x : ℕ × ℕ => x.1 < x.2 := by
    ext ⟨k, z⟩; simp only [mem_filter, mem_product]; tauto
  have a2 : ((range (2 * m + 2) ×ˢ NR).filter fun x : ℕ × ℕ => x.1 < x.2 ∧ ¬E p x.1) =
      (NR ×ˢ NR).filter fun x : ℕ × ℕ => x.1 < x.2 := by
    ext ⟨k, z⟩
    simp only [mem_filter, mem_product, mem_range, NR, mem_Icc]
    constructor
    · rintro ⟨⟨hk, ⟨hz1, hz2⟩, ez⟩, hkz, ek⟩
      refine ⟨⟨⟨⟨?_, by omega⟩, ek⟩, ⟨hz1, hz2⟩, ez⟩, hkz⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; exact absurd E_zero ek
      · exact h0
    · rintro ⟨⟨⟨⟨hk1, hk2⟩, ek⟩, ⟨hz1, hz2⟩, ez⟩, hkz⟩
      exact ⟨⟨by omega, ⟨hz1, hz2⟩, ez⟩, hkz, ek⟩
  rw [a1, a2] at hall
  rw [g1, g2, hall, card_filter, sum_product_right]
  apply sum_congr rfl
  intro z hz
  simp only [NR, mem_filter, mem_Icc] at hz
  rw [← card_filter, show (range (2 * m + 2)).filter (fun k => k < z) = range z by
    ext; simp; omega, card_range]

theorem sum_odd (s : Finset ℕ) : (∑ z ∈ s, z) % 2 = (s.filter fun z => z % 2 = 1).card % 2 := by
  rw [sum_nat_mod, card_filter]
  congr 1; apply sum_congr rfl; intro z _; split_ifs <;> omega

theorem c_vals (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    ((V p).filter fun u => u < m + 1).card =
      ((Icc 1 (2 * m + 1)).filter fun z => z ≤ m ∧ E p z).card + 1 ∧
    ((V p).filter fun u => m + 1 ≤ u ∧ u ≤ 2 * m + 1).card =
      ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ E p z).card ∧
    ((V p).filter fun u => 2 * m + 1 < u).card =
      ((Icc 1 (2 * m + 1)).filter fun z => ¬E p z).card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((V p).filter fun u => u < m + 1) =
        insert 0 ((Icc 1 (2 * m + 1)).filter fun z => z ≤ m ∧ E p z) by
      ext u
      simp only [mem_filter, mem_V, mem_insert, mem_Icc]
      constructor
      · rintro ⟨⟨hu, eu⟩, h⟩
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨⟨h0, by omega⟩, by omega, eu⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3, eu⟩)
        · exact ⟨⟨by omega, E_zero⟩, by omega⟩
        · exact ⟨⟨by omega, eu⟩, by omega⟩]
    rw [card_insert_of_notMem (by simp)]
  · congr 1; ext u
    simp only [mem_filter, mem_V, mem_Icc]
    constructor
    · rintro ⟨⟨hu, eu⟩, h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega, eu⟩
    · rintro ⟨⟨h1, h2⟩, h3, eu⟩; exact ⟨⟨by omega, eu⟩, by omega, h2⟩
  · apply card_nbij' (fun u => p - u) (fun z => p - z)
    · intro u h
      simp only [coe_filter, mem_V, mem_Icc, Set.mem_setOf_eq] at h ⊢
      exact ⟨⟨by omega, by omega⟩, by rw [E_sub h4 (by omega) h.1.1, not_not]; exact h.1.2⟩
    · intro z h
      simp only [coe_filter, mem_V, mem_Icc, Set.mem_setOf_eq] at h ⊢
      exact ⟨⟨by omega, (E_sub h4 (by omega) (by omega)).mpr h.2⟩, by omega⟩
    · intro u h
      simp only [coe_filter, mem_V, Set.mem_setOf_eq] at h
      obtain ⟨⟨hu, -⟩, -⟩ := h
      show p - (p - u) = u; omega
    · intro z h
      simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at h
      obtain ⟨⟨hz1, hz2⟩, -⟩ := h
      show p - (p - z) = z; omega

theorem card_pairs_range (k : ℕ) : (pairs (range k)).card * 2 = k * (k - 1) := by
  rw [← sum_range_id_mul_two]
  congr 1
  rw [pairs, card_filter, sum_product_right]
  apply sum_congr rfl
  intro c hc
  rw [← card_filter, show (range k).filter (fun a => a < c) = range c by
    ext; simp at hc ⊢; omega, card_range]

theorem main_m (hp : p.Prime) (h4 : p % 4 = 3) (hpm : p = 4 * m + 3) :
    OMA.S_oeis_a320260.T p % 2 = ((p + 1) / 8) % 2 := by
  haveI := Fact.mk hp
  have hT := T_eq hpm (p := p)
  have hxor := card_xor (pairs (S m)) (fun x => sh m (sq p x.1) < sh m (sq p x.2))
    (fun x => fold m (sq p x.1) < fold m (sq p x.2))
  have hfl := flips h4 hpm (p := p)
  have hreg := regions h4 hpm (p := p)
  have hGP := GP h4 hpm (p := p)
  have hodd := sum_odd ((Icc 1 (2 * m + 1)).filter (fun z => ¬E p z))
  rw [filter_filter] at hodd
  obtain ⟨hc1, hc2, hc3⟩ := c_vals h4 hpm (p := p)
  have hd := doubling h4 hpm (p := p)
  simp only at hd
  obtain ⟨hKK, hAA, hN, hd2, hd3⟩ := hd
  have hNI : ((pairs (S m)).filter fun x => fold m (sq p x.1) < fold m (sq p x.2)).card +
      ((pairs (S m)).filter fun x => fold m (sq p x.2) < fold m (sq p x.1)).card = (pairs (S m)).card := by
    rw [← card_filter_add_card_filter_not (s := pairs (S m)) (fun x => fold m (sq p x.1) < fold m (sq p x.2))]
    congr 1
    apply congrArg
    apply filter_congr
    rintro ⟨a, c⟩ hx
    obtain ⟨ha, hc, hac⟩ := mem_pairs.mp hx
    have hne : fold m (sq p a) ≠ fold m (sq p c) := fun e => hac.ne (Pi_inj h4 hpm ha hc e)
    dsimp only; omega
  have hPc := card_pairs_range (2 * m + 2)
  have hinv := inv_parity h4 hpm (p := p)
  have hM := M_count h4 hpm (p := p)
  have h2 := ZMod.exists_sq_eq_two_iff (p := p) (by omega)
  change (pairs (S m)).card * 2 = _ at hPc
  have hcprod : ((V p).filter fun u => u < m + 1).card * ((V p).filter fun u => m + 1 ≤ u ∧ u ≤ 2 * m + 1).card +
      ((V p).filter fun u => m + 1 ≤ u ∧ u ≤ 2 * m + 1).card * ((V p).filter fun u => 2 * m + 1 < u).card =
      ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ E p z).card *
        (m + 1 + ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ ¬E p z).card) := by
    rw [hc1, hc2, hc3, hN]
    rw [← show ((Icc 1 (2 * m + 1)).filter fun z => z ≤ m ∧ E p z).card + 1 +
      (((Icc 1 (2 * m + 1)).filter fun z => z ≤ m ∧ ¬E p z).card +
        ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ ¬E p z).card) =
      m + 1 + ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ ¬E p z).card by omega]
    ring
  rw [show (p + 1) / 8 = (m + 1) / 2 by omega]
  by_cases e2 : IsSquare (2 : ZMod p)
  · obtain ⟨hA, hO⟩ := hd2 e2
    rw [if_pos e2] at hM
    obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by have := h2.mp e2; omega⟩
    set A2 := ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ E p z).card
    set An := ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ ¬E p z).card
    have hA2 : A2 = q + 1 := by omega
    have hAn : An = q + 1 := by omega
    have e3 : A2 * (m + 1 + An) = 3 * ((q + 1) * (q + 1)) := by rw [hA2, hAn, hq]; ring
    have e4 : (2 * m + 1) * (m + 1) + 2 * (q + 1) = 8 * ((q + 1) * (q + 1)) := by rw [hq]; ring
    have e5 : (2 * m + 2) * (2 * m + 2 - 1) + 4 * (q + 1) = 16 * ((q + 1) * (q + 1)) := by
      rw [hq, show 2 * (2 * q + 1) + 2 - 1 = 4 * q + 3 by omega]; ring
    have e6 : ((q + 1) * (q + 1)) % 2 = (q + 1) % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (q + 1) with h | h <;> simp [Nat.mul_mod, h]
    omega
  · obtain ⟨hK, hO⟩ := hd3 e2
    rw [if_neg e2] at hM
    obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by
      have : ¬(p % 8 = 1 ∨ p % 8 = 7) := fun h => e2 (h2.mpr h); omega⟩
    set A2 := ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ E p z).card
    set An := ((Icc 1 (2 * m + 1)).filter fun z => ¬z ≤ m ∧ ¬E p z).card
    have e3 : A2 * (m + 1 + An) = 2 * (A2 * An) + A2 * A2 := by
      rw [show m + 1 + An = A2 + 2 * An by omega]; ring
    have e4 : (2 * m + 1) * (m + 1) = 8 * (q * q) + 6 * q + 1 := by rw [hq]; ring
    have e5 : (2 * m + 2) * (2 * m + 2 - 1) = 16 * (q * q) + 12 * q + 2 := by
      rw [hq, show 2 * (2 * q) + 2 - 1 = 4 * q + 1 by omega]; ring
    have e6 : (A2 * A2) % 2 = A2 % 2 := by
      rcases Nat.mod_two_eq_zero_or_one A2 with h | h <;> simp [Nat.mul_mod, h]
    omega

end Setup

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    OMA.S_oeis_a320260.T p % 2 = ((p + 1) / 8) % 2 := by
  intro p hp h4
  haveI := Fact.mk hp
  exact main_m (m := p / 4) hp h4 (by omega)

end A320260

theorem OMA.solution : type_of% @OMA.S_oeis_a320260.main := A320260.main
