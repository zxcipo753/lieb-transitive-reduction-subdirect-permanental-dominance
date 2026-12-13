module

public import LiebTransitive.NineData

@[expose] public section

noncomputable section

namespace LiebTransitive.Nine

open scoped Matrix Classical
open Finset Equiv Polarization

abbrev Slot := Fin 4
abbrev Alt := alternatingGroup Point

def left : Slot → Point := ![1, 3, 5, 7]
def right : Slot → Point := ![2, 4, 6, 8]

def slots (D : Type) : (Point → D) ≃ D × (Slot → D × D) where
  toFun f := (f 0, fun i => (f (left i), f (right i)))
  invFun t := ![t.1, (t.2 0).1, (t.2 0).2, (t.2 1).1, (t.2 1).2,
    (t.2 2).1, (t.2 2).2, (t.2 3).1, (t.2 3).2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv t := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl

theorem slot_prod {R : Type} [CommMonoid R] (w : Point → R) :
    ∏ i, w i = w 0 * ∏ i, (w (left i) * w (right i)) := by
  simp [Point, Slot, Fin.prod_univ_succ, left, right]
  simp only [mul_left_comm, mul_assoc]
  rw [mul_left_comm (w 1) (w 0), mul_left_comm (w 2) (w 0), mul_left_comm (w 2) (w 1)]

def cost (f : Point → Point) : ℂ :=
  (a (f 0) : ℂ) ^ 2 * ∏ i, (weight (f (left i)) (f (right i)) : ℂ)

theorem paired_sum (u : Point → ℂ) (d : Point × Point → ℂ) :
    (∑ f : Point → Point, u (f 0) * ∏ i, d (f (left i), f (right i))) =
      (∑ h, u h) * (∑ p, d p) ^ 4 := by
  have hd : (∑ t : Slot → Point × Point, ∏ i, d (t i)) = (∑ p, d p) ^ 4 := by
    rw [← Fintype.prod_sum (fun (_ : Slot) p => d p)]
    simp [Slot]
  rw [← hd, sum_mul, ← Equiv.sum_comp (slots Point).symm
    (fun f => u (f 0) * ∏ i, d (f (left i), f (right i))), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  exact congrArg (fun q : Point × (Slot → Point × Point) => u q.1 * ∏ i, d (q.2 i))
    ((slots Point).apply_symm_apply (h, t))

theorem masked_cost (s : Mask) :
    (∑ f : Point → Point, (select s f : ℂ) * cost f) =
      ((single s * pair s ^ 4 : ℤ) : ℂ) := by
  let u := fun i : Point => ((bit (s i) * a i ^ 2 : ℤ) : ℂ)
  let d := fun p : Point × Point =>
    ((bit (s p.1) * bit (s p.2) * weight p.1 p.2 : ℤ) : ℂ)
  calc
    _ = ∑ f : Point → Point, u (f 0) * ∏ i, d (f (left i), f (right i)) := by
      apply sum_congr rfl
      intro f _
      unfold select cost
      rw [slot_prod]
      simp only [u, d, Int.cast_prod, Int.cast_mul, Int.cast_pow, prod_mul_distrib]
      ring
    _ = _ := by
      rw [paired_sum, Fintype.sum_prod_type]
      simp only [u, d, single, total, pair, Int.cast_mul, Int.cast_pow, Int.cast_sum]

theorem cost_all : (∑ p : Perm Point, cost p) = 384 * 915898368 := by
  rw [sum_perms cost]
  simp only [masked_cost, ← Int.cast_mul]
  change (∑ s : Mask, (matchTerm s : ℂ)) = _
  rw [← Int.cast_sum, ← cube_eq, match_total]
  norm_num

def flip : Perm Point := Equiv.swap 1 2

theorem flip_cost (p : Perm Point) : cost ⇑(p * flip) = cost p := by
  have h (i j : Point) : weight i j = weight j i := by unfold weight; ring
  have h0 : (p * flip) 0 = p 0 := congrArg p (by decide : flip 0 = 0)
  have h3 : flip 3 = 3 := by decide
  have h4 : flip 4 = 4 := by decide
  have h5 : flip 5 = 5 := by decide
  have h6 : flip 6 = 6 := by decide
  have h7 : flip 7 = 7 := by decide
  have h8 : flip 8 = 8 := by decide
  unfold cost
  rw [h0]
  refine congrArg (fun z : ℂ => (a (p 0) : ℂ) ^ 2 * z) ?_
  apply prod_congr rfl
  intro i _
  fin_cases i
  · change (weight (p (flip 1)) (p (flip 2)) : ℂ) = (weight (p 1) (p 2) : ℂ)
    simp only [flip, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact congrArg (fun z : ℤ => (z : ℂ)) (h (p 2) (p 1))
  · change (weight (p (flip 3)) (p (flip 4)) : ℂ) = (weight (p 3) (p 4) : ℂ); rw [h3, h4]
  · change (weight (p (flip 5)) (p (flip 6)) : ℂ) = (weight (p 5) (p 6) : ℂ); rw [h5, h6]
  · change (weight (p (flip 7)) (p (flip 8)) : ℂ) = (weight (p 7) (p 8) : ℂ); rw [h7, h8]

theorem flip_mem (p : Perm Point) :
    p * flip ∈ alternatingGroup Point ↔ p ∉ alternatingGroup Point := by
  change Perm.sign (p * flip) = 1 ↔ Perm.sign p ≠ 1
  rw [map_mul, show Perm.sign flip = -1 from
    Equiv.Perm.sign_swap (by decide : (1 : Point) ≠ 2)]
  rcases Int.units_eq_one_or (Perm.sign p) with h | h <;> simp [h]

theorem even_split (F : Perm Point → ℂ) (hs : ∀ p : Perm Point, F (p * flip) = F p) :
    (∑ p : Alt, F p.1) + (∑ p : Alt, F p.1) = ∑ p, F p := by
  let f := fun p : Perm Point => if p ∈ alternatingGroup Point then F p else 0
  have hf : ∑ p, f p = ∑ p : Alt, F p.1 := by
    rw [sum_support (fun p : Alt => p.1) Subtype.val_injective]
    · exact sum_congr rfl fun p _ => ite_eq_left p.2
    · intro p hp
      exact ⟨⟨p, by by_contra h; exact hp (ite_eq_right h)⟩, rfl⟩
  rw [← hf]
  conv_lhs => rhs; rw [← Equiv.sum_comp (Equiv.mulRight flip) f]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  change f p + f (p * flip) = F p
  by_cases h : p ∈ alternatingGroup Point
  · have h2 : p * flip ∉ alternatingGroup Point := (flip_mem p).not.mpr (not_not.mpr h)
    simp only [f, ite_eq_left h, ite_eq_right h2, add_zero]
  · have h2 : p * flip ∈ alternatingGroup Point := (flip_mem p).mpr h
    simp only [f, ite_eq_right h, ite_eq_left h2, zero_add, hs]

theorem cost_alt : (∑ p : Alt, cost p.1) = 192 * 915898368 := by
  have he := even_split (fun p => cost p) flip_cost
  rw [cost_all] at he
  linear_combination he / 2

def assignment (t : Slot → Plane) : Point → Plane :=
  (slots Plane).symm (0, fun i => (t i, 1 - t i))

theorem assignment_inj : Function.Injective assignment := by
  intro t u h
  have he := congrArg (slots Plane) h
  simp only [assignment, Equiv.apply_symm_apply] at he
  exact funext fun i => congrArg Prod.fst (congrFun (congrArg Prod.snd he) i)

def phase (k : Plane) : ℂ := if k = 0 then 1 else -1

def coeff (t : Slot → Plane) : ℂ := ∏ i, phase (t i)

def test : (Point → Plane) → ℂ := extendZero assignment coeff

theorem mass_test : mass test = 16 := by
  rw [test, mass_extend assignment_inj]
  have hn (k : Plane) : ‖phase k‖ = 1 := by unfold phase; split <;> simp
  simp [mass, coeff, norm_prod, hn, Plane, Slot]

def B : Matrix Alt (Point → Plane) ℂ := synthesis (fun g : Alt => g.1) v

theorem B_gram : SpecGate.groupGram (alternatingGroup Point) A9 = B * Bᴴ :=
  synthesis_gram (fun g : Alt => g.1) v entry

theorem pair_contraction (u w : Point) :
    ∑ k : Plane, v u k * v w (1 - k) * phase k = wedge u w := by
  rw [Fin.sum_univ_two]
  simp [wedge, phase]
  ring

theorem eval_test (g : Alt) :
    (B *ᵥ test) g = v (g.1⁻¹ 0) 0 *
      ∏ i, wedge (g.1⁻¹ (left i)) (g.1⁻¹ (right i)) := by
  change (∑ w, B g w * test w) = _
  rw [sum_support assignment assignment_inj]
  · simp only [← pair_contraction, Fintype.prod_sum, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [test, extendZero_at assignment_inj, B, synthesis_eq, slot_prod]
    have ht := (slots Plane).apply_symm_apply (0, fun i => (t i, 1 - t i))
    have h0 : assignment t 0 = 0 := congrArg Prod.fst ht
    have h1 (i : Slot) : assignment t (left i) = t i :=
      congrArg Prod.fst (congrFun (congrArg Prod.snd ht) i)
    have h2 (i : Slot) : assignment t (right i) = 1 - t i :=
      congrArg Prod.snd (congrFun (congrArg Prod.snd ht) i)
    simp only [h0, h1, h2, coeff, prod_mul_distrib, mul_assoc]
  · exact fun w hw => extendZero_support assignment coeff w
      (fun h => hw (mul_eq_zero_of_right _ h))

theorem mass_image : mass (B *ᵥ test) = 192 * 915898368 := by
  have he (g : Alt) : ((‖(B *ᵥ test) g‖ ^ 2 : ℝ) : ℂ) = cost (g⁻¹ : Alt).1 := by
    rw [eval_test, norm_mul, norm_prod, mul_pow, ← prod_pow]
    simp only [wedge_sq, Complex.ofReal_mul, Complex.ofReal_prod,
      Complex.ofReal_intCast]
    have ha (i : Point) : ‖v i 0‖ ^ 2 = (a i : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [v, pow_two]
    rw [ha]
    simp only [cost, Complex.ofReal_pow, Complex.ofReal_intCast, Subgroup.coe_inv]
  apply Complex.ofReal_injective
  rw [mass, Complex.ofReal_sum]
  simp only [he]
  rw [show (∑ g : Alt, cost (g⁻¹ : Alt).1) = ∑ g : Alt, cost g.1 from
    Equiv.sum_comp (Equiv.inv Alt) (fun g : Alt => cost g.1), cost_alt]
  norm_num

end LiebTransitive.Nine

end
