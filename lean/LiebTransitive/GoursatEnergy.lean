module

public import LiebTransitive.SelfPair

@[expose] public section

noncomputable section

namespace LiebTransitive.Pairing

open Equiv Finset
open scoped Classical Matrix ComplexOrder

variable {G R S : Type} [Group G] [Group R] [Group S]

/-- The first index chooses a lift within a fibre. The second independently
conjugates it by the same axis subgroup. -/
abbrev Leg (q : G →* R) := q.ker × q.ker

def liftAt (q : G →* R) (h : G) (z : Leg q) : G :=
  z.2.1⁻¹ * (h * z.1.1) * z.2.1

theorem lift_proj (q : G →* R) (h : G) (z : Leg q) : q (liftAt q h z) = q h := by
  simp only [liftAt, map_mul, map_inv, show q z.1.1 = 1 from z.1.2,
    show q z.2.1 = 1 from z.2.2, mul_one, inv_one, one_mul]

theorem joint_lift {p : G →* S} {q : G →* R} (hj : Joint p q)
    (h : G) (x : Leg q) (y : Leg p) :
    liftAt p h y * h⁻¹ * liftAt q h x =
      (x.2.1 * y.2.1)⁻¹ * (h * (x.1.1 * y.1.1)) * (x.2.1 * y.2.1) := by
  apply hj
  · rw [map_mul, map_mul, map_inv, lift_proj]
    simp only [liftAt, map_mul, map_inv, show p y.1.1 = 1 from y.1.2,
      show p y.2.1 = 1 from y.2.2, mul_one, mul_inv_cancel, one_mul]
  · rw [map_mul, map_mul, map_inv, lift_proj]
    simp only [liftAt, map_mul, map_inv, show q x.1.1 = 1 from x.1.2,
      show q x.2.1 = 1 from x.2.2, one_mul]
    group

variable [Fintype G]

def blend {D : Type} [Fintype D] (v : G → G → ℂ)
    (a : D → ℂ) (z : D → G) : G → ℂ := fun i => ∑ x, a x * v (z x) i

theorem blend_dot {D E : Type} [Fintype D] [Fintype E] {k : G → ℂ} {v : G → G → ℂ}
    (hv : ∀ x y, k (x⁻¹ * y) = ∑ i, star (v x i) * v y i)
    (a : D → ℂ) (z : D → G) (b : E → ℂ) (t : E → G) :
    star (blend v b t) ⬝ᵥ blend v a z =
      ∑ x, ∑ y, k ((t y)⁻¹ * z x) * (a x * star (b y)) := by
  simp only [dotProduct, Pi.star_apply, blend, star_sum, mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [hv, sum_mul]
  exact sum_congr rfl fun i _ => by rw [star_mul]; ring

def leftSum (q : G →* R) (v : G → G → ℂ) (f : G → ℂ) (w : G × G) : ℂ :=
  blend v (fun x : Leg q => f (w.1 * x.1.1)) (liftAt q w.1) w.2

def rightSum (q : G →* R) (v : G → G → ℂ) (f : G → ℂ) (w : G × G) : ℂ :=
  blend v (fun x : Leg q => star (f (w.1 * x.1.1))) (fun x => w.1 * (liftAt q w.1 x)⁻¹) w.2

def raw (q : G →* R) (k f : G → ℂ) : ℂ :=
  ∑ h, ∑ x : Leg q, ∑ y : Leg q, k ((liftAt q h y)⁻¹ * liftAt q h x) *
    (f (h * x.1.1) * star (f (h * y.1.1)))

theorem raw_left (q : G →* R) {v : G → G → ℂ} {k : G → ℂ}
    (hv : ∀ x y, k (x⁻¹ * y) = ∑ i, star (v x i) * v y i) (f : G → ℂ) :
    (mass (leftSum q v f) : ℂ) = raw q k f := by
  rw [mass_cast, dotProduct, Fintype.sum_prod_type]
  unfold raw
  exact sum_congr rfl fun h _ => blend_dot hv (fun x : Leg q => f (h * x.1.1))
    (liftAt q h) (fun x : Leg q => f (h * x.1.1)) (liftAt q h)

theorem raw_right (q : G →* R) {v : G → G → ℂ} {k : G → ℂ}
    (hv : ∀ x y, k (x⁻¹ * y) = ∑ i, star (v x i) * v y i) (hc : Central k)
    (f : G → ℂ) : (mass (rightSum q v f) : ℂ) = raw q k f := by
  rw [mass_cast, dotProduct, Fintype.sum_prod_type]
  unfold raw
  apply sum_congr rfl
  intro h _
  let b (x : Leg q) := star (f (h * x.1.1))
  let z (x : Leg q) := h * (liftAt q h x)⁻¹
  refine (blend_dot hv b z b z).trans ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have he : k ((z x)⁻¹ * z y) = k ((liftAt q h y)⁻¹ * liftAt q h x) := by
    unfold z
    rw [show (h * (liftAt q h x)⁻¹)⁻¹ * (h * (liftAt q h y)⁻¹) =
      liftAt q h x * (liftAt q h y)⁻¹ by group, hc.cycle]
  rw [he]
  simp only [b, star_star, mul_comm]

def conjugateSum (D : Subgroup G) (k : G → ℂ) (x y : G) :=
  ∑ u : D, k (u.1⁻¹ * (x * u.1 * y⁻¹))

theorem conjugate_count (D : Subgroup G) {k : G → ℂ} (hc : Central k) (x y : G) :
    (∑ u : D, ∑ t : D, k ((t.1⁻¹ * y * t.1)⁻¹ * (u.1⁻¹ * x * u.1))) =
      (Fintype.card D : ℂ) * conjugateSum D k x y := by
  have he (t : D) :
      ∑ u : D, k ((t.1⁻¹ * y * t.1)⁻¹ * (u.1⁻¹ * x * u.1)) = conjugateSum D k x y := by
    unfold conjugateSum
    rw [← Equiv.sum_comp (Equiv.mulRight t⁻¹)
      (fun u : D => k (u.1⁻¹ * (x * u.1 * y⁻¹)))]
    apply sum_congr rfl
    intro u _
    rw [hc.cycle]
    change _ = k ((u.1 * t.1⁻¹)⁻¹ * (x * (u.1 * t.1⁻¹) * y⁻¹))
    refine (hc t.1⁻¹ _).symm.trans ?_
    congr 1
    group
  rw [sum_comm]
  simp only [he, sum_const, card_univ, nsmul_eq_mul]

/-- One factor of the kernel order counts common choices of the first lift,
and one counts common conjugators. -/
theorem raw_eq (q : G →* R) {k : G → ℂ} (hc : Central k) (f : G → ℂ) :
    raw q k f = (Fintype.card q.ker : ℂ) ^ 2 * energy q k f := by
  let F (x y : G) := conjugateSum q.ker k x y * (f x * star (f y))
  calc
    _ = ∑ h : G, ∑ a : q.ker, ∑ b : q.ker,
        (Fintype.card q.ker : ℂ) * F (h * a.1) (h * b.1) := by
      unfold raw
      apply sum_congr rfl
      intro h _
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      unfold F
      rw [← mul_assoc]
      simp_rw [← sum_mul]
      congr 1
      simp only [liftAt]
      convert conjugate_count q.ker hc (h * a.1) (h * b.1)
    _ = (Fintype.card q.ker : ℂ) * ((Fintype.card q.ker : ℂ) *
          ∑ z : fibre q, F z.1.1 z.1.2) := by
      rw [← fibre_count]
      simp only [mul_sum]
    _ = _ := by rewrite [← mul_assoc, ← pow_two]; rfl

/-- In the mixed term joint faithfulness identifies the relative element
with a conjugate of the original lift. Centrality removes the conjugators.
Translation then recovers the original sum for every choice of the four indices. -/
theorem mixed_eq {p : G →* S} {q : G →* R} (hj : Joint p q)
    {k : G → ℂ} {v : G → G → ℂ} (hv : ∀ x y, k (x⁻¹ * y) = ∑ i, star (v x i) * v y i)
    (hc : Central k) (f : S → ℂ) (g : R → ℂ) :
    star (rightSum p v (g ∘ q)) ⬝ᵥ leftSum q v (f ∘ p) =
      (Fintype.card q.ker : ℂ) ^ 2 * (Fintype.card p.ker : ℂ) ^ 2 *
        eval k (fun z => f (p z) * g (q z)) := by
  let F (z : G) := k z * (f (p z) * g (q z))
  have he (h : G) :
      (∑ i, star (rightSum p v (g ∘ q) (h,i)) * leftSum q v (f ∘ p) (h,i)) =
        ∑ x : Leg q, ∑ y : Leg p, F (h * (x.1.1 * y.1.1)) := by
    refine (blend_dot hv (fun x : Leg q => f (p (h * x.1.1))) (liftAt q h)
      (fun y : Leg p => star (g (q (h * y.1.1)))) (fun y => h * (liftAt p h y)⁻¹)).trans ?_
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [mul_inv_rev, inv_inv, joint_lift hj, hc, star_star]
    simp only [F, map_mul, show q x.1.1 = 1 from x.1.2,
      show p y.1.1 = 1 from y.1.2, mul_one, one_mul]
  have hr (x : Leg q) (y : Leg p) :
      ∑ h, F (h * (x.1.1 * y.1.1)) = eval k (fun z => f (p z) * g (q z)) :=
    Equiv.sum_comp (Equiv.mulRight (x.1.1 * y.1.1)) F
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [Pi.star_apply, he]
  rw [sum_comm]
  have hh (x : Leg q) : (∑ h, ∑ y : Leg p, F (h * (x.1.1 * y.1.1))) =
      (Fintype.card (Leg p) : ℂ) * eval k (fun z => f (p z) * g (q z)) := by
    rw [sum_comm]
    simp only [hr, sum_const, card_univ, nsmul_eq_mul]
  simp only [hh, sum_const, card_univ, nsmul_eq_mul, Leg, Fintype.card_prod, Nat.cast_mul]
  ring

end LiebTransitive.Pairing

namespace LiebTransitive.Pairing

open Equiv Finset
open scoped Classical Matrix ComplexOrder

theorem cs {T : Type} [Fintype T] (x y : T → ℂ) :
    (star x ⬝ᵥ y).re ^ 2 ≤ mass x * mass y := by
  have he : |(star x ⬝ᵥ y).re| ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [dotProduct]
    refine (norm_sum_le _ _).trans ?_
    simp only [Pi.star_apply, norm_mul, norm_star, le_refl]
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))

theorem cancel_counts {a b u v d x y t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : u ≤ a ^ 2 * (b * (a * d) * x ^ 2))
    (hr : v ≤ b ^ 2 * (a * (b * d) * y ^ 2))
    (ht : (a ^ 2 * b ^ 2 * t) ^ 2 ≤ v * u) :
    t ≤ d * (x * y) := by
  have hs := ht.trans (mul_le_mul hr hl hu (hv.trans hr))
  have he : (a ^ 2 * b ^ 2 * t) ^ 2 ≤ (a ^ 2 * b ^ 2 * (d * (x * y))) ^ 2 := by
    exact hs.trans_eq (by ring)
  have hle : a ^ 2 * b ^ 2 * t ≤ a ^ 2 * b ^ 2 * (d * (x * y)) :=
    le_of_sq_le_sq he (by positivity)
  exact le_of_mul_le_mul_left hle (by positivity)

variable {G I J : Type} [Group G] [Fintype G] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

theorem combine {p : G →* Perm I} {q : G →* Perm J} (hj : Joint p q)
    (hl : Bound (paired p q).range) (hr : Bound (paired q p).range)
    {k : G → ℂ} (hk : State k) {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (eval k (fun z => mono A (p z) * mono B (q z))).re ≤
      (k 1).re * (A.permanent.re * B.permanent.re) := by
  obtain ⟨v,hv⟩ := hk.pos.gram
  have he := cs (rightSum p v (mono B ∘ q)) (leftSum q v (mono A ∘ p))
  rw [mixed_eq hj hv hk.center, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    real_mul_re] at he
  refine cancel_counts (by positivity) (by positivity) (permanent_re_nonneg ha)
    (permanent_re_nonneg hb) (Complex.nonneg_iff.mp hk.pos.one).1
    (by unfold mass; positivity) (by unfold mass; positivity) ?_ ?_ he
  · rw [← Complex.ofReal_re (mass _), raw_left q hv, raw_eq q hk.center,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, real_mul_re]
    exact mul_le_mul_of_nonneg_left (by convert energy_le hj hl hk ha; rfl) (sq_nonneg _)
  · rw [← Complex.ofReal_re (mass _), raw_right p hv hk.center, raw_eq p hk.center,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, real_mul_re]
    exact mul_le_mul_of_nonneg_left (by convert energy_le hj.symm hr hk hb; rfl) (sq_nonneg _)

end LiebTransitive.Pairing

end
