module

public import LiebTransitive.Normalizer

@[expose] public section

noncomputable section

namespace LiebTransitive.Amplify

open Equiv Finset
open scoped Classical Matrix ComplexOrder

variable {I K : Type} {H : Subgroup (Perm I)}

def base (H : Subgroup (Perm I)) : (K → H) →* Perm (K × I) where
  toFun x := parallelPerm (fun i => (x i).1)
  map_one' := by apply Equiv.ext; intro x; rfl
  map_mul' x y := by apply Equiv.ext; intro i; rfl

theorem base_inj : Function.Injective (base (K := K) H) := by
  intro x y h
  have he : (fun i => (x i).1) = fun i => (y i).1 := parallel_inj h
  exact funext fun i => Subtype.ext (congrFun he i)

def vary (t : normalizing H) (b : Perm K) : Perm (K → H) where
  toFun x i := turn t (x (b i))
  invFun x i := turn t⁻¹ (x (b.symm i))
  left_inv x := by funext i; simp only [apply_symm_apply, turn_mul, mul_inv_cancel, turn_one]
  right_inv x := by funext i; simp only [symm_apply_apply, turn_mul, inv_mul_cancel, turn_one]

variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Use the same conjugator in all factors. Thus the number of summands
stays fixed as the number of copies increases. -/
def lifted (k : H → ℂ) (x : K → H) : ℂ :=
  ∑ t : normalizing H, ∏ i, k (turn t (x i))

theorem lifted_state {k : H → ℂ} (hk : State k) : State (lifted (K := K) k) := by
  constructor
  · exact PD.sum (f := fun t (x : K → H) => ∏ i, k (turn t (x i)))
      (fun t => (hk.pos.pull (turn t)).tensor)
  · intro a x
    apply sum_congr rfl
    intro t _
    apply prod_congr rfl
    intro i _
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, map_mul, map_mul, map_inv, hk.center]

omit [DecidableEq K] in
theorem varies (k : H → ℂ) (t : normalizing H) (b : Perm K) (x : K → H) :
    lifted k (vary t b x) = lifted k x := by
  unfold lifted
  rw [← Equiv.sum_comp (Equiv.mulLeft t) (fun u => ∏ i, k (turn u (x i)))]
  apply sum_congr rfl
  intro u _
  refine Eq.trans ?_ (Equiv.prod_comp b (fun i => k (turn (t * u) (x i))))
  exact prod_congr rfl fun i _ => congrArg k (turn_mul t u (x (b i)))

/-- The stabilizer of the zero extension contains every simultaneous
normalizer element and every permutation of the copies. -/
theorem transitive (h : Transitive (normalizing H)) (k : H → ℂ) :
    Transitive (stable (transfer (base (K := K) H) (lifted k))) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  obtain ⟨t,ht⟩ := h x y
  let b := Equiv.swap i j
  let s := Equiv.prodCongr b t.1
  have hs : s ∈ stable (transfer (base H) (lifted k)) := by
    refine transfer_stable _ _ _ (vary t b) ?_ (varies k t b)
    intro z
    apply Equiv.ext
    rintro ⟨a,u⟩
    change (a, t.1.symm ((z (b a)).1 (t.1 u))) =
      (b.symm (b a), t.1.symm ((z (b a)).1 (t.1 u)))
    rw [Equiv.symm_apply_apply]
  exact ⟨⟨s,hs⟩, Prod.ext (swap_apply_left i j) ht⟩

omit [DecidableEq K] in
theorem lift_one (k : H → ℂ) :
    lifted (K := K) k 1 =
      (Fintype.card (normalizing H) : ℂ) * (k 1) ^ Fintype.card K := by
  simp [lifted]

theorem lift_eval (k : H → ℂ) (A : Matrix I I ℂ) :
    eval (lifted (K := K) k) (fun x => mono (copies A) (base H x)) =
      ∑ t : normalizing H, eval (fun g => k (turn t g)) (fun g : H => mono A g.1) ^
        Fintype.card K := by
  have he (x : K → H) : mono (copies A) (base H x) = ∏ i, mono A (x i).1 :=
    mono_copies A (fun i => (x i).1)
  simp only [eval, he, lifted, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← card_univ, ← prod_const, Fintype.prod_sum]
  simp only [prod_mul_distrib]

theorem re_power {z : ℂ} (h : z.im = 0) (n : ℕ) : (z ^ n).re = z.re ^ n := by
  have he : (z.re : ℂ) = z := Complex.ext rfl h.symm
  calc
    _ = ((z.re : ℂ) ^ n).re := by rw [he]
    _ = _ := by rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem lift_lower {k : H → ℂ} (hk : State k) {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    (eval k (fun g => mono A g.1)).re ^ Fintype.card K ≤
      (eval (lifted (K := K) k) (fun x => mono (copies A) (base H x))).re := by
  rw [lift_eval, Complex.re_sum]
  have hp := mono_PD ha H.subtype
  have he : (eval k (fun g => mono A g.1)).re ^ Fintype.card K =
      (eval (fun g => k (turn 1 g)) (fun g : H => mono A g.1) ^ Fintype.card K).re := by
    simp only [turn_one]
    exact (re_power (eval_real hk.pos hp) _).symm
  rw [he]
  refine single_le_sum
    (f := fun t : normalizing H =>
      (eval (fun g => k (turn t g)) (fun g : H => mono A g.1) ^ Fintype.card K).re)
    ?_ (mem_univ (1 : normalizing H))
  intro t _
  have hz := Complex.nonneg_iff.mp ((hk.pos.pull (turn t)).pair hp)
  change 0 ≤ ((eval (fun g => k (turn t g)) (fun g => mono A (H.subtype g))) ^ Fintype.card K).re
  rw [re_power hz.2.symm]
  exact pow_nonneg hz.1 _

theorem power_bound [Nonempty I] (ht : TransitiveTests) (hn : Transitive (normalizing H))
    {k : H → ℂ} (hk : State k) {A : Matrix I I ℂ} (ha : A.PosSemidef)
    (n : ℕ) (hpos : 0 < n) :
    (eval k (fun g => mono A g.1)).re ^ n ≤
      (Fintype.card (normalizing H) : ℝ) * ((k 1).re * A.permanent.re) ^ n := by
  let _ : NeZero n := ⟨hpos.ne'⟩
  have he := (lift_lower (K := Fin n) hk ha).trans
    (stable_test ht (base (K := Fin n) H) base_inj (lifted_state hk)
      (transitive hn k) (copies_positive ha))
  rw [lift_one, per_copies, Fintype.card_fin, ← Complex.ofReal_natCast,
    real_mul_re, re_power (Complex.nonneg_iff.mp hk.pos.one).2.symm,
    re_power (permanent_im_eq_zero ha), mul_assoc, ← mul_pow] at he
  exact he

theorem take_roots {a b c : ℝ} (hb : 0 ≤ b) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ c * b ^ n) : a ≤ b := by
  by_contra! hab
  rcases hb.eq_or_lt with he | he
  · rw [← he] at hab h
    exact hab.not_ge (by simpa using h 1 (by decide))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c (show 1 < a / b from (one_lt_div he).mpr hab)
  have hp : 0 < n := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, pow_zero] at hn
    exact hc.not_gt hn)
  rw [div_pow, lt_div_iff₀ (pow_pos he _)] at hn
  exact hn.not_ge (h n hp)

theorem terminal [Nonempty I] (ht : TransitiveTests) (hn : Transitive (normalizing H)) :
    Bound H := by
  intro A ha k hk
  exact take_roots (mul_nonneg (Complex.nonneg_iff.mp hk.pos.one).1 (permanent_re_nonneg ha))
    (by exact_mod_cast (show 1 ≤ Fintype.card (normalizing H) from Fintype.card_pos))
    (power_bound ht hn hk ha)

end LiebTransitive.Amplify

end
