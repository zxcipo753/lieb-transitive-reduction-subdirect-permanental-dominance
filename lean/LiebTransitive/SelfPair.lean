module

public import LiebTransitive.Dominance
public import LiebTransitive.LiebBlock

@[expose] public section

noncomputable section

namespace LiebTransitive

open Equiv Finset
open scoped Matrix Classical ComplexOrder

theorem Central.cycle {G : Type} [Group G] {k : G → ℂ}
    (h : Central k) (x y : G) : k (x * y) = k (y * x) := by
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using (h x (x * y)).symm

namespace Pairing

variable {G R S : Type} [Group G] [Group R] [Group S]

/-- If the two projections are p and q, use pairs of lifts with equal q-image.
Their images under p on the two halves give the Goursat self-pair. Working
with lifts retains a diagonal kernel, counted in `paired_ker`. -/
def fibre (q : G →* R) : Subgroup (G × G) where
  carrier := {z | q z.1 = q z.2}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    change q x.1 = q x.2 at hx
    change q y.1 = q y.2 at hy
    change q (x.1 * y.1) = q (x.2 * y.2)
    rw [map_mul, map_mul, hx, hy]
  inv_mem' := by
    intro x hx
    change q x.1 = q x.2 at hx
    change q x.1⁻¹ = q x.2⁻¹
    rw [map_inv, map_inv, hx]

def move (q : G →* R) (g : fibre q) (u : q.ker) : q.ker :=
  ⟨g.1.1 * u.1 * g.1.2⁻¹, show q (g.1.1 * u.1 * g.1.2⁻¹) = 1 from by
    rw [map_mul, map_mul, map_inv, show q u.1 = 1 from u.2,
      show q g.1.1 = q g.1.2 from g.2, mul_one, mul_inv_cancel]⟩

theorem move_mul (q : G →* R) (x y : fibre q) (u : q.ker) :
    move q (x * y) u = move q x (move q y u) := by
  apply Subtype.ext
  change x.1.1 * y.1.1 * u.1 * (x.1.2 * y.1.2)⁻¹ = x.1.1 * (y.1.1 * u.1 * y.1.2⁻¹) * x.1.2⁻¹
  group

theorem move_one (q : G →* R) (u : q.ker) : move q 1 u = u := by
  apply Subtype.ext
  change 1 * u.1 * 1⁻¹ = u.1
  simp

def moveEquiv (q : G →* R) (g : fibre q) : Perm q.ker where
  toFun := move q g
  invFun := move q g⁻¹
  left_inv x := by rw [← move_mul, inv_mul_cancel, move_one]
  right_inv x := by rw [← move_mul, mul_inv_cancel, move_one]

variable [Fintype G]

/-- For a trace function k, average the coefficient between u and xuy⁻¹.
The pair (x,y) permutes the kernel. Relabelling u proves centrality, and
the Gram family at (x,y) consists of the original vectors at xuy⁻¹. -/
def energyState (q : G →* R) (k : G → ℂ) (g : fibre q) :=
  ∑ u : q.ker, k (u.1⁻¹ * (move q g u).1)

theorem energy_one (q : G →* R) (k : G → ℂ) :
    energyState q k 1 = (Fintype.card q.ker : ℂ) * k 1 := by
  simp [energyState, move_one]

omit [Fintype G] in
theorem energy_rel (q : G →* R) {k : G → ℂ} (hc : Central k)
    (x y : fibre q) (u : q.ker) :
    k (u.1⁻¹ * (move q (x⁻¹ * y) u).1) = k ((move q x u).1⁻¹ * (move q y u).1) := by
  rw [move_mul]
  let w := (move q y u).1
  change k (u.1⁻¹ * (x.1.1⁻¹ * w * (x.1.2⁻¹)⁻¹)) =
    k ((x.1.1 * u.1 * x.1.2⁻¹)⁻¹ * w)
  refine Eq.trans ?_ (hc x.1.2 ((x.1.1 * u.1 * x.1.2⁻¹)⁻¹ * w))
  congr 1
  group

theorem energy_state (q : G →* R) {k : G → ℂ} (hk : State k) :
    State (energyState q k) := by
  constructor
  · obtain ⟨v,hv⟩ := hk.pos.gram
    apply PD.of_gram (fun x t => v (move q x t.1).1 t.2 : fibre q → q.ker × G → ℂ)
    intro x y
    simp only [energyState, energy_rel q hk.center, Fintype.sum_prod_type, hv]
  · intro t g
    unfold energyState
    rw [← Equiv.sum_comp (moveEquiv q t) (fun u => k (u.1⁻¹ * (move q g u).1))]
    apply sum_congr rfl
    intro u _
    rewrite [mul_assoc, energy_rel q hk.center, move_mul]
    rfl

def pairEquiv (q : G →* R) : G × q.ker ≃ fibre q where
  toFun z := ⟨(z.1, z.1 * z.2.1), show q z.1 = q (z.1 * z.2.1) from by
    rw [map_mul, show q z.2.1 = 1 from z.2.2, mul_one]⟩
  invFun z := (z.1.1, ⟨z.1.1⁻¹ * z.1.2, show q (z.1.1⁻¹ * z.1.2) = 1 from by
    rw [map_mul, map_inv, show q z.1.1 = q z.1.2 from z.2, inv_mul_cancel]⟩)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem fibre_count (q : G →* R) (F : G → G → ℂ) :
    (∑ h : G, ∑ a : q.ker, ∑ b : q.ker, F (h * a.1) (h * b.1)) =
    (Fintype.card q.ker : ℂ) * ∑ z : fibre q, F z.1.1 z.1.2 := by
  have he (a : q.ker) : (∑ h : G, ∑ b : q.ker, F (h * a.1) (h * b.1)) =
      ∑ z : fibre q, F z.1.1 z.1.2 := by
    rw [← Equiv.sum_comp (pairEquiv q) (fun z => F z.1.1 z.1.2), Fintype.sum_prod_type]
    change _ = ∑ x, ∑ b : q.ker, F x (x * b.1)
    rw [← Equiv.sum_comp (Equiv.mulRight a.1) (fun x => ∑ b : q.ker, F x (x * b.1))]
    apply sum_congr rfl
    intro h _
    rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun b : q.ker => F (h * a.1) (h * b.1))]
    exact sum_congr rfl fun b _ => congrArg (F (h * a.1)) (mul_assoc h a.1 b.1).symm
  rw [sum_comm]
  simp only [he, sum_const, card_univ, nsmul_eq_mul]

variable {I : Type}

def paired (p : G →* Perm I) (q : G →* R) : fibre q →* Perm (I ⊕ I) where
  toFun x := joinPerm (p x.1.1, p x.1.2)
  map_one' := by
    change joinPerm (p 1, p 1) = 1
    rw [map_one]
    apply Equiv.ext
    rintro (i | i) <;> rfl
  map_mul' x y := by
    change joinPerm (p (x.1.1 * y.1.1), p (x.1.2 * y.1.2)) = _
    rw [map_mul, map_mul]
    exact join_mul (p x.1.1, p x.1.2) (p y.1.1, p y.1.2)

def Joint (p : G →* S) (q : G →* R) : Prop :=
  ∀ {x y}, p x = p y → q x = q y → x = y

omit [Fintype G] in
theorem Joint.symm {p : G →* S} {q : G →* R} (h : Joint p q) : Joint q p :=
  fun {_ _} he hf => h hf he

theorem paired_ker {p : G →* Perm I} {q : G →* R} (h : Joint p q) :
    Fintype.card (paired p q).ker = Fintype.card p.ker := by
  have he (x : (paired p q).ker) :
      p x.1.1.1 = 1 ∧ p x.1.1.2 = 1 := by
    have hn : joinPerm (p x.1.1.1,p x.1.1.2) = joinPerm ((1 : Perm I), (1 : Perm I)) := by
      refine Eq.trans (show paired p q x.1 = 1 from x.2) ?_
      apply Equiv.ext
      rintro (i | i) <;> rfl
    exact Prod.mk.inj (join_inj hn)
  let t : (paired p q).ker → p.ker := fun x => ⟨x.1.1.1,(he x).1⟩
  refine Fintype.card_congr (Equiv.ofBijective t ?_)
  constructor
  · intro x y ht
    have h1 : x.1.1.1 = y.1.1.1 := congrArg Subtype.val ht
    refine Subtype.ext (Subtype.ext (Prod.ext h1 (h ((he x).2.trans (he y).2.symm) ?_)))
    exact (show q x.1.1.1 = q x.1.1.2 from x.1.2).symm.trans ((congrArg q h1).trans y.1.2)
  · intro x
    let z : fibre q := ⟨(x.1,x.1),rfl⟩
    have hz : paired p q z = 1 := by
      change joinPerm (p x.1,p x.1) = 1
      rw [show p x.1 = 1 from x.2]
      apply Equiv.ext
      rintro (i | i) <;> rfl
    exact ⟨⟨z,hz⟩,rfl⟩

def energy (q : G →* R) (k f : G → ℂ) :=
  eval (energyState q k) (fun x => f x.1.1 * star (f x.1.2))

theorem energy_le [Fintype I] [DecidableEq I] {p : G →* Perm I} {q : G →* R}
    (h : Joint p q) (hb : Bound (paired p q).range)
    {k : G → ℂ} (hk : State k) {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    (energy q k (fun x => mono A (p x))).re ≤
      (Fintype.card p.ker : ℝ) * (Fintype.card q.ker * (k 1).re) * A.permanent.re ^ 2 := by
  have ht := Bound.on_range (paired p q) hb (block_positive ha (psd_star ha)) (energy_state q hk)
  have hv (x : fibre q) : mono (block A (A.map star)) (paired p q x) =
      mono A (p x.1.1) * star (mono A (p x.1.2)) := by
    change mono _ (joinPerm (p x.1.1, p x.1.2)) = _
    rw [mono_block, mono_star]
  simp only [hv, energy_one, per_block, per_star] at ht
  rw [← Complex.ofReal_natCast, real_mul_re, Complex.mul_re,
    permanent_im_eq_zero ha, zero_mul, sub_zero, Complex.star_def, Complex.conj_re] at ht
  refine ht.trans (le_of_eq ?_)
  rw [pow_two]
  congr 3
  convert paired_ker h

end Pairing

end LiebTransitive

end
