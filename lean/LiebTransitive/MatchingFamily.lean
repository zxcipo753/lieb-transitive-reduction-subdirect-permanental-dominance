module

public import LiebTransitive.Matching

@[expose] public section

noncomputable section

namespace LiebTransitive.Nine

open scoped Classical Matrix
open Equiv Finset

/-- There is one unmatched position. Each of the other eight positions has
a pair number and an endpoint number. -/
def mark (s : Slot) (i : Plane) : Point := if i = 0 then left s else right s

def arrange (f : Slot → Plane → Point) : Point → Point :=
  ![0, f 0 0, f 0 1, f 1 0, f 1 1, f 2 0, f 2 1, f 3 0, f 3 1]

theorem mark_inj : ∀ s t : Slot, ∀ i j : Plane,
    mark s i = mark t j → s = t ∧ i = j := by decide +kernel

theorem mark_cases : ∀ x : Point, x = 0 ∨ ∃ s i, x = mark s i := by decide +kernel

theorem arrange_mark (f : Slot → Plane → Point) (s : Slot) (i : Plane) :
    arrange f (mark s i) = f s i := by fin_cases s <;> fin_cases i <;> rfl

abbrev Orderings := Perm Slot × (Slot → Perm Plane)

/-- Permute the four pairs and independently orient their two endpoints. -/
def reorder (c : Orderings) : Perm Point where
  toFun := arrange (fun s i => mark (c.1 s) (c.2 s i))
  invFun := arrange (fun s i => mark (c.1.symm s) ((c.2 (c.1.symm s)).symm i))
  left_inv x := by
    rcases mark_cases x with rfl | ⟨s,i,rfl⟩
    · rfl
    · simp only [arrange_mark, Equiv.symm_apply_apply]
  right_inv x := by
    rcases mark_cases x with rfl | ⟨s,i,rfl⟩
    · rfl
    · simp only [arrange_mark, Equiv.apply_symm_apply]

theorem reorder_mark (c : Orderings) (s : Slot) (i : Plane) :
    reorder c (mark s i) = mark (c.1 s) (c.2 s i) :=
  arrange_mark (fun t j => mark (c.1 t) (c.2 t j)) s i

theorem reorder_inj : Function.Injective reorder := by
  intro c d h
  have he (s : Slot) (i : Plane) : c.1 s = d.1 s ∧ c.2 s i = d.2 s i := by
    apply mark_inj
    rw [← reorder_mark, ← reorder_mark, h]
  exact Prod.ext (Equiv.ext fun s => (he s 0).1)
    (funext fun s => Equiv.ext fun i => (he s i).2)

theorem reorder_one : reorder 1 = 1 := by
  apply Equiv.ext
  intro x
  rcases mark_cases x with rfl | ⟨s,i,rfl⟩
  · rfl
  · rewrite [reorder_mark]; rfl

def compose (c d : Orderings) : Orderings :=
  (c.1 * d.1, fun s => c.2 (d.1 s) * d.2 s)

theorem reorder_comp (c d : Orderings) : reorder (compose c d) = reorder c * reorder d := by
  apply Equiv.ext
  intro x
  rcases mark_cases x with rfl | ⟨s,i,rfl⟩
  · rfl
  · rewrite [Perm.mul_apply, reorder_mark, reorder_mark, reorder_mark]
    rfl

theorem reorder_flip : reorder (1, fun s => if s = 0 then swap 0 1 else 1) = flip := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def presentations (p : Perm Point) := Set.range (fun c => p * reorder c)

/-- An unordered matching is the class of its ordered presentations. -/
def Matching4 := ↥(Set.range presentations)

def forgetOrder (p : Perm Point) : Matching4 := ⟨presentations p,p,rfl⟩

theorem forget_surj : Function.Surjective forgetOrder := by
  rintro ⟨_,p,rfl⟩
  exact ⟨p,rfl⟩

noncomputable instance : Fintype Matching4 := Fintype.ofSurjective forgetOrder forget_surj

theorem same_class (p : Perm Point) (c : Orderings) :
    forgetOrder (p * reorder c) = forgetOrder p := by
  apply Subtype.ext
  change presentations (p * reorder c) = presentations p
  have hi : Function.Injective (compose c) := by
    intro x y h
    have he := congrArg reorder h
    rw [reorder_comp, reorder_comp] at he
    exact reorder_inj (mul_left_cancel he)
  apply Set.ext
  intro x
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨compose c d, by dsimp only; rw [reorder_comp, mul_assoc]⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨u,rfl⟩ := Finite.injective_iff_surjective.mp hi d
    exact ⟨u, by dsimp only; rw [reorder_comp, mul_assoc]⟩

theorem even_presentations (m : Matching4) : ∃ g : Alt, forgetOrder g.1 = m := by
  obtain ⟨p,rfl⟩ := forget_surj m
  by_cases h : p ∈ alternatingGroup Point
  · exact ⟨⟨p,h⟩,rfl⟩
  refine ⟨⟨p * flip, (flip_mem p).mpr h⟩, ?_⟩
  change forgetOrder (p * flip) = forgetOrder p
  rw [← reorder_flip, same_class]

def representative (m : Matching4) : Alt := Classical.choose (even_presentations m)

theorem rep_class (m : Matching4) : forgetOrder (representative m).1 = m :=
  Classical.choose_spec (even_presentations m)

def label (u : Matching4 × Orderings) := (representative u.1).1 * reorder u.2

theorem label_bij : Function.Bijective label := by
  have he (u : Matching4 × Orderings) : forgetOrder (label u) = u.1 :=
    (same_class _ _).trans (rep_class u.1)
  constructor
  · rintro ⟨m,c⟩ ⟨n,d⟩ h
    have hm : m = n := (he (m,c)).symm.trans ((congrArg forgetOrder h).trans (he (n,d)))
    subst n
    change (representative m).1 * reorder c = (representative m).1 * reorder d at h
    exact Prod.ext rfl (reorder_inj (mul_left_cancel h))
  · intro p
    have hp : p ∈ presentations p := ⟨1, by dsimp only; rw [reorder_one, mul_one]⟩
    have hh : presentations (representative (forgetOrder p)).1 = presentations p :=
      congrArg Subtype.val (rep_class (forgetOrder p))
    rw [← hh] at hp
    obtain ⟨c,hc⟩ := hp
    exact ⟨(forgetOrder p,c),hc⟩

theorem card_matchings : Fintype.card Matching4 = 945 := by
  have he := Fintype.card_congr (Equiv.ofBijective label label_bij)
  simp only [Orderings, Slot, Plane, Point, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin] at he
  have h2 : Nat.factorial 2 = 2 := by decide
  have h4 : Nat.factorial 4 = 24 := by decide
  have h9 : Nat.factorial 9 = 362880 := by decide
  have h24 : (2 : ℕ) ^ 4 = 16 := by decide
  rw [h2, h4, h9, h24] at he
  generalize Fintype.card Matching4 = m at he ⊢
  omega

def permuteWords (g : Alt) : Perm (Point → Plane) where
  toFun w := w ∘ g.1
  invFun w := w ∘ g.1.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

def matchingTest (m : Matching4) (w : Point → Plane) : ℂ :=
  test (permuteWords (representative m) w)

theorem test_mass (m : Matching4) : mass (matchingTest m) = 16 := by
  refine Eq.trans ?_ mass_test
  exact Equiv.sum_comp (permuteWords (representative m)) (fun w => ‖test w‖ ^ 2)

theorem test_image (m : Matching4) (g : Alt) :
    (B *ᵥ matchingTest m) g = (B *ᵥ test) ((representative m)⁻¹ * g) := by
  let r := representative m
  change (∑ w, B g w * test (permuteWords r w)) = ∑ w, B (r⁻¹ * g) w * test w
  rw [← Equiv.sum_comp (permuteWords r) (fun w => B (r⁻¹ * g) w * test w)]
  apply sum_congr rfl
  intro w _
  have he : permuteWords r w ∘ (r⁻¹ * g : Alt).1 = w ∘ g.1 := by
    funext i
    change w (r.1 (r.1⁻¹ (g.1 i))) = w (g.1 i)
    rw [Perm.inv_def, Equiv.apply_symm_apply]
  change word v (w ∘ g.1) * _ = word v (permuteWords r w ∘ _) * _
  rw [he]

theorem image_mass (m : Matching4) : mass (B *ᵥ matchingTest m) = 192 * 915898368 := by
  refine Eq.trans ?_ mass_image
  unfold mass
  simp only [test_image]
  exact Equiv.sum_comp (Equiv.mulLeft (representative m)⁻¹) (fun g => ‖(B *ᵥ test) g‖ ^ 2)

theorem matching_trace : (∑ m, mass (matchingTest m)) = 15120 := by
  simp only [test_mass, sum_const, card_univ, card_matchings, nsmul_eq_mul]
  norm_num

theorem matching_contraction :
    (∑ m, mass (B *ᵥ matchingTest m)) = (Fintype.card Alt : ℝ) * 915898368 := by
  have he := even_split (fun _ => 1) (fun _ => rfl)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_perm] at he
  have hc : (Fintype.card Alt : ℝ) = 181440 := by
    have h9 : (Fintype.card Point).factorial = 362880 := by decide
    rw [h9] at he
    have h := congrArg Complex.re he
    simp only [Complex.add_re, Complex.natCast_re] at h
    rw [show ((362880 : ℕ) : ℝ) = 362880 by norm_num] at h
    linarith
  rw [hc]
  simp only [image_mass, sum_const, card_univ, card_matchings, nsmul_eq_mul]
  norm_num

end LiebTransitive.Nine

end
