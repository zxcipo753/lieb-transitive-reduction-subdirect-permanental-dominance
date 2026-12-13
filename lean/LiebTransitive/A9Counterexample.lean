module

public import LiebTransitive.MatchingFamily
public import LiebTransitive.Blocks

@[expose] public section

noncomputable section

namespace LiebTransitive

open scoped Classical Matrix ComplexOrder
open Equiv SpecGate

namespace Nine

theorem witness : SpecGate.a9_pot_counterexample := by
  refine ⟨A9, positive, permanent, B *ᵥ test, ?_, ?_⟩
  · intro hz
    have he := mass_image
    rw [hz] at he
    norm_num [mass] at he
  · have ht := rayleigh_transfer B test (c := 10990780416) (by norm_num)
      (by rw [mass_image, mass_test]; norm_num)
    rw [permanent, B_gram]
    change 9540608 * (9980737920 : ℂ).re * mass (B *ᵥ test) ≤ _
    rw [Matrix.mulVec_mulVec] at ht
    norm_num
    linarith

end Nine

namespace Padding

variable {I J K : Type}

def liftPerm (e : I ⊕ J ≃ K) : Perm I →* Perm K where
  toFun p := Equiv.permCongr e (joinPerm (p, 1))
  map_one' := by
    have h : joinPerm ((1 : Perm I), (1 : Perm J)) = 1 := by
      apply Equiv.ext
      rintro (i | j) <;> rfl
    rw [h]
    exact Equiv.ext fun k => e.apply_symm_apply k
  map_mul' p q := by
    have he : joinPerm (p * q, (1 : Perm J)) =
        joinPerm (p, (1 : Perm J)) * joinPerm (q, (1 : Perm J)) := by
      apply Equiv.ext
      rintro (i | j) <;> rfl
    rw [he]
    apply Equiv.ext
    intro k
    simp

theorem lift_apply (e : I ⊕ J ≃ K) (p : Perm I) (i : I ⊕ J) :
    liftPerm e p (e i) = e (joinPerm (p, 1) i) := by
  change e (joinPerm (p, 1) (e.symm (e i))) = _
  rw [Equiv.symm_apply_apply]

theorem lift_inj (e : I ⊕ J ≃ K) : Function.Injective (liftPerm e) := by
  intro p q h
  apply Equiv.ext
  intro i
  have he := congrArg (fun r : Perm K => r (e (.inl i))) h
  change liftPerm e p (e (.inl i)) = liftPerm e q (e (.inl i)) at he
  rw [lift_apply, lift_apply] at he
  exact Sum.inl.inj (e.injective he)

theorem lift_swap [DecidableEq I] [DecidableEq K] (e : I ⊕ J ≃ K) (i j : I) :
    liftPerm e (swap i j) = swap (e (.inl i)) (e (.inl j)) := by
  apply Equiv.ext
  intro k
  obtain ⟨x, rfl⟩ := e.surjective k
  rw [lift_apply]
  cases x with
  | inl u =>
    change e (.inl (swap i j u)) = _
    by_cases h : u = i
    · simp [h]
    by_cases h' : u = j
    · simp [h']
    rw [swap_apply_of_ne_of_ne h h', swap_apply_of_ne_of_ne (by simp [h]) (by simp [h'])]
  | inr v =>
    rewrite [swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl

theorem lift_sign [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (e : I ⊕ J ≃ K) (p : Perm I) : Perm.sign (liftPerm e p) = Perm.sign p := by
  have hs (i j : I) : Perm.sign (liftPerm e (swap i j)) = Perm.sign (swap i j) := by
    by_cases hij : i = j
    · subst hij; rw [Equiv.swap_self]; change Perm.sign (liftPerm e 1) = Perm.sign 1; rw [map_one, map_one, map_one]
    rw [lift_swap, Perm.sign_swap (by simp [hij]), Perm.sign_swap hij]
  induction p using Equiv.Perm.swap_induction_on
  · simp
  · simp_all only [map_mul]

def liftAlt [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] (e : I ⊕ J ≃ K)
    (g : alternatingGroup I) : alternatingGroup K :=
  ⟨liftPerm e g.1, show Perm.sign (liftPerm e g.1) = 1 from (lift_sign e g.1).trans g.2⟩

def pad [DecidableEq J] (e : I ⊕ J ≃ K) (A : Matrix I I ℂ) : Matrix K K ℂ :=
  (block A 1).submatrix e.symm e.symm

theorem pad_entry [DecidableEq J] (e : I ⊕ J ≃ K) (A : Matrix I I ℂ)
    (i j : I ⊕ J) : pad e A (e i) (e j) = block A 1 i j := by simp [pad]

theorem pad_per [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (e : I ⊕ J ≃ K) (A : Matrix I I ℂ) : (pad e A).permanent = A.permanent := by
  rw [per_transport e (pad_entry e A), per_block, Matrix.permanent_one, mul_one]

theorem pad_mono [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
    (e : I ⊕ J ≃ K) (A : Matrix I I ℂ) (p : Perm I) :
    mono (pad e A) (liftPerm e p) = mono A p := by
  rw [mono_transport e (pad_entry e A) (lift_apply e p), mono_block]
  simp [mono, Matrix.one_apply]

theorem all_ge : SpecGate.an_pot_counterexample_all_ge_9 := by
  intro n hn
  let e : Fin 9 ⊕ Fin (n - 9) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨A, ha, hp, x, hx, hq⟩ := Nine.witness
  let l := liftAlt e
  have hi : Function.Injective l := fun _ _ h =>
    Subtype.ext (lift_inj e (congrArg Subtype.val h))
  have hg (g h : alternatingGroup (Fin 9)) :
      groupGram (alternatingGroup (Fin n)) (pad e A) (l g) (l h) =
        groupGram (alternatingGroup (Fin 9)) A g h := by
    change mono (pad e A) ((liftPerm e g.1)⁻¹ * liftPerm e h.1) = mono A (g.1⁻¹ * h.1)
    rw [← map_inv, ← map_mul, pad_mono]
  refine ⟨pad e A, (block_positive ha Matrix.PosSemidef.one).submatrix e.symm,
    ?_, extendZero l x, ?_, ?_⟩
  · rw [pad_per, hp]
    norm_num
  · intro h
    exact hx (funext fun i => (extendZero_at hi x i).symm.trans (congrFun h (l i)))
  · change 9540608 * (pad e A).permanent.re * mass (extendZero l x) ≤ _
    rw [mass_extend hi, form_extend hi hg, pad_per]
    exact hq

end Padding

end LiebTransitive

end
