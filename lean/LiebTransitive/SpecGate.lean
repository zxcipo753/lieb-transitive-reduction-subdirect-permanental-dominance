module

public import Mathlib

@[expose] public section

open scoped Classical Matrix ComplexOrder

namespace LiebTransitive.SpecGate

def IsTransitivePermGroup {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ i j : Fin n, ∃ g : H, g.1 i = j

noncomputable def permMonomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (g : Equiv.Perm (Fin n)) : ℂ :=
  ∏ i : Fin n, A i (g i)

noncomputable def normalizedImmanant {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (Module.finrank ℂ V : ℂ)⁻¹ * ∑ g : H, ρ.character g * permMonomial A g.1

def HasTraceDominance {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V), Representation.IsIrreducible ρ →
    ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      (normalizedImmanant H ρ A).re ≤ (Matrix.permanent A).re

def lieb_transitive_reduction : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ H : Subgroup (Equiv.Perm (Fin n)), HasTraceDominance H) ↔
  (∀ m : ℕ, 1 ≤ m → ∀ G : Subgroup (Equiv.Perm (Fin m)),
    IsTransitivePermGroup G → HasTraceDominance G)

noncomputable def groupGram {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix H H ℂ :=
  fun g h => permMonomial A (g.1⁻¹ * h.1)

def a9_pot_counterexample : Prop :=
  ∃ A : Matrix (Fin 9) (Fin 9) ℂ, A.PosSemidef ∧
    Matrix.permanent A = (9980737920 : ℂ) ∧
    ∃ x : alternatingGroup (Fin 9) → ℂ, x ≠ 0 ∧
      (9540608 : ℝ) * (Matrix.permanent A).re * (∑ g : alternatingGroup (Fin 9), ‖x g‖ ^ 2) ≤
        (8663835 : ℝ) * (star x ⬝ᵥ (groupGram (alternatingGroup (Fin 9)) A *ᵥ x)).re

def an_pot_counterexample_all_ge_9 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef ∧ 0 < (Matrix.permanent A).re ∧
      ∃ x : alternatingGroup (Fin n) → ℂ, x ≠ 0 ∧
        (9540608 : ℝ) * (Matrix.permanent A).re * (∑ g : alternatingGroup (Fin n), ‖x g‖ ^ 2) ≤
          (8663835 : ℝ) * (star x ⬝ᵥ (groupGram (alternatingGroup (Fin n)) A *ᵥ x)).re

end LiebTransitive.SpecGate
