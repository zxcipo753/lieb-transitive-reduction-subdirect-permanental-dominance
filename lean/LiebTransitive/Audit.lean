module

public import LiebTransitive.Main

@[expose] public section

open scoped Classical Matrix ComplexOrder

namespace LiebTransitive.Audit

theorem spec_gate_lieb_transitive_reduction :
    SpecGate.lieb_transitive_reduction =
      ((∀ n : ℕ, 1 ≤ n → ∀ H : Subgroup (Equiv.Perm (Fin n)),
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : Representation ℂ H V), Representation.IsIrreducible ρ →
          ∀ A : Matrix (Fin n) (Fin n) ℂ, Matrix.PosSemidef A →
            ((Module.finrank ℂ V : ℂ)⁻¹ *
              ∑ g : H, Representation.character ρ g * ∏ i : Fin n, A i (g.1 i)).re ≤
                (Matrix.permanent A).re) ↔
       (∀ m : ℕ, 1 ≤ m → ∀ G : Subgroup (Equiv.Perm (Fin m)),
        (∀ i j : Fin m, ∃ g : G, g.1 i = j) →
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : Representation ℂ G V), Representation.IsIrreducible ρ →
          ∀ A : Matrix (Fin m) (Fin m) ℂ, Matrix.PosSemidef A →
            ((Module.finrank ℂ V : ℂ)⁻¹ *
              ∑ g : G, Representation.character ρ g * ∏ i : Fin m, A i (g.1 i)).re ≤
                (Matrix.permanent A).re)) :=
  rfl

theorem spec_gate_a9_pot_counterexample :
    SpecGate.a9_pot_counterexample =
      (∃ A : Matrix (Fin 9) (Fin 9) ℂ, Matrix.PosSemidef A ∧
        Matrix.permanent A = (9980737920 : ℂ) ∧
        ∃ x : alternatingGroup (Fin 9) → ℂ, x ≠ 0 ∧
          (9540608 : ℝ) * (Matrix.permanent A).re *
            (∑ g : alternatingGroup (Fin 9), ‖x g‖ ^ 2) ≤
              (8663835 : ℝ) * (dotProduct (star x) (Matrix.mulVec
                (fun g h : alternatingGroup (Fin 9) =>
                  ∏ i : Fin 9, A i ((g.1⁻¹ * h.1) i)) x)).re) :=
  rfl

theorem spec_gate_an_pot_counterexample_all_ge_9 :
    SpecGate.an_pot_counterexample_all_ge_9 =
      (∀ n : ℕ, 9 ≤ n →
        ∃ A : Matrix (Fin n) (Fin n) ℂ, Matrix.PosSemidef A ∧ 0 < (Matrix.permanent A).re ∧
          ∃ x : alternatingGroup (Fin n) → ℂ, x ≠ 0 ∧
            (9540608 : ℝ) * (Matrix.permanent A).re *
              (∑ g : alternatingGroup (Fin n), ‖x g‖ ^ 2) ≤
                (8663835 : ℝ) * (dotProduct (star x) (Matrix.mulVec
                  (fun g h : alternatingGroup (Fin n) =>
                    ∏ i : Fin n, A i ((g.1⁻¹ * h.1) i)) x)).re) :=
  rfl

theorem verified_bundle :
    SpecGate.lieb_transitive_reduction ∧ SpecGate.a9_pot_counterexample ∧
      SpecGate.an_pot_counterexample_all_ge_9 :=
  ⟨LiebTransitive.lieb_transitive_reduction, LiebTransitive.a9_pot_counterexample,
    LiebTransitive.an_pot_counterexample_all_ge_9⟩

end LiebTransitive.Audit

#print axioms LiebTransitive.lieb_transitive_reduction
#print axioms LiebTransitive.a9_pot_counterexample
#print axioms LiebTransitive.an_pot_counterexample_all_ge_9
#print axioms LiebTransitive.Audit.spec_gate_lieb_transitive_reduction
#print axioms LiebTransitive.Audit.spec_gate_a9_pot_counterexample
#print axioms LiebTransitive.Audit.spec_gate_an_pot_counterexample_all_ge_9
#print axioms LiebTransitive.Audit.verified_bundle
