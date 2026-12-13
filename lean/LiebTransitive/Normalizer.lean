module

public import LiebTransitive.Dominance
public import LiebTransitive.Blocks

@[expose] public section

noncomputable section

namespace LiebTransitive

open Equiv Finset
open scoped Classical Matrix ComplexOrder

variable {G R : Type} [Group G] {D : Sort*}

/-- Stabilizer under conjugation. Applied both to membership and to a coefficient. -/
def stable (f : G → D) : Subgroup G where
  carrier := {t | ∀ g, f (t⁻¹ * g * t) = f g}
  one_mem' := by intro g; simp
  mul_mem' := by
    intro a b ha hb g
    rw [show (a * b)⁻¹ * g * (a * b) = b⁻¹ * (a⁻¹ * g * a) * b by group,
      hb (a⁻¹ * g * a), ha g]
  inv_mem' := by
    intro a ha g
    exact (ha (a⁻¹⁻¹ * g * a⁻¹)).symm.trans (by congr 1; group)

def normalizing (H : Subgroup G) := stable (fun x => x ∈ H)

theorem normalizes_iff {H : Subgroup G} {t : G} (ht : t ∈ normalizing H) (x : G) :
    t⁻¹ * x * t ∈ H ↔ x ∈ H := Iff.of_eq (ht x)

theorem self_normalizes (H : Subgroup G) : H ≤ normalizing H := by
  intro t ht x
  apply propext
  constructor
  · intro he
    change t⁻¹ * x * t ∈ H at he
    have he' := H.mul_mem (H.mul_mem ht he) (H.inv_mem ht)
    rwa [show t * (t⁻¹ * x * t) * t⁻¹ = x by group] at he'
  · exact fun hx => H.mul_mem (H.mul_mem (H.inv_mem ht) hx) ht

def turn {H : Subgroup G} (t : normalizing H) : H →* H where
  toFun x := ⟨t.1⁻¹ * x.1 * t.1, (normalizes_iff t.2 x.1).mpr x.2⟩
  map_one' := by apply Subtype.ext; change _ * (1 : G) * _ = 1; group
  map_mul' x y := by
    apply Subtype.ext
    change t.1⁻¹ * (x.1 * y.1) * t.1 = (t.1⁻¹ * x.1 * t.1) * (t.1⁻¹ * y.1 * t.1)
    group

theorem turn_mul {H : Subgroup G} (s t : normalizing H) (x : H) :
    turn t (turn s x) = turn (s * t) x := by
  apply Subtype.ext
  change t.1⁻¹ * (s.1⁻¹ * x.1 * s.1) * t.1 = (s.1 * t.1)⁻¹ * x.1 * (s.1 * t.1)
  group

theorem turn_one {H : Subgroup G} (x : H) : turn 1 x = x := by
  apply Subtype.ext
  change 1⁻¹ * x.1 * 1 = x.1
  simp

theorem transfer_stable [Group R] [Fintype R] (p : R →* G) (f : R → ℂ) (t : G)
    (e : Perm R) (he : ∀ x, p (e x) = t⁻¹ * p x * t) (hf : ∀ x, f (e x) = f x) :
    t ∈ stable (transfer p f) := by
  intro g
  unfold transfer extendZero
  rw [← Equiv.sum_comp e (fun x => if p x = t⁻¹ * g * t then f x else 0)]
  simp only [he, hf, mul_left_inj, mul_right_inj]

theorem stable_range [Group R] [Fintype R] (p : R →* G) {f : R → ℂ}
    (hc : Central f) (x : R) : p x ∈ stable (transfer p f) := by
  refine transfer_stable p f _ ((Equiv.mulLeft x⁻¹).trans (Equiv.mulRight x)) ?_ (hc x)
  intro g
  change p (x⁻¹ * g * x) = _
  rw [map_mul, map_mul, map_inv]

variable {I J : Type}

def Transitive (H : Subgroup (Perm I)) : Prop := ∀ i j : I, ∃ g : H, g.1 i = j

def renamePerm (e : I ≃ J) : Perm I →* Perm J where
  toFun := Equiv.permCongr e
  map_one' := by ext i; simp
  map_mul' p q := by ext i; simp

def TransitiveTests : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ H : Subgroup (Perm (Fin n)),
    SpecGate.IsTransitivePermGroup H → SpecGate.HasTraceDominance H

theorem transitive_bound [Fintype I] [DecidableEq I] [Nonempty I]
    (h : TransitiveTests) {H : Subgroup (Perm I)} (ht : Transitive H) : Bound H := by
  let e := Fintype.equivFin I
  let p := (renamePerm e).comp H.subtype
  have hp : Function.Injective p := (Equiv.permCongr e).injective.comp Subtype.val_injective
  have hb : Bound p.range := by
    apply bound_of_trace
    apply h _ Fintype.card_pos
    intro i j
    obtain ⟨g,hg⟩ := ht (e.symm i) (e.symm j)
    refine ⟨⟨p g, g, rfl⟩, ?_⟩
    change e (g.1 (e.symm i)) = j
    rw [hg, Equiv.apply_symm_apply]
  intro A ha k hk
  let B := A.submatrix e.symm e.symm
  have he (i j : I) : B (e i) (e j) = A i j := by simp [B]
  have hm (g : H) : mono B (p g) = mono A g.1 := by
    apply mono_transport e he
    intro i
    change e (g.1 (e.symm (e i))) = _
    rw [Equiv.symm_apply_apply]
  have hq := Bound.injective p hb hp (show B.PosSemidef from ha.submatrix e.symm) hk
  simp only [hm, per_transport e he] at hq
  exact hq

theorem stable_test [Group R] [Fintype R] [Fintype I] [Nonempty I] [DecidableEq I]
    (h : TransitiveTests) (p : R →* Perm I) (hp : Function.Injective p)
    {f : R → ℂ} (hf : State f) (ht : Transitive (stable (transfer p f)))
    {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    (eval f (fun x => mono A (p x))).re ≤ (f 1).re * A.permanent.re := by
  let T := stable (transfer p f)
  let q : R →* T := p.codRestrict T (stable_range p hf.center)
  have he (g : T) : transfer q f g = transfer p f g.1 := by
    unfold transfer extendZero
    exact sum_congr rfl fun x _ => by
      by_cases h' : p x = g.1 <;> simp [q, h', Subtype.ext_iff]
  have hc : Central (transfer q f) := by
    intro t g
    rw [he, he]
    exact t.2 g.1
  have hi : Function.Injective q := fun _ _ e => hp (congrArg Subtype.val e)
  have hb := transitive_bound h ht A ha _ ⟨hf.pos.transfer q, hc⟩
  rw [eval_transfer, transfer_inj q hi] at hb
  exact hb

end LiebTransitive

end
