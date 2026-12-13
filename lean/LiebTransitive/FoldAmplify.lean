module

public import LiebTransitive.GoursatEnergy
public import LiebTransitive.Amplify

@[expose] public section

noncomputable section

namespace LiebTransitive.Fold

open Equiv Finset Pairing
open scoped Matrix Classical ComplexOrder

variable {I J L X : Type} {H : Subgroup (Perm X)}

/-- Equal labels can be moved to one another by the normalizer. This is
preserved by diagonal transport and the new exchange of the two halves.
The matrix may vary freely because amplification uses only positivity
of the terms corresponding to the other normalizer elements. -/
def Cover (H : Subgroup (Perm X)) (c : X → L) : Prop :=
  ∀ i j, c i = c j → ∃ t : normalizing H, t.1 i = j

def side (p : normalizing H →* Perm I) : H →* Perm I :=
  p.comp (Subgroup.inclusion (self_normalizes H))

theorem side_turn (p : normalizing H →* Perm I) (t : normalizing H) (x : H) :
    side p (turn t x) = (p t)⁻¹ * side p x * p t := by
  unfold side
  rewrite [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
  rfl

def folded (p : normalizing H →* Perm I) (q : normalizing H →* Perm J) :=
  (paired (side p) (side q)).range

def diag (p : normalizing H →* Perm I) (t : normalizing H) : Perm (I ⊕ I) :=
  joinPerm (p t, p t)

theorem diag_mem (p : normalizing H →* Perm I) (q : normalizing H →* Perm J)
    (t : normalizing H) {z : Perm (I ⊕ I)} (hz : z ∈ folded p q) :
    (diag p t)⁻¹ * z * diag p t ∈ folded p q := by
  obtain ⟨x,rfl⟩ := hz
  have hx : side q x.1.1 = side q x.1.2 := x.2
  let y : fibre (side q) := ⟨(turn t x.1.1, turn t x.1.2),
    show side q (turn t x.1.1) = side q (turn t x.1.2) by rw [side_turn, side_turn, hx]⟩
  refine ⟨y, ?_⟩
  change joinPerm (side p (turn t x.1.1), side p (turn t x.1.2)) =
    (joinPerm (p t,p t))⁻¹ * joinPerm (side p x.1.1,side p x.1.2) * joinPerm (p t,p t)
  rewrite [side_turn, side_turn, ← join_inv, ← join_mul, ← join_mul]
  rfl

theorem diag_normal (p : normalizing H →* Perm I) (q : normalizing H →* Perm J)
    (t : normalizing H) : diag p t ∈ normalizing (folded p q) := by
  intro z
  apply propext
  refine ⟨fun hz => ?_, diag_mem p q t⟩
  have he := diag_mem p q t⁻¹ hz
  have hi : diag p t⁻¹ = (diag p t)⁻¹ := by rewrite [diag, map_inv, diag, ← join_inv]; rfl
  have heq : (diag p t⁻¹)⁻¹ * ((diag p t)⁻¹ * z * diag p t) * diag p t⁻¹ = z := by
    rw [hi]
    group
  rwa [heq] at he

def halfSwap (I : Type) : Perm (I ⊕ I) := Equiv.sumComm I I

theorem swap_mem (p : normalizing H →* Perm I) (q : normalizing H →* Perm J)
    {z : Perm (I ⊕ I)} (hz : z ∈ folded p q) :
    (halfSwap I)⁻¹ * z * halfSwap I ∈ folded p q := by
  obtain ⟨x,rfl⟩ := hz
  have hx : side q x.1.1 = side q x.1.2 := x.2
  refine ⟨⟨(x.1.2,x.1.1),hx.symm⟩, Equiv.ext ?_⟩
  rintro (i | i) <;> rfl

theorem swap_normal (p : normalizing H →* Perm I) (q : normalizing H →* Perm J) :
    halfSwap I ∈ normalizing (folded p q) := by
  intro z
  apply propext
  refine ⟨fun hz => ?_, swap_mem p q⟩
  have he := swap_mem p q hz
  have hh : (halfSwap I)⁻¹ * ((halfSwap I)⁻¹ * z * halfSwap I) * halfSwap I = z := by
    apply Equiv.ext
    intro i
    change Sum.swap (Sum.swap (z (Sum.swap (Sum.swap i)))) = z i
    simp
  rwa [hh] at he

theorem cover_fold (p : normalizing H →* Perm I) (q : normalizing H →* Perm J)
    (d : I → L) (hd : ∀ i j, d i = d j → ∃ t : normalizing H, p t i = j) :
    Cover (folded p q) (Sum.elim d d) := by
  rintro (i | i) (j | j) h <;> obtain ⟨t,ht⟩ := hd i j h
  · exact ⟨⟨diag p t, diag_normal p q t⟩, congrArg Sum.inl ht⟩
  · exact ⟨⟨halfSwap I * diag p t,
      (normalizing _).mul_mem (swap_normal p q) (diag_normal p q t)⟩, congrArg Sum.inr ht⟩
  · exact ⟨⟨halfSwap I * diag p t,
      (normalizing _).mul_mem (swap_normal p q) (diag_normal p q t)⟩, congrArg Sum.inl ht⟩
  · exact ⟨⟨diag p t, diag_normal p q t⟩, congrArg Sum.inr ht⟩

theorem restrict_action [Finite I] (u : I → X) (hu : Function.Injective u)
    (h : ∀ (t : normalizing H) i, ∃ j, u j = t.1 (u i)) :
    ∃ p : normalizing H →* Perm I, ∀ t i, u (p t i) = t.1 (u i) := by
  choose r hr using fun t : normalizing H => restrict_perm u hu t.1 (h t)
  refine ⟨{ toFun := r, map_one' := ?_, map_mul' := ?_ }, hr⟩
  · exact Equiv.ext fun i => hu (hr 1 i)
  · intro a b
    apply Equiv.ext
    intro i
    apply hu
    change u (r (a * b) i) = u (r a (r b i))
    rewrite [hr, hr, hr]
    rfl

theorem joined_action (e : I ⊕ J ≃ X) (p : normalizing H →* Perm I)
    (q : normalizing H →* Perm J)
    (hp : ∀ t i, e (.inl (p t i)) = t.1 (e (.inl i)))
    (hq : ∀ t i, e (.inr (q t i)) = t.1 (e (.inr i))) (g : H) (i : I ⊕ J) :
    g.1 (e i) = e (joinPerm (side p g, side q g) i) := by
  cases i with
  | inl x => exact (hp (Subgroup.inclusion (self_normalizes H) g) x).symm
  | inr y => exact (hq (Subgroup.inclusion (self_normalizes H) g) y).symm

theorem cut [Fintype X] [Fintype I] [Fintype J] [DecidableEq X]
    [DecidableEq I] [DecidableEq J] (e : I ⊕ J ≃ X)
    (p : normalizing H →* Perm I) (q : normalizing H →* Perm J)
    (hp : ∀ t i, e (.inl (p t i)) = t.1 (e (.inl i)))
    (hq : ∀ t i, e (.inr (q t i)) = t.1 (e (.inr i)))
    (hl : Bound (folded p q)) (hr : Bound (folded q p)) : Bound H := by
  have he := joined_action e p q hp hq
  have hj : Joint (side p) (side q) := by
    intro x y hx hy
    apply Subtype.ext
    apply Equiv.ext
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [he, he, hx, hy]
  intro A ha k hk
  let B := A.submatrix e e
  have hb : B.PosSemidef := ha.submatrix e
  have hm (g : H) : mono A g.1 =
      mono (leftBlock B) (side p g) * mono (rightBlock B) (side q g) :=
    (mono_transport (A := B) (B := A) e (fun _ _ => rfl) (he g)).trans (mono_join B _)
  have ht := combine hj hl hr hk (show (leftBlock B).PosSemidef from hb.submatrix Sum.inl)
    (show (rightBlock B).PosSemidef from hb.submatrix Sum.inr)
  simp only [hm]
  rw [per_transport (A := B) (B := A) e (fun _ _ => rfl)]
  exact ht.trans (mul_le_mul_of_nonneg_left (lieb_block hb) (Complex.nonneg_iff.mp hk.pos.one).1)

def Stage (n : ℕ) : Prop :=
  ∀ (X L : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype L],
    Fintype.card L = n → ∀ (H : Subgroup (Perm X)) (c : X → L), Cover H c → Bound H

theorem descend [Fintype I] [DecidableEq I] [Nonempty I] [Fintype L]
    (ih : ∀ m < Fintype.card L, Stage m)
    (p : normalizing H →* Perm I) (q : normalizing H →* Perm J)
    (c : X → L) (hc : Cover H c) (u : I → X) (hu : Function.Injective u)
    (hp : ∀ t i, u (p t i) = t.1 (u i)) (b : X)
    (hb : ∀ i, ∀ t : normalizing H, t.1 (u i) ≠ b) : Bound (folded p q) := by
  let M := {l : L // l ≠ c b}
  have hm : Fintype.card M < Fintype.card L := by
    refine Fintype.card_lt_of_injective_not_surjective (fun l : M => l.1)
      Subtype.val_injective ?_
    intro h
    obtain ⟨l,hl⟩ := h (c b)
    exact l.2 hl
  let d : I → M := fun i => ⟨c (u i), fun h => by
    obtain ⟨t,ht⟩ := hc _ _ h
    exact hb i t ht⟩
  apply ih _ hm (I ⊕ I) M rfl _ (Sum.elim d d)
  apply cover_fold
  intro i j h
  obtain ⟨t,ht⟩ := hc (u i) (u j) (congrArg Subtype.val h)
  exact ⟨t, hu ((hp t i).trans ht)⟩

/-- Split off a whole normalizer orbit. Each doubled side omits a label
of the discarded part, even if the new permutation degree is larger. -/
theorem stages (ht : TransitiveTests) (n : ℕ) : Stage n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X L _ _ _ _ hn H c hc
    subst n
    by_cases h : Transitive (normalizing H)
    · exact Amplify.terminal ht h
    unfold Transitive at h
    push Not at h
    obtain ⟨a,b,hab⟩ := h
    let P (x : X) := ∃ t : normalizing H, t.1 a = x
    have ha : P a := ⟨1,rfl⟩
    have hb : ¬ P b := fun ⟨t,ht'⟩ => hab t ht'
    have hi (t : normalizing H) (x : X) : P (t.1 x) ↔ P x := by
      constructor
      · rintro ⟨s,hs⟩
        exact ⟨t⁻¹ * s, show t.1⁻¹ (s.1 a) = x by rw [hs, Perm.inv_def, Equiv.symm_apply_apply]⟩
      · rintro ⟨s,rfl⟩; exact ⟨t * s,rfl⟩
    let S := {x // P x}
    let T := {x // ¬ P x}
    let _ : Nonempty S := ⟨⟨a,ha⟩⟩
    let _ : Nonempty T := ⟨⟨b,hb⟩⟩
    obtain ⟨p,hp⟩ := restrict_action (H := H) (fun i : S => i.1) Subtype.val_injective
      (fun t i => ⟨⟨t.1 i.1, (hi t i.1).mpr i.2⟩, rfl⟩)
    obtain ⟨q,hq⟩ := restrict_action (H := H) (fun j : T => j.1) Subtype.val_injective
      (fun t j => ⟨⟨t.1 j.1, fun h' => j.2 ((hi t j.1).mp h')⟩, rfl⟩)
    refine cut (Equiv.sumCompl P) p q hp hq ?_ ?_
    · exact descend ih p q c hc (fun i : S => i.1) Subtype.val_injective hp b
        fun i t he => hb (he ▸ (hi t i.1).mpr i.2)
    · exact descend ih q p c hc (fun j : T => j.1) Subtype.val_injective hq a
        fun j t he => j.2 ((hi t j.1).mp (he.symm ▸ ha))

theorem reduction : SpecGate.lieb_transitive_reduction := by
  constructor
  · exact fun h m hm G _ => h m hm G
  intro ht n hn H
  let _ : NeZero n := ⟨by omega⟩
  apply trace_iff_bound.mpr
  exact stages ht n (Fin n) (Fin n) (Fintype.card_fin n) H id
    (fun _ _ he => ⟨1,he⟩)

end LiebTransitive.Fold

end
