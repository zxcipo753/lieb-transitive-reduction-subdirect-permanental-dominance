module

public import LiebTransitive.Polarization

@[expose] public section

noncomputable section

namespace LiebTransitive.Nine

open Finset Polarization
open scoped Matrix ComplexOrder

abbrev Point := Fin 9
abbrev Plane := Fin 2
abbrev Mask := Point → Bool

def a : Point → ℤ := ![1, 3, 3, 3, 3, 1, 1, 1, 1]
def b : Point → ℤ := ![0, 2, 0, -2, 0, 2, 0, -2, 0]
def c : Point → ℤ := ![0, 0, 2, 0, -2, 0, 2, 0, -2]

def v (i : Point) : Plane → ℂ := ![(a i : ℂ), (b i : ℂ) + (c i : ℂ) * Complex.I]
def V : Matrix Plane Point ℂ := fun k i => v i k
def A9 := Vᴴ * V

theorem positive : A9.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V

theorem entry (i j : Point) : A9 i j = ∑ k, star (v i k) * v j k := rfl

def total (s : Mask) (f : Point → ℤ) : ℤ := ∑ i, bit (s i) * f i

theorem column (s : Mask) (j : Point) :
    ∑ i, (bit (s i) : ℂ) * A9 i j =
      (total s a : ℂ) * v j 0 + ((total s b : ℂ) - total s c * Complex.I) * v j 1 := by
  simp only [total, Int.cast_sum, Int.cast_mul, sum_mul, sub_mul, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [entry, Fin.sum_univ_two]
  simp [v]
  ring

theorem polynomial (x z : ℂ) :
    ∏ i, (x * v i 0 + z * v i 1) =
      x * (81 * x ^ 4 - 16 * z ^ 4) * (x ^ 4 - 16 * z ^ 4) := by
  have hp (t : ℂ) :
      (t + z * 2) * (t + z * (2 * Complex.I)) *
      (t + z * (-2)) * (t + z * (-2 * Complex.I)) = t ^ 4 - 16 * z ^ 4 := by
    linear_combination (16 * z ^ 4 - 4 * t ^ 2 * z ^ 2) * Complex.I_sq
  calc
    _ = x * (((x * 3 + z * 2) * (x * 3 + z * (2 * Complex.I)) *
          (x * 3 + z * (-2))) * (x * 3 + z * (-2 * Complex.I))) *
        (((x + z * 2) * (x + z * (2 * Complex.I)) *
          (x + z * (-2))) * (x + z * (-2 * Complex.I))) := by
      norm_num [Point, v, a, b, c, Fin.prod_univ_succ]
      ring
    _ = _ := by rw [hp, hp]; ring

theorem coefficients (x z : ℂ) :
    ∏ i, (x * v i 0 + z * v i 1) =
      81 * x ^ 9 - 1312 * x ^ 5 * z ^ 4 + 256 * x * z ^ 8 := by
  rw [polynomial]
  ring

def fourthRe (x y : ℤ) := x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4

def fourthIm (x y : ℤ) := 4 * x * y ^ 3 - 4 * x ^ 3 * y

def quartic (m x y : ℤ) : ℤ :=
  m * ((81 * m ^ 4 - 16 * fourthRe x y) * (m ^ 4 - 16 * fourthRe x y) -
    256 * fourthIm x y ^ 2)

theorem quartic_re (m x y : ℤ) :
    ((m : ℂ) * (81 * (m : ℂ) ^ 4 - 16 * ((x : ℂ) - y * Complex.I) ^ 4) *
      ((m : ℂ) ^ 4 - 16 * ((x : ℂ) - y * Complex.I) ^ 4)).re = (quartic m x y : ℝ) := by
  have h (z : ℂ) : z ^ 4 = z * z * (z * z) := by ring
  simp [quartic, fourthRe, fourthIm, h, Complex.mul_re, Complex.mul_im]
  ring

def perTerm (s : Mask) : ℤ := parity s * quartic (total s a) (total s b) (total s c)

/-- The three polarized monomials for the nonzero coefficients.
Only real parts are needed since the permanent is real. -/
def momentZero (s : Mask) : ℤ := parity s * total s a ^ 9

def momentFour (s : Mask) : ℤ :=
  parity s * total s a ^ 5 * fourthRe (total s b) (total s c)

def momentEight (s : Mask) : ℤ :=
  parity s * total s a * (fourthRe (total s b) (total s c) ^ 2 -
    fourthIm (total s b) (total s c) ^ 2)

set_option maxHeartbeats 4000000 in
theorem moment_zero : cube 9 momentZero = (Nat.factorial 9 : ℤ) * 81 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem moment_four :
    cube 9 momentFour = (Nat.factorial 5 : ℤ) * Nat.factorial 4 * (-1312) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem moment_eight :
    cube 9 momentEight = (Nat.factorial 1 : ℤ) * Nat.factorial 8 * 256 := by
  decide +kernel

theorem factorial_sum :
    cube 9 perTerm = (Nat.factorial 9 : ℤ) * 81 ^ 2 +
      (Nat.factorial 5 : ℤ) * Nat.factorial 4 * (-1312) ^ 2 +
      (Nat.factorial 1 : ℤ) * Nat.factorial 8 * 256 ^ 2 := by
  have he : cube 9 perTerm = 81 * cube 9 momentZero - 1312 * cube 9 momentFour +
      256 * cube 9 momentEight := by
    simp only [cube_eq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    unfold perTerm quartic momentZero momentFour momentEight
    ring
  rw [he, moment_zero, moment_four, moment_eight]
  ring

theorem per_total : cube 9 perTerm = 9980737920 := by
  rw [factorial_sum]
  norm_num [Nat.factorial]

theorem permanent : A9.permanent = 9980737920 := by
  apply Complex.ext
  · rw [ryser, Complex.re_sum]
    have he : (∑ s : Mask, (perTerm s : ℝ)) = 9980737920 := by
      rw [← Int.cast_sum, ← cube_eq, per_total]
      norm_num
    refine Eq.trans ?_ (he.trans (by norm_num))
    apply sum_congr rfl
    intro s _
    simp only [column, polynomial]
    rw [Complex.mul_re, quartic_re]
    simp [perTerm]
  · rw [permanent_im_eq_zero positive]
    norm_num

def wedge (i j : Point) : ℂ := v i 0 * v j 1 - v i 1 * v j 0

def weight (i j : Point) : ℤ :=
  (a i * b j - b i * a j) ^ 2 + (a i * c j - c i * a j) ^ 2

theorem wedge_sq (i j : Point) : ‖wedge i j‖ ^ 2 = (weight i j : ℝ) := by
  simp [wedge, weight, v, Complex.sq_norm, Complex.normSq_apply]
  ring

def single (s : Mask) : ℤ := total s (fun i => a i ^ 2)

def pair (s : Mask) : ℤ :=
  ∑ i, ∑ j, bit (s i) * bit (s j) * weight i j

/-- The ordered sum of squared determinants uses only four sums over points.
Writing both cross terms keeps the expansion valid term by term. -/
def pairMoment (s : Mask) : ℤ :=
  let u := single s
  let w := total s (fun i => b i ^ 2 + c i ^ 2)
  let x := total s (fun i => a i * b i)
  let y := total s (fun i => a i * c i)
  u * w + w * u - 2 * (x * x + y * y)

theorem pair_moment (s : Mask) : pair s = pairMoment s := by
  simp only [pair, pairMoment, single, total, sum_mul]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold weight
  ring

/-- On maps into the selected subset there is one independent singleton
and four independent ordered pairs. Polarization cancels maps with collisions.
Each unordered matching has 4! · 2⁴ = 384 ordered presentations. -/
def matchTerm (s : Mask) : ℤ := parity s * (single s * pair s ^ 4)

set_option maxHeartbeats 8000000 in
theorem match_total : cube 9 matchTerm = 384 * 915898368 := by
  have he : matchTerm = fun s => parity s * (single s * pairMoment s ^ 4) := by
    funext s
    rw [matchTerm, pair_moment]
  rw [he]
  decide +kernel

end LiebTransitive.Nine

end
