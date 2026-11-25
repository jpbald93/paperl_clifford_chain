import Clifford.Basic
import Clifford.General
import Clifford.Bridge
import Clifford.Clean
import Clifford.Mobius
import Clifford.MorleyKernel

/-!
# Layer-10 definition bridges

Bridges from the hand-rolled algebraic notions of `Clifford.Basic` / `Clifford.General` /
`Clifford.Mobius` / `Clifford.MorleyKernel` to their Mathlib counterparts:

* `det3`, `det4`, `det5`, `crs` ↦ `Matrix.det` (`Fin 3`, `Fin 4`, `Fin 5`, `Fin 2`);
* `triP`, `colD` ↦ `Collinear ℝ`;
* `cD` ↦ `EuclideanGeometry.Cospherical ∨ Collinear ℝ` (no extra hypothesis needed);
* `cycP` ↦ `cD 0 a b c` and hence `Cospherical {0, a, b, c} ∨ Collinear ℝ {0, a, b, c}`;
* `crossVec` (2×3 case) ↦ `crossProduct` (same sign convention);
* `mN`, `mD` ↦ `Matrix.det`, `miquel` ↦ a ratio of two `Matrix.det`s;
* `OnCircle3` ↦ `Cospherical` (definitional).
-/

namespace Clifford

open Complex ComplexConjugate EuclideanGeometry

section Det

variable {R : Type*} [CommRing R]

/-- `det3` is Mathlib's `Matrix.det` of the 3×3 matrix with rows `a`, `b`, `c`. -/
theorem det3_eq_det (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : R) :
    det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ =
      (Matrix.of ![![a₁, a₂, a₃], ![b₁, b₂, b₃], ![c₁, c₂, c₃]] : Matrix (Fin 3) (Fin 3) R).det := by
  rw [Matrix.det_fin_three]; simp [det3]; ring

/-- `crs x₁ x₂ y₁ y₂` is Mathlib's `Matrix.det` of the 2×2 matrix with rows `(y₁, x₁)`, `(y₂, x₂)`. -/
theorem crs_eq_det2 (x₁ x₂ y₁ y₂ : R) :
    crs x₁ x₂ y₁ y₂ = (Matrix.of ![![y₁, x₁], ![y₂, x₂]] : Matrix (Fin 2) (Fin 2) R).det := by
  rw [Matrix.det_fin_two]; simp [crs]

/-- Any 4×4 `Matrix.det` is `det4` of its entries (Laplace along row 0, `Matrix.det_succ_row_zero`). -/
theorem det_fin_four_eq_det4 (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = det4 (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 1 0) (A 1 1) (A 1 2) (A 1 3)
      (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 3 0) (A 3 1) (A 3 2) (A 3 3) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def, det4, det3]
  ring

/-- Any 5×5 `Matrix.det` is `det5` of its entries (Laplace along row 0, recursing to
`det_fin_four_eq_det4`). -/
theorem det_fin_five_eq_det5 (A : Matrix (Fin 5) (Fin 5) R) :
    A.det = det5 (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 1 4)
      (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4) (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 3 4)
      (A 4 0) (A 4 1) (A 4 2) (A 4 3) (A 4 4) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_four_eq_det4, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def, det5]
  ring

/-- `det4` is Mathlib's `Matrix.det` of the 4×4 matrix with rows `a`, `b`, `c`, `d`. -/
theorem det4_eq_det (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : R) :
    det4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ =
      (Matrix.of ![![a₁, a₂, a₃, a₄], ![b₁, b₂, b₃, b₄], ![c₁, c₂, c₃, c₄], ![d₁, d₂, d₃, d₄]] :
        Matrix (Fin 4) (Fin 4) R).det := by
  rw [det_fin_four_eq_det4]; rfl

/-- `det5` is Mathlib's `Matrix.det` of the 5×5 matrix with rows `a`, …, `e`. -/
theorem det5_eq_det (a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ d₄ d₅
    e₁ e₂ e₃ e₄ e₅ : R) :
    det5 a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ d₄ d₅ e₁ e₂ e₃ e₄ e₅ =
      (Matrix.of ![![a₁, a₂, a₃, a₄, a₅], ![b₁, b₂, b₃, b₄, b₅], ![c₁, c₂, c₃, c₄, c₅],
        ![d₁, d₂, d₃, d₄, d₅], ![e₁, e₂, e₃, e₄, e₅]] : Matrix (Fin 5) (Fin 5) R).det := by
  rw [det_fin_five_eq_det5]; rfl

/-- `mN` (Miquel numerator) is a Mathlib `Matrix.det`. -/
theorem mN_eq_det (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : R) :
    mN x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ =
      (Matrix.of ![![y₁, y₁ ^ 2, y₁ * x₁, x₁ ^ 2], ![y₂, y₂ ^ 2, y₂ * x₂, x₂ ^ 2],
        ![y₃, y₃ ^ 2, y₃ * x₃, x₃ ^ 2], ![y₄, y₄ ^ 2, y₄ * x₄, x₄ ^ 2]] :
        Matrix (Fin 4) (Fin 4) R).det := by
  rw [mN, det4_eq_det]

/-- `mD` (Miquel denominator) is a Mathlib `Matrix.det`. -/
theorem mD_eq_det (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : R) :
    mD x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ =
      (Matrix.of ![![y₁, y₁ ^ 2, y₁ * x₁, x₁], ![y₂, y₂ ^ 2, y₂ * x₂, x₂],
        ![y₃, y₃ ^ 2, y₃ * x₃, x₃], ![y₄, y₄ ^ 2, y₄ * x₄, x₄]] :
        Matrix (Fin 4) (Fin 4) R).det := by
  rw [mD, det4_eq_det]

/-- The 2×3 case of the generalized cross product `crossVec` is Mathlib's `crossProduct` of the
two rows, with the same sign convention. -/
theorem crossVec_eq_crossProduct (A : Matrix (Fin 2) (Fin 3) R) :
    Clifford.MorleyKernel.crossVec A = crossProduct (A 0) (A 1) := by
  funext j
  rw [cross_apply]
  fin_cases j <;>
    simp [Clifford.MorleyKernel.crossVec, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def]

end Det

/-- `miquel` is a ratio of two Mathlib `Matrix.det`s in the centres and their conjugates. -/
theorem miquel_eq_det_div (a b c d : ℂ) :
    miquel a b c d =
      (Matrix.of ![![conj a, conj a ^ 2, conj a * a, a ^ 2], ![conj b, conj b ^ 2, conj b * b, b ^ 2],
        ![conj c, conj c ^ 2, conj c * c, c ^ 2], ![conj d, conj d ^ 2, conj d * d, d ^ 2]] :
        Matrix (Fin 4) (Fin 4) ℂ).det /
      (Matrix.of ![![conj a, conj a ^ 2, conj a * a, a], ![conj b, conj b ^ 2, conj b * b, b],
        ![conj c, conj c ^ 2, conj c * c, c], ![conj d, conj d ^ 2, conj d * d, d]] :
        Matrix (Fin 4) (Fin 4) ℂ).det := by
  rw [miquel, mN_eq_det, mD_eq_det]

/-- `triP` (signed area determinant of three points `xᵢ + yᵢ i`) vanishes iff the points are
`Collinear ℝ`. -/
theorem triP_eq_zero_iff_collinear (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    triP x₁ x₂ x₃ y₁ y₂ y₃ = 0 ↔
      Collinear ℝ ({(x₁ + y₁ * Complex.I : ℂ), (x₂ + y₂ * Complex.I), (x₃ + y₃ * Complex.I)} :
        Set ℂ) := by
  rw [collinear_iff_conj_mul, Complex.ext_iff]
  simp only [triP, det3, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  constructor
  · intro h; constructor <;> nlinarith [h]
  · rintro ⟨-, h⟩; linarith

/-- `colD a b c` (the real collinearity determinant of `Clifford.Mobius`) vanishes iff
`Collinear ℝ {a, b, c}`. -/
theorem colD_eq_zero_iff_collinear (a b c : ℂ) :
    colD a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set ℂ) := by
  have e : colD a b c = triP a.re b.re c.re a.im b.im c.im := rfl
  rw [e, triP_eq_zero_iff_collinear, Complex.re_add_im, Complex.re_add_im, Complex.re_add_im]

/-- `cD` is Mathlib's `Matrix.det` of the rows `(|p|², re p, im p, 1)`. -/
theorem cD_eq_det (a b c q : ℂ) :
    cD a b c q = (Matrix.of ![![a.re ^ 2 + a.im ^ 2, a.re, a.im, 1],
      ![b.re ^ 2 + b.im ^ 2, b.re, b.im, 1], ![c.re ^ 2 + c.im ^ 2, c.re, c.im, 1],
      ![q.re ^ 2 + q.im ^ 2, q.re, q.im, 1]] : Matrix (Fin 4) (Fin 4) ℝ).det := by
  rw [det_fin_four_eq_det4]; rfl

/-- A set on which a nontrivial real equation `A |p|² + B re p + C im p + D = 0` holds is
cospherical or collinear. -/
theorem cospherical_or_collinear_of_eqn {S : Set ℂ} (A B C D : ℝ)
    (hne : ¬ (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0)) (a : ℂ) (ha : a ∈ S)
    (h : ∀ p ∈ S, A * (p.re ^ 2 + p.im ^ 2) + B * p.re + C * p.im + D = 0) :
    Cospherical S ∨ Collinear ℝ S := by
  by_cases hA : A = 0
  · right
    have hBC : B ^ 2 + C ^ 2 ≠ 0 := by
      intro h0
      have hB : B = 0 := by nlinarith
      have hC : C = 0 := by nlinarith
      have := h a ha
      rw [hA, hB, hC] at this
      exact hne ⟨hA, hB, hC, by linarith⟩
    rw [collinear_iff_of_mem (p₀ := a) ha]
    refine ⟨(C : ℂ) - B * I, fun p hp => ?_⟩
    set t : ℝ := ((p.re - a.re) * C - (p.im - a.im) * B) / (B ^ 2 + C ^ 2) with ht
    refine ⟨t, ?_⟩
    have hp' := h p hp
    have ha' := h a ha
    rw [hA] at hp' ha'
    have e : t * (B ^ 2 + C ^ 2) = (p.re - a.re) * C - (p.im - a.im) * B := by
      rw [ht]; field_simp
    clear_value t
    rw [vadd_eq_add, Complex.real_smul]
    apply Complex.ext
    · simp
      apply mul_left_cancel₀ hBC
      linear_combination B * (hp' - ha') - C * e
    · simp
      apply mul_left_cancel₀ hBC
      linear_combination C * (hp' - ha') + B * e
  · left
    set o : ℂ := ⟨-B / (2 * A), -C / (2 * A)⟩
    refine ⟨o, Real.sqrt ((B ^ 2 + C ^ 2) / (4 * A ^ 2) - D / A), fun p hp => ?_⟩
    have hp' := h p hp
    rw [Complex.dist_eq, Complex.norm_def]
    congr 1
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, o]
    field_simp
    linear_combination 16 * A * hp'

/-- `cD a b c q = 0` gives a nontrivial real circle-or-line equation through the four points
(a nonzero kernel vector of the `cD` matrix, `Matrix.exists_mulVec_eq_zero_iff`). -/
theorem exists_eqn_of_cD (a b c q : ℂ) (h : cD a b c q = 0) :
    ∃ A B C D : ℝ, ¬ (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧
      ∀ p ∈ ({a, b, c, q} : Set ℂ), A * (p.re ^ 2 + p.im ^ 2) + B * p.re + C * p.im + D = 0 := by
  rw [cD_eq_det, ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨v, hv, hMv⟩ := h
  refine ⟨v 0, v 1, v 2, v 3, fun ⟨h0, h1, h2, h3⟩ => hv ?_, ?_⟩
  · funext i; fin_cases i <;> simp [h0, h1, h2, h3]
  · have e : ∀ i, (Matrix.of ![![a.re ^ 2 + a.im ^ 2, a.re, a.im, 1],
      ![b.re ^ 2 + b.im ^ 2, b.re, b.im, 1], ![c.re ^ 2 + c.im ^ 2, c.re, c.im, 1],
      ![q.re ^ 2 + q.im ^ 2, q.re, q.im, 1]] : Matrix (Fin 4) (Fin 4) ℝ).mulVec v i = 0 :=
      fun i => by rw [hMv]; rfl
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> linarith

/-- **`cD` ↦ `Cospherical ∨ Collinear`.** The concyclicity determinant `cD a b c q` vanishes iff
the four points are `EuclideanGeometry.Cospherical` or `Collinear ℝ`. No nondegeneracy hypothesis
is needed (coincident points are covered by either disjunct). -/
theorem cD_eq_zero_iff (a b c q : ℂ) :
    cD a b c q = 0 ↔
      Cospherical ({a, b, c, q} : Set ℂ) ∨ Collinear ℝ ({a, b, c, q} : Set ℂ) := by
  constructor
  · intro h
    obtain ⟨A, B, C, D, hne, hS⟩ := exists_eqn_of_cD a b c q h
    exact cospherical_or_collinear_of_eqn A B C D hne a (by simp) hS
  · intro h
    obtain ⟨X, hX, hs⟩ := exists_gcircle h
    exact cD_eq_zero hX (hs (by simp)) (hs (by simp)) (hs (by simp)) (hs (by simp))

/-- `cycP` at a triple of centres is `-2 i · cD 0 a b c`. -/
theorem cycP_eq_cD (a b c : ℂ) :
    cycP a b c (conj a) (conj b) (conj c) = -2 * I * (cD 0 a b c : ℂ) := by
  have hr : cD 0 a b c = det4 0 0 0 1 (a.re ^ 2 + a.im ^ 2) a.re a.im 1
      (b.re ^ 2 + b.im ^ 2) b.re b.im 1 (c.re ^ 2 + c.im ^ 2) c.re c.im 1 := by
    simp [cD]
  rw [hr]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp [cycP, det4, det3, Complex.mul_re, Complex.mul_im]
    ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp [cycP, det4, det3, Complex.mul_re, Complex.mul_im]
    ring

/-- **`cycP` ↦ `Cospherical ∨ Collinear`.** `cycP` vanishes iff `M = 0` and the three centres lie
on one circle or one line. -/
theorem cycP_eq_zero_iff (a b c : ℂ) :
    cycP a b c (conj a) (conj b) (conj c) = 0 ↔
      Cospherical ({0, a, b, c} : Set ℂ) ∨ Collinear ℝ ({0, a, b, c} : Set ℂ) := by
  rw [cycP_eq_cD, ← cD_eq_zero_iff]
  have h2 : (-2 * I : ℂ) ≠ 0 := by
    apply mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [mul_eq_zero, or_iff_right h2, Complex.ofReal_eq_zero]

/-- `OnCircle3` is Mathlib's `Cospherical` (definitional). -/
theorem onCircle3_iff_cospherical (z₁ z₂ z₃ z : ℂ) :
    OnCircle3 z₁ z₂ z₃ z ↔ Cospherical ({z₁, z₂, z₃, z} : Set ℂ) := Iff.rfl

end Clifford
