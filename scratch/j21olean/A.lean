import J21Base

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

section J21
variable {R : Type*} [CommRing R]

def kpe (n : ℕ) (x y : R) (j : ℕ) : R :=
  if j ≤ n / 2 then (-x) ^ j * y ^ (n - n / 2 - j)
    else -((-x) ^ (j - (n / 2 + 1)) * y ^ (n - n / 2 - 1 - (j - (n / 2 + 1))))

theorem KP_eq_kpe (n : ℕ) (x y : Fin n → R) (r : Fin n) (j : Fin (n + 1)) :
    KP n x y r j = kpe n (x r) (y r) j := rfl

def extN {N : ℕ} (w : Fin N → R) (j : ℕ) : R := if h : j < N then w ⟨j, h⟩ else 0

theorem extN_fin {N : ℕ} (w : Fin N → R) (j : Fin N) : extN w j = w j := by
  simp [extN, j.isLt]

def gN (k : ℕ) (x y : R) (w : Fin (2 * k + 5) → R) : R :=
  ∑ j : Fin (2 * k + 5), kpe (2 * k + 4) x y j * w j

def colN (k : ℕ) (x y a b : R) (j : ℕ) : R :=
  if j = 0 then a else if j = 2 * k + 4 then b
    else kpe (2 * k + 5) x y (if j ≤ k + 2 then j else j + 1)

def uNat (k : ℕ) (xi yi : R) (W : ℕ → R) (j : ℕ) : R :=
  if j = 0 then -xi * W 0
    else if j ≤ k + 2 then -yi * W (j - 1) - xi * W j
    else if j = 2 * k + 4 then yi * W (k + 2)
    else -yi * W j - xi * W (j + 1)

def uN (k : ℕ) (xi yi : R) (w : Fin (2 * k + 5) → R) : Fin (2 * k + 5) → R :=
  fun j => uNat k xi yi (extN w) j

def MN (k : ℕ) (x y a b : Fin (2 * k + 5) → R) : Matrix (Fin (2 * k + 5)) (Fin (2 * k + 5)) R :=
  Matrix.of fun r j => colN k (x r) (y r) (a r) (b r) j

theorem rowRelN (k : ℕ) (x y xi yi z Z : R) (w : Fin (2 * k + 5) → R) :
    ∑ j : Fin (2 * k + 5), colN k x y (y ^ (k + 3) - Z * y ^ (k + 2))
        (z * -(-x) ^ (k + 2) - (-x) ^ (k + 3)) j * uN k xi yi w j
      - (yi * x - xi * y) * gN k x y w =
    -yi * (-x) ^ (k + 2) * (z * w ⟨k + 2, by omega⟩ + w ⟨2 * k + 4, by omega⟩) +
      xi * y ^ (k + 2) * (Z * w 0 - w ⟨k + 3, by omega⟩) := by
  set W := extN w with hW
  have hw0 : w 0 = W 0 := (extN_fin w 0).symm
  have hwa : w ⟨k + 2, by omega⟩ = W (k + 2) := (extN_fin w _).symm
  have hwb : w ⟨2 * k + 4, by omega⟩ = W (2 * k + 4) := (extN_fin w _).symm
  have hwc : w ⟨k + 3, by omega⟩ = W (k + 3) := (extN_fin w _).symm
  rw [hw0, hwa, hwb, hwc]
  set A := y ^ (k + 3) - Z * y ^ (k + 2) with hA
  set B := z * -(-x) ^ (k + 2) - (-x) ^ (k + 3) with hB
  have hS : ∑ j : Fin (2 * k + 5), colN k x y A B j * uN k xi yi w j =
      ∑ j ∈ Finset.range (2 * k + 5), colN k x y A B j * uNat k xi yi W j :=
    Fin.sum_univ_eq_sum_range (fun j => colN k x y A B j * uNat k xi yi W j) _
  have hG : gN k x y w = ∑ j ∈ Finset.range (2 * k + 5), kpe (2 * k + 4) x y j * W j := by
    rw [gN, ← Fin.sum_univ_eq_sum_range (fun j => kpe (2 * k + 4) x y j * W j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW, extN_fin]
  rw [hS, hG]
  set F : ℕ → R := fun j => colN k x y A B j * uNat k xi yi W j with hF
  set G : ℕ → R := fun j => kpe (2 * k + 4) x y j * W j with hGd
  set p : ℕ → R := fun t => (-x) ^ t * y ^ (k + 2 - t) with hp
  set q : ℕ → R := fun t => (-x) ^ t * y ^ (k + 1 - t) with hq
  have e1 : 2 * k + 5 = (k + 3) + (k + 2) := by omega
  have h4 : (2 * k + 4) / 2 = k + 2 := by omega
  have h5 : (2 * k + 5) / 2 = k + 2 := by omega
  have hG1 : ∑ j ∈ Finset.range (2 * k + 5), G j =
      ∑ t ∈ Finset.range (k + 3), p t * W t - ∑ t ∈ Finset.range (k + 2), q t * W (k + 3 + t) := by
    rw [e1, Finset.sum_range_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht := Finset.mem_range.1 ht
      simp only [hGd, kpe, h4, hp, if_pos (show t ≤ k + 2 by omega)]
      rw [show 2 * k + 4 - (k + 2) - t = k + 2 - t by omega]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht := Finset.mem_range.1 ht
      simp only [hGd, kpe, h4, hq, if_neg (show ¬ (k + 3 + t ≤ k + 2) by omega)]
      rw [show k + 3 + t - (k + 2 + 1) = t by omega, show 2 * k + 4 - (k + 2) - 1 - t = k + 1 - t by omega]
      ring
  have A0 : F 0 = A * (-xi * W 0) := by simp [hF, colN, uNat]
  have AL : F (k + 3 + (k + 1)) = B * (yi * W (k + 2)) := by
    rw [show k + 3 + (k + 1) = 2 * k + 4 by omega]
    simp only [hF, colN, uNat, if_neg (show 2 * k + 4 ≠ 0 by omega), if_true,
      if_neg (show ¬ (2 * k + 4 ≤ k + 2) by omega)]
  have A1 : ∀ t ∈ Finset.range (k + 2),
      F (t + 1) = (-x) ^ (t + 1) * y ^ (k + 2 - t) * (-yi * W t - xi * W (t + 1)) := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    simp only [hF, colN, uNat, kpe, h5, if_neg (show t + 1 ≠ 0 by omega),
      if_neg (show t + 1 ≠ 2 * k + 4 by omega), if_pos (show t + 1 ≤ k + 2 by omega),
      Nat.add_sub_cancel]
    rw [show 2 * k + 5 - (k + 2) - (t + 1) = k + 2 - t by omega]
  have A2 : ∀ t ∈ Finset.range (k + 1),
      F (k + 3 + t) = (-((-x) ^ (t + 1) * y ^ (k + 1 - t))) *
          (-yi * W (k + 3 + t) - xi * W (k + 3 + t + 1)) := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    simp only [hF, colN, uNat, kpe, h5, if_neg (show k + 3 + t ≠ 0 by omega),
      if_neg (show k + 3 + t ≠ 2 * k + 4 by omega), if_neg (show ¬ (k + 3 + t ≤ k + 2) by omega),
      if_neg (show ¬ (k + 3 + t + 1 ≤ k + 2) by omega)]
    rw [show k + 3 + t + 1 - (k + 2 + 1) = t + 1 by omega,
      show 2 * k + 5 - (k + 2) - 1 - (t + 1) = k + 1 - t by omega]
  have B1 := Finset.sum_range_succ' F (k + 2)
  have B2 := Finset.sum_range_succ (fun t => F (k + 3 + t)) (k + 1)
  rw [e1, Finset.sum_range_add, B1, B2, A0, AL, Finset.sum_congr rfl A1, Finset.sum_congr rfl A2, ← e1, hG1]
  have T1 : ∑ t ∈ Finset.range (k + 2), (-x) ^ (t + 1) * y ^ (k + 2 - t) * (-yi * W t - xi * W (t + 1)) =
      yi * x * ∑ t ∈ Finset.range (k + 2), p t * W t -
        xi * y * ∑ t ∈ Finset.range (k + 2), p (t + 1) * W (t + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht := Finset.mem_range.1 ht
    simp only [hp]
    rw [show k + 2 - t = (k + 2 - (t + 1)) + 1 by omega]
    ring
  have T2 : ∑ t ∈ Finset.range (k + 1), (-((-x) ^ (t + 1) * y ^ (k + 1 - t))) *
        (-yi * W (k + 3 + t) - xi * W (k + 3 + t + 1)) =
      -(yi * x) * ∑ t ∈ Finset.range (k + 1), q t * W (k + 3 + t) +
        xi * y * ∑ t ∈ Finset.range (k + 1), q (t + 1) * W (k + 3 + (t + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht := Finset.mem_range.1 ht
    simp only [hq]
    rw [show k + 1 - t = (k + 1 - (t + 1)) + 1 by omega, show k + 3 + t + 1 = k + 3 + (t + 1) by omega]
    ring
  rw [T1, T2]
  have P1 := Finset.sum_range_succ (fun t => p t * W t) (k + 2)
  have P2 := Finset.sum_range_succ' (fun t => p t * W t) (k + 2)
  have Q1 := Finset.sum_range_succ (fun t => q t * W (k + 3 + t)) (k + 1)
  have Q2 := Finset.sum_range_succ' (fun t => q t * W (k + 3 + t)) (k + 1)
  have pL : p (k + 2) = (-x) ^ (k + 2) := by simp [hp]
  have p0 : p 0 = y ^ (k + 2) := by simp [hp]
  have qL : q (k + 1) = (-x) ^ (k + 1) := by simp [hq]
  have q0 : q 0 = y ^ (k + 1) := by simp [hq]
  simp only [pL, p0, qL, q0, add_zero, show k + 3 + (k + 1) = 2 * k + 4 by omega] at P1 P2 Q1 Q2
  rw [hA, hB]
  linear_combination (-(yi * x)) * P1 + xi * y * P2 + yi * x * Q1 - xi * y * Q2

end J21
end Clifford.MorleyKernel

#print axioms Clifford.MorleyKernel.rowRelN
