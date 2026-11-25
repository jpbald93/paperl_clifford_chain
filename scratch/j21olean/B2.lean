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


/-- **Matrix form of the row relation** (general `k`, general in the `2k+5` centres). -/
theorem MN_mulVec (k : ℕ) (x y : Fin (2 * k + 5) → R) (xi yi z Z : R) (w : Fin (2 * k + 5) → R)
    (r : Fin (2 * k + 5)) :
    (MN k x y (fun r => y r ^ (k + 3) - Z * y r ^ (k + 2))
        (fun r => z * -(-x r) ^ (k + 2) - (-x r) ^ (k + 3)) *ᵥ uN k xi yi w) r =
      (yi * x r - xi * y r) * gN k (x r) (y r) w +
        (-yi * (-x r) ^ (k + 2) * (z * w ⟨k + 2, by omega⟩ + w ⟨2 * k + 4, by omega⟩) +
          xi * y r ^ (k + 2) * (Z * w 0 - w ⟨k + 3, by omega⟩)) := by
  have h := rowRelN k (x r) (y r) xi yi z Z w
  simp only [MN, mulVec, dotProduct, Matrix.of_apply]
  linear_combination h

theorem MN_col_zero (k : ℕ) (x y a b : Fin (2 * k + 5) → R) (r : Fin (2 * k + 5)) :
    MN k x y a b r 0 = a r := by simp [MN, colN]

theorem MN_col_last (k : ℕ) (x y a b : Fin (2 * k + 5) → R) (r : Fin (2 * k + 5)) :
    MN k x y a b r (Fin.last _) = b r := by
  simp only [MN, colN, Matrix.of_apply, Fin.val_last, if_neg (show 2 * k + 4 ≠ 0 by omega), if_true]

theorem MN_col_mid (k : ℕ) (x y a b a' b' : Fin (2 * k + 5) → R) (r : Fin (2 * k + 5))
    (j : Fin (2 * k + 5)) (h0 : (j : ℕ) ≠ 0) (hL : (j : ℕ) ≠ 2 * k + 4) :
    MN k x y a b r j = MN k x y a' b' r j := by
  simp only [MN, colN, Matrix.of_apply, if_neg h0, if_neg hL]

/-- Linearity of `det MN` in the first column. -/
theorem det_MN_left (k : ℕ) (x y a a' b : Fin (2 * k + 5) → R) (s : R) :
    (MN k x y (fun r => a r + s * a' r) b).det = (MN k x y a b).det + s * (MN k x y a' b).det := by
  have key : ∀ a₁ : Fin (2 * k + 5) → R, updateCol (MN k x y a b) 0 a₁ = MN k x y a₁ b := by
    intro a₁; ext r j
    by_cases h0 : (j : ℕ) = 0
    · have : j = 0 := Fin.ext h0
      subst this; rw [updateCol_self, MN_col_zero]
    · rw [updateCol_ne (fun e => h0 (by rw [e]; rfl))]
      by_cases hL : (j : ℕ) = 2 * k + 4
      · have : j = Fin.last _ := Fin.ext hL
        subst this; rw [MN_col_last, MN_col_last]
      · exact MN_col_mid k x y a b a₁ b r j h0 hL
  have : (fun r => a r + s * a' r) = a + s • a' := by funext r; simp
  rw [this, ← key (a + s • a'), det_updateCol_add, det_updateCol_smul, key, key]

/-- Linearity of `det MN` in the last column. -/
theorem det_MN_right (k : ℕ) (x y a b b' : Fin (2 * k + 5) → R) (s : R) :
    (MN k x y a (fun r => b r + s * b' r)).det = (MN k x y a b).det + s * (MN k x y a b').det := by
  have key : ∀ b₁ : Fin (2 * k + 5) → R, updateCol (MN k x y a b) (Fin.last _) b₁ = MN k x y a b₁ := by
    intro b₁; ext r j
    by_cases hL : (j : ℕ) = 2 * k + 4
    · have : j = Fin.last _ := Fin.ext hL
      subst this; rw [updateCol_self, MN_col_last]
    · rw [updateCol_ne (fun e => hL (by rw [e]; rfl))]
      by_cases h0 : (j : ℕ) = 0
      · have : j = 0 := Fin.ext h0
        subst this; rw [MN_col_zero, MN_col_zero]
      · exact MN_col_mid k x y a b a b₁ r j h0 hL
  have : (fun r => b r + s * b' r) = b + s • b' := by funext r; simp
  rw [this, ← key (b + s • b'), det_updateCol_add, det_updateCol_smul, key, key]

/-- **Bilinear expansion** at general `k`: `det = E₀ + z·D + Z·G + z Z·F`. -/
theorem det_MN_expand (k : ℕ) (x y : Fin (2 * k + 5) → R) (z Z : R) :
    (MN k x y (fun r => y r ^ (k + 3) - Z * y r ^ (k + 2))
        (fun r => z * -(-x r) ^ (k + 2) - (-x r) ^ (k + 3))).det =
      (MN k x y (fun r => y r ^ (k + 3)) (fun r => -(-x r) ^ (k + 3))).det +
        z * (MN k x y (fun r => y r ^ (k + 3)) (fun r => -(-x r) ^ (k + 2))).det +
        Z * (MN k x y (fun r => -y r ^ (k + 2)) (fun r => -(-x r) ^ (k + 3))).det +
        z * Z * (MN k x y (fun r => -y r ^ (k + 2)) (fun r => -(-x r) ^ (k + 2))).det := by
  have ea : (fun r => y r ^ (k + 3) - Z * y r ^ (k + 2)) =
      fun r => y r ^ (k + 3) + Z * (-y r ^ (k + 2)) := by funext r; ring
  have eb : (fun r => z * -(-x r) ^ (k + 2) - (-x r) ^ (k + 3)) =
      fun r => -(-x r) ^ (k + 3) + z * (-(-x r) ^ (k + 2)) := by funext r; ring
  rw [ea, eb, det_MN_left, det_MN_right, det_MN_right]
  ring

theorem kpe_P0 (k : ℕ) (x y : R) : kpe (2 * k + 5) x y 0 = y ^ (k + 3) := by
  simp only [kpe, Nat.zero_le, if_true, pow_zero, one_mul, Nat.sub_zero]
  congr 1; omega

theorem kpe_Q0 (k : ℕ) (x y : R) : kpe (2 * k + 5) x y (k + 3) = -y ^ (k + 2) := by
  have h5 : (2 * k + 5) / 2 = k + 2 := by omega
  simp only [kpe, h5, if_neg (show ¬ (k + 3 ≤ k + 2) by omega), Nat.sub_self, pow_zero, one_mul]
  congr 2; omega

theorem kpe_QL (k : ℕ) (x y : R) : kpe (2 * k + 5) x y (2 * k + 5) = -(-x) ^ (k + 2) := by
  have h5 : (2 * k + 5) / 2 = k + 2 := by omega
  simp only [kpe, h5, if_neg (show ¬ (2 * k + 5 ≤ k + 2) by omega)]
  rw [show 2 * k + 5 - (k + 2 + 1) = k + 2 by omega,
    show 2 * k + 5 - (k + 2) - 1 - (k + 2) = 0 by omega, pow_zero, mul_one]

/-- The `z`-coefficient is the parent coordinate `Q₀(v) = crossVec (KP (2k+5)) ⟨k+3⟩`, up to the
explicit sign `(-1)^(k+3)` (`= +1` at `k = 1`, recovering `det_M7_D`). -/
theorem det_MN_D (k : ℕ) (x y : Fin (2 * k + 5) → R) :
    (MN k x y (fun r => y r ^ (k + 3)) (fun r => -(-x r) ^ (k + 2))).det =
      (-1) ^ (k + 3) * crossVec (KP (2 * k + 5) x y) ⟨k + 3, by omega⟩ := by
  have e : MN k x y (fun r => y r ^ (k + 3)) (fun r => -(-x r) ^ (k + 2)) =
      (KP (2 * k + 5) x y).submatrix id (Fin.succAbove ⟨k + 3, by omega⟩) := by
    ext r j
    simp only [Matrix.submatrix_apply, id, KP_eq_kpe]
    have hv := val_succAbove (⟨k + 3, by omega⟩ : Fin (2 * k + 6)) j
    simp only [Fin.val_mk] at hv
    rw [hv]
    by_cases h0 : (j : ℕ) = 0
    · have : j = 0 := Fin.ext h0
      subst this; rw [MN_col_zero, Fin.val_zero, if_pos (show 0 < k + 3 by omega), kpe_P0]
    · by_cases hL : (j : ℕ) = 2 * k + 4
      · have : j = Fin.last _ := Fin.ext hL
        subst this; rw [MN_col_last, Fin.val_last, if_neg (show ¬ (2 * k + 4 < k + 3) by omega),
          show 2 * k + 4 + 1 = 2 * k + 5 by omega, kpe_QL]
      · simp only [MN, colN, Matrix.of_apply, if_neg h0, if_neg hL]
        congr 1
        by_cases hj : (j : ℕ) ≤ k + 2
        · rw [if_pos hj, if_pos (by omega)]
        · rw [if_neg hj, if_neg (by omega)]
  rw [e, crossVec]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-- The column permutation `sigN k = (cycleRange ⟨k+2⟩)⁻¹` (generalises `sig7`):
`0 ↦ k+2`, `j ↦ j-1` for `1 ≤ j ≤ k+2`, `j ↦ j` beyond. -/
def sigN (k : ℕ) : Equiv.Perm (Fin (2 * k + 5)) := (Fin.cycleRange ⟨k + 2, by omega⟩).symm

theorem sign_sigN (k : ℕ) : (Equiv.Perm.sign (sigN k) : ℤ) = (-1) ^ (k + 2) := by
  rw [sigN, Equiv.Perm.sign_symm, Fin.sign_cycleRange]; simp

theorem sigN_one : sigN 1 = sig7 := by
  ext j; fin_cases j <;> rfl

theorem val_cycleRange {n : ℕ} (i j : Fin n) :
    ((Fin.cycleRange i j : Fin n) : ℕ) = if (j : ℕ) < i then (j : ℕ) + 1 else if (j : ℕ) = i then 0 else j := by
  rcases lt_trichotomy j i with h | h | h
  · rw [Fin.coe_cycleRange_of_lt h, if_pos (Fin.lt_def.1 h)]
  · subst h; rw [Fin.coe_cycleRange_of_le le_rfl]; simp
  · have h' := Fin.lt_def.1 h
    rw [Fin.cycleRange_of_gt h, if_neg (by omega), if_neg (by omega)]

/-- The `z Z`-coefficient is `± P₀(v)`, sign `sign (sigN k) = (-1)^(k+2)` (`det_M7_F` at `k = 1`). -/
theorem det_MN_F (k : ℕ) (x y : Fin (2 * k + 5) → R) :
    (MN k x y (fun r => -y r ^ (k + 2)) (fun r => -(-x r) ^ (k + 2))).det =
      Equiv.Perm.sign (sigN k) * crossVec (KP (2 * k + 5) x y) 0 := by
  have e : (MN k x y (fun r => -y r ^ (k + 2)) (fun r => -(-x r) ^ (k + 2))).submatrix id
        (Fin.cycleRange ⟨k + 2, by omega⟩) =
      (KP (2 * k + 5) x y).submatrix id (Fin.succAbove 0) := by
    ext r j
    simp only [Matrix.submatrix_apply, id, KP_eq_kpe, Fin.succAbove_zero, Fin.val_succ]
    have hv := val_cycleRange (⟨k + 2, by omega⟩ : Fin (2 * k + 5)) j
    simp only at hv
    simp only [MN, colN, Matrix.of_apply]
    rw [hv]
    by_cases h1 : (j : ℕ) < k + 2
    · simp only [if_pos h1, if_neg (show (j : ℕ) + 1 ≠ 0 by omega),
        if_neg (show (j : ℕ) + 1 ≠ 2 * k + 4 by omega), if_pos (show (j : ℕ) + 1 ≤ k + 2 by omega)]
    · by_cases h2 : (j : ℕ) = k + 2
      · simp only [if_neg h1, if_pos h2, if_true]
        rw [h2, kpe_Q0]
      · simp only [if_neg h1, if_neg h2]
        by_cases hL : (j : ℕ) = 2 * k + 4
        · simp only [if_neg (show (j : ℕ) ≠ 0 by omega), if_pos hL]
          rw [hL, kpe_QL]
        · simp only [if_neg (show (j : ℕ) ≠ 0 by omega), if_neg hL,
            if_neg (show ¬ ((j : ℕ) ≤ k + 2) by omega)]
  have h := det_permute' (Fin.cycleRange (⟨k + 2, by omega⟩ : Fin (2 * k + 5)))
    (MN k x y (fun r => -y r ^ (k + 2)) (fun r => -(-x r) ^ (k + 2)))
  rw [e] at h
  have hs : ((Equiv.Perm.sign (Fin.cycleRange (⟨k + 2, by omega⟩ : Fin (2 * k + 5))) : ℤ) : R) =
      (-1) ^ (k + 2) := by rw [Fin.sign_cycleRange]; simp
  have hs' : ((Equiv.Perm.sign (sigN k) : ℤ) : R) = (-1) ^ (k + 2) := by
    rw [sign_sigN]; simp
  rw [hs] at h
  rw [hs', crossVec]
  simp only [Fin.val_zero, pow_zero, one_mul]
  rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp


/-- Consistency: at `k = 1` the merged matrix is J19's `M7g`. -/
theorem MN_one (x y a b : Fin 7 → R) : MN 1 x y a b = M7g x y a b := by
  ext r j; fin_cases j <;> simp [MN, colN, M7g, kpe] <;> ring

/-- Consistency: at `k = 1` the coefficient vector is J19's `u7v`. -/
theorem uN_one (xi yi : R) (w : Fin 7 → R) : uN 1 xi yi w = u7v xi yi w := by
  funext j; fin_cases j <;> simp [uN, uNat, u7v, extN] <;> rfl

end J21
end Clifford.MorleyKernel

#print axioms Clifford.MorleyKernel.rowRelN
#print axioms Clifford.MorleyKernel.MN_mulVec
#print axioms Clifford.MorleyKernel.det_MN_left
#print axioms Clifford.MorleyKernel.det_MN_right
#print axioms Clifford.MorleyKernel.det_MN_expand
#print axioms Clifford.MorleyKernel.det_MN_D
#print axioms Clifford.MorleyKernel.sign_sigN
#print axioms Clifford.MorleyKernel.sigN_one
#print axioms Clifford.MorleyKernel.det_MN_F
#print axioms Clifford.MorleyKernel.MN_one
#print axioms Clifford.MorleyKernel.uN_one
