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
  funext j; fin_cases j <;> simp [uN, uNat, u7v, extN]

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

/-! ## J21 Target B — `hodd_P0_line` at general `k` -/

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

/-- Row `r` of `KP (2k+4)` applied to its own cross vector, in `gN` form. -/
theorem gN_crossVec (k : ℕ) (x y : Fin (2 * k + 4) → ℂ) (r : Fin (2 * k + 4)) :
    gN k (x r) (y r) (crossVec (KP (2 * k + 4) x y)) = 0 :=
  congrFun (mulVec_crossVec (KP (2 * k + 4) x y)) r

/-- **Every child level point satisfies `det MN(z, z̄) = 0`** (general `k`). -/
theorem child_det_MN (k : ℕ) (c : Fin (2 * k + 5) → ℂ) (hc : ∀ j, c j ≠ 0) (i : Fin (2 * k + 5))
    (hPi : crossVec (KP (2 * k + 4) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r)))
      ⟨k + 2, by omega⟩ ≠ 0) :
    let z := levelPointN (2 * k + 4)
      (crossVec (KP (2 * k + 4) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))))
    (MN k c (fun r => conj (c r)) (fun r => conj (c r) ^ (k + 3) - conj z * conj (c r) ^ (k + 2))
      (fun r => z * -(-c r) ^ (k + 2) - (-c r) ^ (k + 3))).det = 0 := by
  intro z
  set s := c ∘ i.succAbove with hs
  set w := crossVec (KP (2 * k + 4) s (fun r => conj (s r))) with hw
  have hwa : w ⟨k + 2, by omega⟩ ≠ 0 := hPi
  have hw0 : w 0 ≠ 0 := crossVec_even_P0_ne_zero (k + 1) s hPi
  have hz : z * w ⟨k + 2, by omega⟩ + w ⟨2 * k + 4, by omega⟩ = 0 := by
    have e1 : (⟨(2 * k + 4) / 2, by omega⟩ : Fin (2 * k + 4 + 1)) = ⟨k + 2, by omega⟩ := by
      ext; simp only; omega
    have e2 : (Fin.last (2 * k + 4)) = (⟨2 * k + 4, by omega⟩ : Fin (2 * k + 4 + 1)) := rfl
    show -w (Fin.last (2 * k + 4)) / w ⟨(2 * k + 4) / 2, by omega⟩ * w ⟨k + 2, by omega⟩ +
      w ⟨2 * k + 4, by omega⟩ = 0
    rw [e1, div_mul_cancel₀ _ hwa, e2]; ring
  have hZ : conj z * w 0 - w ⟨k + 3, by omega⟩ = 0 := by
    have h := conj_levelPointN_even (k + 1) s
    have h' : conj z = w ⟨k + 3, by omega⟩ / w 0 := h
    rw [h', div_mul_cancel₀ _ hw0, sub_self]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨uN k (c i) (conj (c i)) w, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    simp only [uN, uNat, extN, Fin.val_zero, if_true, Pi.zero_apply, dif_pos (show 0 < 2 * k + 5 by omega),
      neg_mul, neg_eq_zero, mul_eq_zero] at this
    exact this.elim (hc i) hw0
  · funext r
    rw [MN_mulVec, hz, hZ, Pi.zero_apply]
    rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨t, rfl⟩
    · ring
    · have h1 : gN k (s t) (conj (s t)) w = 0 := gN_crossVec k s (fun r => conj (s r)) t
      have h2 : s t = c (i.succAbove t) := rfl
      rw [h2] at h1
      rw [h1]; ring

/-- **With `P₀ = 0`, every child level point lies on the real line**
`E₀ + (-1)^(k+3) Q₀(v)·z + G·z̄ = 0` (general `k`; `child_line_P0` at `k = 1`). -/
theorem child_line_P0N (k : ℕ) (c : Fin (2 * k + 5) → ℂ) (hc : ∀ j, c j ≠ 0)
    (hP0 : crossVec (KP (2 * k + 5) c (fun j => conj (c j))) 0 = 0) (i : Fin (2 * k + 5))
    (hPi : crossVec (KP (2 * k + 4) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r)))
      ⟨k + 2, by omega⟩ ≠ 0) :
    let z := levelPointN (2 * k + 4)
      (crossVec (KP (2 * k + 4) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))))
    (MN k c (fun r => conj (c r)) (fun r => conj (c r) ^ (k + 3)) (fun r => -(-c r) ^ (k + 3))).det +
      (-1) ^ (k + 3) * crossVec (KP (2 * k + 5) c (fun j => conj (c j))) ⟨k + 3, by omega⟩ * z +
      (MN k c (fun r => conj (c r)) (fun r => -conj (c r) ^ (k + 2))
        (fun r => -(-c r) ^ (k + 3))).det * conj z = 0 := by
  intro z
  have h := child_det_MN k c hc i hPi
  simp only at h
  rw [det_MN_expand, det_MN_D, det_MN_F, hP0] at h
  linear_combination h

/-- A kernel vector of the parent `KP (2k+5)` without its last column kills every child (general `k`). -/
theorem child_mulVec_of_parentN (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (hd : ∀ j, d j ≠ 0)
    (V : Fin (2 * k + 5) → ℂ)
    (hV : (KP (2 * k + 5) d (fun j => conj (d j))).submatrix id (Fin.last (2 * k + 5)).succAbove *ᵥ V = 0)
    (i : Fin (2 * k + 5)) :
    KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)) *ᵥ V = 0 := by
  funext r
  have h := congrFun hV (i.succAbove r)
  have e : ∀ l, (KP (2 * k + 5) d (fun j => conj (d j))) (i.succAbove r) ((Fin.last (2 * k + 5)).succAbove l) =
      conj (d (i.succAbove r)) * KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)) r l :=
    fun l => subRowsOdd_entry (k + 1) d (fun j => conj (d j)) i r l
  simp only [mulVec, dotProduct, Matrix.submatrix_apply, id, e, Pi.zero_apply] at h ⊢
  simp only [mul_assoc] at h
  rw [← Finset.mul_sum] at h
  exact (mul_eq_zero.1 h).resolve_left ((map_ne_zero _).2 (hd _))

/-- The level point of a rank-`(2k+4)` matrix read off any nonzero kernel vector (general `k`). -/
theorem levelPointN_of_ker (k : ℕ) (A : Matrix (Fin (2 * k + 4)) (Fin (2 * k + 5)) ℂ)
    (h3 : crossVec A ⟨k + 2, by omega⟩ ≠ 0)
    (V : Fin (2 * k + 5) → ℂ) (hV : A *ᵥ V = 0) (hV0 : V ≠ 0) :
    levelPointN (2 * k + 4) (crossVec A) = -V (Fin.last _) / V ⟨k + 2, by omega⟩ := by
  have hk := ker_eq_span_crossVec A ⟨k + 2, by omega⟩ h3
  have hmem : V ∈ LinearMap.ker A.mulVecLin := by simpa using hV
  rw [hk, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  have hs0 : s ≠ 0 := by rintro rfl; exact hV0 (by rw [← hs, zero_smul])
  have e3 := congrFun hs ⟨k + 2, by omega⟩
  have e6 := congrFun hs (Fin.last _)
  simp only [Pi.smul_apply, smul_eq_mul] at e3 e6
  have e : (⟨(2 * k + 4) / 2, by omega⟩ : Fin (2 * k + 4 + 1)) = ⟨k + 2, by omega⟩ := by
    ext; simp only; omega
  rw [levelPointN, e, ← e3, ← e6, neg_div, neg_div, mul_div_mul_left _ _ hs0]

/-- With `P₀ = 0`: `Q₀ = 0` forces `Q_{k+2} = 0` (odd Plücker via `kernel_eq_zero_of_P0`). -/
theorem QL_zero_of_P0_Q0 (k : ℕ) (d : Fin (2 * k + 5) → ℂ)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 = 0)
    (hQ0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) ⟨k + 3, by omega⟩ = 0) :
    crossVec (KP (2 * k + 5) d (fun j => conj (d j))) (Fin.last _) = 0 := by
  have h := kernel_eq_zero_of_P0 k d hP0 0
  rw [oddCircleEq_of_P0_zero _ _ hP0] at h
  change crossVec (KP (2 * k + 5) d (fun j => conj (d j))) ⟨k + 3, by omega⟩ *
      conj (crossVec (KP (2 * k + 5) d (fun j => conj (d j))) ⟨k + 3, by omega⟩) -
    crossVec (KP (2 * k + 5) d (fun j => conj (d j))) (Fin.last _) *
      conj (crossVec (KP (2 * k + 5) d (fun j => conj (d j))) (Fin.last _)) = 0 at h
  rw [hQ0, zero_mul, zero_sub, neg_eq_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact (map_eq_zero _).1 h

/-- **Degenerate branch (general `k`).** If `P₀ = Q₀ = 0`, all `2k+5` child level points coincide. -/
theorem children_eq_of_P0_Q0N (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (hd : ∀ j, d j ≠ 0)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 = 0)
    (hQ0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) ⟨k + 3, by omega⟩ = 0)
    (hPi : ∀ i : Fin (2 * k + 5), crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
      (fun r => conj ((d ∘ i.succAbove) r))) ⟨k + 2, by omega⟩ ≠ 0) :
    ∃ p : ℂ, ∀ i : Fin (2 * k + 5),
      levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
        (fun r => conj ((d ∘ i.succAbove) r)))) = p := by
  have hL := QL_zero_of_P0_Q0 k d hP0 hQ0
  have hdet : ((KP (2 * k + 5) d (fun j => conj (d j))).submatrix id
      (Fin.last (2 * k + 5)).succAbove).det = 0 := by
    unfold crossVec at hL
    exact (mul_eq_zero.1 hL).resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨V, hV0, hV⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  exact ⟨-V (Fin.last _) / V ⟨k + 2, by omega⟩, fun i => levelPointN_of_ker k _ (hPi i) V
    (child_mulVec_of_parentN k d hd V hV i) hV0⟩

/-- **Target B (general `k`).** `2k+5` centres in general position with `P₀ = 0`: the `2k+5` child
level points lie on one generalized circle — a line (`lineS`). -/
theorem hodd_P0_line (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (h : GenPosN d)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 = 0)
    (hPi : ∀ i : Fin (2 * k + 5), crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
             (fun r => conj ((d ∘ i.succAbove) r))) ⟨k + 2, by omega⟩ ≠ 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      ∀ i : Fin (2 * k + 5), (↑(levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
        (fun r => conj ((d ∘ i.succAbove) r))))) : OnePoint ℂ) ∈ Y := by
  have hd : ∀ j, d j ≠ 0 := hc_of_genPos (by omega) d h
  by_cases hQ0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) ⟨k + 3, by omega⟩ = 0
  · obtain ⟨p, hp⟩ := children_eq_of_P0_Q0N k d hd hP0 hQ0 hPi
    refine ⟨Clifford.lineS p 1, Or.inr ⟨p, 1, one_ne_zero, rfl⟩, fun i => ?_⟩
    refine Set.mem_insert_of_mem _ ⟨_, ⟨0, ?_⟩, rfl⟩
    rw [hp i]; simp
  · have hl0 : (-1 : ℂ) ^ (k + 3) * crossVec (KP (2 * k + 5) d (fun j => conj (d j))) ⟨k + 3, by omega⟩ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hQ0
    obtain ⟨p, u, hu, ht⟩ := collinear_of_reallin
      (fun i : Fin (2 * k + 5) => levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
        (fun r => conj ((d ∘ i.succAbove) r))))) 0
      ((-1 : ℂ) ^ (k + 3) * crossVec (KP (2 * k + 5) d (fun j => conj (d j))) ⟨k + 3, by omega⟩)
      (MN k d (fun r => conj (d r)) (fun r => -conj (d r) ^ (k + 2)) (fun r => -(-d r) ^ (k + 3))).det
      (MN k d (fun r => conj (d r)) (fun r => conj (d r) ^ (k + 3)) (fun r => -(-d r) ^ (k + 3))).det hl0
      (fun i => by
        have hl := child_line_P0N k d hd hP0 i (hPi i)
        simp only at hl
        linear_combination hl)
    refine ⟨Clifford.lineS p u, Or.inr ⟨p, u, hu, rfl⟩, fun i => ?_⟩
    obtain ⟨t, htt⟩ := ht i
    refine Set.mem_insert_of_mem _ ⟨_, ⟨t, ?_⟩, rfl⟩
    rw [Complex.real_smul]
    exact htt

/-- **Mandatory consistency check:** J19's `hodd_one_P0_line`, re-derived as `hodd_P0_line 1`. -/
theorem hodd_one_P0_line' (d : Fin 7 → ℂ) (h : GenPosN d)
    (hP0 : crossVec (KP 7 d (fun j => conj (d j))) 0 = 0)
    (hPi : ∀ i : Fin 7, crossVec (KP 6 (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r))) ⟨3, by omega⟩ ≠ 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      ∀ i : Fin 7, (↑(levelPointN 6 (crossVec (KP 6 (d ∘ i.succAbove)
        (fun r => conj ((d ∘ i.succAbove) r))))) : OnePoint ℂ) ∈ Y :=
  hodd_P0_line 1 d h hP0 hPi

/-- Second cross-check: J17's seven-centre witness through the general-`k` theorem. -/
theorem d7_children_gcircleS'' :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧ ∀ i : Fin 7,
      (↑(levelPointN 6 (crossVec (KP 6 (d7 ∘ i.succAbove)
        (fun r => conj ((d7 ∘ i.succAbove) r))))) : OnePoint ℂ) ∈ Y :=
  hodd_P0_line 1 d7 d7_genPosN d7_P0 d7_children_P3

end Clifford.MorleyKernel

#print axioms Clifford.MorleyKernel.gN_crossVec
#print axioms Clifford.MorleyKernel.child_det_MN
#print axioms Clifford.MorleyKernel.child_line_P0N
#print axioms Clifford.MorleyKernel.child_mulVec_of_parentN
#print axioms Clifford.MorleyKernel.levelPointN_of_ker
#print axioms Clifford.MorleyKernel.QL_zero_of_P0_Q0
#print axioms Clifford.MorleyKernel.children_eq_of_P0_Q0N
#print axioms Clifford.MorleyKernel.hodd_P0_line
#print axioms Clifford.MorleyKernel.hodd_one_P0_line'
#print axioms Clifford.MorleyKernel.d7_children_gcircleS''
#check @Clifford.MorleyKernel.rowRelN
#check @Clifford.MorleyKernel.MN_mulVec
#check @Clifford.MorleyKernel.det_MN_left
#check @Clifford.MorleyKernel.det_MN_right
#check @Clifford.MorleyKernel.det_MN_expand
#check @Clifford.MorleyKernel.det_MN_D
#check @Clifford.MorleyKernel.det_MN_F
#check @Clifford.MorleyKernel.sign_sigN
#check @Clifford.MorleyKernel.sigN_one
#check @Clifford.MorleyKernel.MN_one
#check @Clifford.MorleyKernel.uN_one
#check @Clifford.MorleyKernel.child_det_MN
#check @Clifford.MorleyKernel.child_line_P0N
#check @Clifford.MorleyKernel.children_eq_of_P0_Q0N
#check @Clifford.MorleyKernel.hodd_P0_line
#check @Clifford.MorleyKernel.hodd_one_P0_line'
#check @Clifford.MorleyKernel.d7_children_gcircleS''
