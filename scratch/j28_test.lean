import J25Base

#check @Clifford.MorleyKernel.stepEven_gen
#check @Clifford.MorleyKernel.stepOdd_gen
#check @Clifford.MorleyKernel.kernelCircle_isGCircleS
#check @Clifford.MorleyKernel.hodd_levelPoint
#check @Clifford.MorleyKernel.EptInf_child_eq_coe
#check @Clifford.MorleyKernel.EptInf_eq_coe
#check @Clifford.GenPosN.comp_succAbove

/-! ## J26: `heven_kernel` — the even step, kernel branch (rewiring only) -/

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

section J26

theorem heven_kernel (k : ℕ) (c : Fin (2*k+6) → ℂ) (h : GenPosN c) (i : Fin (2*k+6))
    (hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ ≠ 0)
    (hP0  : crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 ≠ 0)
    (hPi  : ∀ j : Fin (2*k+5), crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
              (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf (2*k+6) c ∈ Y ∧
      ∀ j : Fin (2*k+5), EptInf (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  set d : Fin (2*k+5) → ℂ := c ∘ i.succAbove with hd_def
  have hdg : GenPosN d := h.comp_succAbove i
  have hdc : ∀ j, d j ≠ 0 := hc_of_genPos (by omega) d hdg
  have hcc : ∀ j, c j ≠ 0 := hc_of_genPos (by omega) c h
  refine ⟨OnePoint.some ''
      {z : ℂ | oddCircleEq (k+2) (crossVec (KP (2*k+5) d (fun r => conj (d r)))) z = 0},
    kernelCircle_isGCircleS (k+2) _ hP0, ?_, ?_⟩
  · have hmid' : crossVec (KP (2*k+6) c (fun j => conj (c j)))
        ⟨(2*k+6)/2, by omega⟩ ≠ 0 := by
      have he : (⟨(2*k+6)/2, by omega⟩ : Fin (2*k+6+1)) = ⟨k+3, by omega⟩ := Fin.ext (by show (2*k+6)/2 = k+3; omega)
      rw [he]; exact hmid
    have hE : EptInf (2*k+6) c = Ept (2*k+6) c := EptInf_eq_coe (2*k+6) c hmid'
    rw [hE]
    refine ⟨levelPointN (2*k+6) (crossVec (KP (2*k+6) c (fun j => conj (c j)))), ?_, rfl⟩
    exact stepEven_gen (k+2) (by omega) c hcc hmid i
  · intro j
    rw [EptInf_child_eq_coe k d j (hPi j)]
    exact ⟨_, stepOdd_gen (k+1) d hdc j (hPi j), rfl⟩

end J26
end Clifford.MorleyKernel

#check @Clifford.MorleyKernel.heven_kernel
#print axioms Clifford.MorleyKernel.heven_kernel

/-! ## J28: branch (b) — the parent level point on the children's line -/

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

section J28
variable {R : Type*} [CommRing R]

theorem kpe5_lo (k : ℕ) (x y : R) (j : ℕ) (hj : j ≤ k + 2) :
    kpe (2 * k + 5) x y j = (-x) ^ j * y ^ (k + 3 - j) := by
  unfold kpe
  rw [if_pos (show j ≤ (2 * k + 5) / 2 by omega), show 2 * k + 5 - (2 * k + 5) / 2 - j = k + 3 - j by omega]

theorem kpe6_lo (k : ℕ) (x y : R) (j : ℕ) (hj : j ≤ k + 3) :
    kpe (2 * k + 6) x y j = (-x) ^ j * y ^ (k + 3 - j) := by
  unfold kpe
  rw [if_pos (show j ≤ (2 * k + 6) / 2 by omega), show 2 * k + 6 - (2 * k + 6) / 2 - j = k + 3 - j by omega]

theorem kpe5_hi (k : ℕ) (x y : R) (j : ℕ) (hj : k + 3 ≤ j) (hj' : j ≤ 2 * k + 5) :
    kpe (2 * k + 5) x y j = -((-x) ^ (j - (k + 3)) * y ^ (2 * k + 5 - j)) := by
  unfold kpe
  rw [if_neg (show ¬ j ≤ (2 * k + 5) / 2 by omega),
    show j - ((2 * k + 5) / 2 + 1) = j - (k + 3) by omega,
    show 2 * k + 5 - (2 * k + 5) / 2 - 1 - (j - (k + 3)) = 2 * k + 5 - j by omega]

theorem kpe6_hi (k : ℕ) (x y : R) (j : ℕ) (hj : k + 4 ≤ j) (hj' : j ≤ 2 * k + 6) :
    kpe (2 * k + 6) x y j = -((-x) ^ (j - (k + 4)) * y ^ (2 * k + 6 - j)) := by
  unfold kpe
  rw [if_neg (show ¬ j ≤ (2 * k + 6) / 2 by omega),
    show j - ((2 * k + 6) / 2 + 1) = j - (k + 4) by omega,
    show 2 * k + 6 - (2 * k + 6) / 2 - 1 - (j - (k + 4)) = 2 * k + 6 - j by omega]

end J28

/-- **The parent level point kills the subfamily's `MN` matrix.** The rows of the subfamily are
rows of the parent `KP (2k+6)`; the parent cross vector, with its column `Q₀ = k+3` moved to the
end (sign flipped), is a nonzero kernel vector once `z̄ V₀ = V_{k+4}` and `z V_{k+3} = −V_last`. -/
theorem parent_det_MN (k : ℕ) (c : Fin (2*k+6) → ℂ) (i : Fin (2*k+6))
    (hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ ≠ 0) :
    let z := levelPointN (2*k+6) (crossVec (KP (2*k+6) c (fun j => conj (c j))))
    (MN k (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))
      (fun r => conj ((c ∘ i.succAbove) r) ^ (k + 3) - conj z * conj ((c ∘ i.succAbove) r) ^ (k + 2))
      (fun r => z * -(-(c ∘ i.succAbove) r) ^ (k + 2) - (-(c ∘ i.succAbove) r) ^ (k + 3))).det = 0 := by
  intro z
  set V := crossVec (KP (2*k+6) c (fun j => conj (c j))) with hV
  have hV0 : V 0 ≠ 0 := crossVec_even_P0_ne_zero (k + 2) c hmid
  set W := extN V with hW
  have hz : z * W (k + 3) + W (2 * k + 6) = 0 := by
    have e1 : (⟨(2 * k + 6) / 2, by omega⟩ : Fin (2 * k + 6 + 1)) = ⟨k + 3, by omega⟩ := by
      ext; simp only; omega
    have e2 : (Fin.last (2 * k + 6)) = (⟨2 * k + 6, by omega⟩ : Fin (2 * k + 6 + 1)) := rfl
    have w3 : W (k + 3) = V ⟨k + 3, by omega⟩ := extN_fin V ⟨k + 3, by omega⟩
    have w6 : W (2 * k + 6) = V ⟨2 * k + 6, by omega⟩ := extN_fin V ⟨2 * k + 6, by omega⟩
    rw [w3, w6]
    show -V (Fin.last (2 * k + 6)) / V ⟨(2 * k + 6) / 2, by omega⟩ * V ⟨k + 3, by omega⟩ +
      V ⟨2 * k + 6, by omega⟩ = 0
    rw [e1, div_mul_cancel₀ _ hmid, e2]; ring
  have hZ : conj z * W 0 - W (k + 4) = 0 := by
    have h := conj_levelPointN_even (k + 2) c
    have h' : conj z = V ⟨k + 4, by omega⟩ / V 0 := h
    have w0 : W 0 = V 0 := extN_fin V (0 : Fin (2 * k + 6 + 1))
    have w4 : W (k + 4) = V ⟨k + 4, by omega⟩ := extN_fin V ⟨k + 4, by omega⟩
    rw [w0, w4, h', div_mul_cancel₀ _ hV0, sub_self]
  set U : ℕ → ℂ := fun j => if j = 2 * k + 4 then -W (k + 3) else if j ≤ k + 2 then W j else W (j + 2)
    with hU
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => U j, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    have w0 : W 0 = V 0 := extN_fin V (0 : Fin (2 * k + 6 + 1))
    simp only [hU, Fin.val_zero, if_neg (show (0 : ℕ) ≠ 2 * k + 4 by omega),
      if_pos (show (0 : ℕ) ≤ k + 2 by omega), Pi.zero_apply, w0] at this
    exact hV0 this
  · funext r
    set x := c (i.succAbove r) with hx
    set y := conj x with hy
    set A := y ^ (k + 3) - conj z * y ^ (k + 2) with hA
    set B := z * -(-x) ^ (k + 2) - (-x) ^ (k + 3) with hB
    set F : ℕ → ℂ := fun j => colN k x y A B j * U j with hF
    set G : ℕ → ℂ := fun j => kpe (2 * k + 6) x y j * W j with hG
    have hS : (MN k (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))
        (fun r => conj ((c ∘ i.succAbove) r) ^ (k + 3) - conj z * conj ((c ∘ i.succAbove) r) ^ (k + 2))
        (fun r => z * -(-(c ∘ i.succAbove) r) ^ (k + 2) - (-(c ∘ i.succAbove) r) ^ (k + 3)) *ᵥ
          fun j => U j) r = ∑ j ∈ Finset.range (2 * k + 5), F j := by
      rw [← Fin.sum_univ_eq_sum_range F]; rfl
    have hR : ∑ j ∈ Finset.range (2 * k + 6 + 1), G j = 0 := by
      have h := congrFun (mulVec_crossVec (KP (2*k+6) c (fun j => conj (c j)))) (i.succAbove r)
      rw [← Fin.sum_univ_eq_sum_range G]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
      simp only [hG]; rw [hW, extN_fin]; rfl
    rw [hS, Pi.zero_apply]
    have e1 : 2 * k + 5 = (k + 3) + (k + 2) := by omega
    have e2 : 2 * k + 6 + 1 = (k + 3) + (k + 4) := by omega
    have B1 := Finset.sum_range_succ' F (k + 2)
    have B2 := Finset.sum_range_succ (fun t => F (k + 3 + t)) (k + 1)
    have C1 := Finset.sum_range_succ' G (k + 2)
    have C2 := Finset.sum_range_succ' (fun t => G (k + 3 + t)) (k + 3)
    have C3 := Finset.sum_range_succ' (fun t => G (k + 3 + (t + 1))) (k + 2)
    have C4 := Finset.sum_range_succ (fun t => G (k + 3 + (t + 1 + 1))) (k + 1)
    beta_reduce at B2 C2 C3 C4
    rw [e2, Finset.sum_range_add, C1, C2, C3, C4] at hR
    rw [e1, Finset.sum_range_add, B1, B2]
    have T1 : ∑ t ∈ Finset.range (k + 2), F (t + 1) = ∑ t ∈ Finset.range (k + 2), G (t + 1) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht := Finset.mem_range.1 ht
      simp only [hF, hG, colN, hU, if_neg (show t + 1 ≠ 0 by omega),
        if_neg (show t + 1 ≠ 2 * k + 4 by omega), if_pos (show t + 1 ≤ k + 2 by omega)]
      rw [kpe5_lo k x y _ (by omega), kpe6_lo k x y _ (by omega)]
    have T2 : ∑ t ∈ Finset.range (k + 1), F (k + 3 + t) =
        ∑ t ∈ Finset.range (k + 1), G (k + 3 + (t + 1 + 1)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht := Finset.mem_range.1 ht
      simp only [hF, hG, colN, hU, if_neg (show k + 3 + t ≠ 0 by omega),
        if_neg (show k + 3 + t ≠ 2 * k + 4 by omega), if_neg (show ¬ (k + 3 + t ≤ k + 2) by omega)]
      rw [kpe5_hi k x y _ (by omega) (by omega), kpe6_hi k x y _ (by omega) (by omega),
        show k + 3 + t + 1 - (k + 3) = k + 3 + (t + 1 + 1) - (k + 4) by omega,
        show 2 * k + 5 - (k + 3 + t + 1) = 2 * k + 6 - (k + 3 + (t + 1 + 1)) by omega,
        show k + 3 + t + 2 = k + 3 + (t + 1 + 1) by omega]
    have hF0 : F 0 = A * W 0 := by
      simp only [hF, colN, hU, if_neg (show (0 : ℕ) ≠ 2 * k + 4 by omega),
        if_pos (show (0 : ℕ) ≤ k + 2 by omega), if_true]
    have hFL : F (k + 3 + (k + 1)) = B * -W (k + 3) := by
      rw [show k + 3 + (k + 1) = 2 * k + 4 by omega]
      simp only [hF, colN, hU, if_neg (show 2 * k + 4 ≠ 0 by omega), if_true]
    have hG0 : G 0 = y ^ (k + 3) * W 0 := by
      simp only [hG]; rw [kpe6_lo k x y _ (by omega)]; simp
    have hG3 : G (k + 3 + 0) = (-x) ^ (k + 3) * W (k + 3) := by
      simp only [hG, add_zero]; rw [kpe6_lo k x y _ (by omega)]; simp
    have hG4 : G (k + 3 + (0 + 1)) = -(y ^ (k + 2)) * W (k + 4) := by
      simp only [hG, zero_add]
      rw [kpe6_hi k x y _ (by omega) (by omega), show k + 3 + 1 - (k + 4) = 0 by omega,
        show 2 * k + 6 - (k + 3 + 1) = k + 2 by omega, show k + 3 + 1 = k + 4 by omega]
      ring
    have hGL : G (k + 3 + (k + 1 + 1 + 1)) = -((-x) ^ (k + 2)) * W (2 * k + 6) := by
      simp only [hG]
      rw [kpe6_hi k x y _ (by omega) (by omega), show k + 3 + (k + 1 + 1 + 1) - (k + 4) = k + 2 by omega,
        show 2 * k + 6 - (k + 3 + (k + 1 + 1 + 1)) = 0 by omega,
        show k + 3 + (k + 1 + 1 + 1) = 2 * k + 6 by omega]
      ring
    rw [T1, T2, hF0, hFL]
    rw [hG0, hG3, hG4, hGL] at hR
    rw [hA, hB]
    linear_combination hR - y ^ (k + 2) * hZ + (-x) ^ (k + 2) * hz

theorem parent_on_child_line (k : ℕ) (c : Fin (2*k+6) → ℂ) (h : GenPosN c) (i : Fin (2*k+6))
    (hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ ≠ 0)
    (hP0  : crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 = 0)
    (hQ0  : crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r)))
              ⟨k+3, by omega⟩ ≠ 0) :
    let z := levelPointN (2*k+6) (crossVec (KP (2*k+6) c (fun j => conj (c j))))
    (MN k (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))
        (fun r => conj ((c ∘ i.succAbove) r) ^ (k + 3)) (fun r => -(-(c ∘ i.succAbove) r) ^ (k + 3))).det +
      (-1) ^ (k + 3) * crossVec (KP (2*k+5) (c ∘ i.succAbove)
        (fun r => conj ((c ∘ i.succAbove) r))) ⟨k+3, by omega⟩ * z +
      (MN k (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))
        (fun r => -conj ((c ∘ i.succAbove) r) ^ (k + 2))
        (fun r => -(-(c ∘ i.succAbove) r) ^ (k + 3))).det * conj z = 0 := by
  intro z
  have hd := parent_det_MN k c i hmid
  simp only at hd
  rw [det_MN_expand, det_MN_D, det_MN_F, hP0] at hd
  linear_combination hd

end Clifford.MorleyKernel

#check @Clifford.MorleyKernel.parent_on_child_line
#print axioms Clifford.MorleyKernel.parent_on_child_line
