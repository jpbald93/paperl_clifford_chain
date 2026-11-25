import J24Base

/-! ## J24 — the odd payload with no hypothesis: removing `hPi`

If `P₀ ≠ 0` and some child `i₀` has middle coordinate `P_{k+2} = 0`, then (by the conjugation
symmetry) also its `P₀ = 0`; the extension `V = (w, 0)` and the shift `S = (0, w)` of its cross vector
`w` are killed by every parent row except row `i₀`, so a nonzero combination lies in the parent
kernel with vanishing `P₀`-coordinate, which forces `w = 0` (`child_crossVec_zero_of_P3`). A Laplace
expansion along row `i₀` then gives `Q_{k+2}(parent) = 0` (`parent_detL_zero`), so the parent minus
its last column has a kernel vector shared by all children: every *finite* child level point is the
same point (`children_eq_of_P3_zero`), a fortiori collinear (`child_line_of_P3_zero`). -/

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

section J24
variable {R : Type*} [CommRing R]

theorem kpe_odd_eq_mul_y (k : ℕ) (x y : R) (j : ℕ) (hj : j ≤ 2 * k + 4) :
    kpe (2 * k + 5) x y j = y * kpe (2 * k + 4) x y j := by
  have h5 : (2 * k + 5) / 2 = k + 2 := by omega
  have h4 : (2 * k + 4) / 2 = k + 2 := by omega
  simp only [kpe, h5, h4]
  split_ifs with h
  · rw [show 2 * k + 5 - (k + 2) - j = (2 * k + 4 - (k + 2) - j) + 1 by omega, pow_succ]; ring
  · rw [show 2 * k + 5 - (k + 2) - 1 - (j - (k + 2 + 1)) =
      (2 * k + 4 - (k + 2) - 1 - (j - (k + 2 + 1))) + 1 by omega, pow_succ]; ring

theorem kpe_odd_succ_eq_mul_x (k : ℕ) (x y : R) (j : ℕ) (hj : j ≤ 2 * k + 4) (hm : j ≠ k + 2) :
    kpe (2 * k + 5) x y (j + 1) = -x * kpe (2 * k + 4) x y j := by
  have h5 : (2 * k + 5) / 2 = k + 2 := by omega
  have h4 : (2 * k + 4) / 2 = k + 2 := by omega
  simp only [kpe, h5, h4]
  by_cases h : j ≤ k + 1
  · rw [if_pos (by omega), if_pos (by omega),
      show 2 * k + 5 - (k + 2) - (j + 1) = 2 * k + 4 - (k + 2) - j by omega, pow_succ]; ring
  · rw [if_neg (by omega), if_neg (by omega), show j + 1 - (k + 2 + 1) = (j - (k + 2 + 1)) + 1 by omega,
      show 2 * k + 5 - (k + 2) - 1 - (j - (k + 2 + 1) + 1) =
        2 * k + 4 - (k + 2) - 1 - (j - (k + 2 + 1)) by omega, pow_succ]; ring

/-- The shift `(0, W₀, W₁, …)` of a sequence. -/
def shN (W : ℕ → R) (j : ℕ) : R := if j = 0 then 0 else W (j - 1)

theorem gN_range (k : ℕ) (x y : R) (w : Fin (2 * k + 5) → R) :
    gN k x y w = ∑ j ∈ Finset.range (2 * k + 5), kpe (2 * k + 4) x y j * extN w j := by
  rw [gN, ← Fin.sum_univ_eq_sum_range (fun j => kpe (2 * k + 4) x y j * extN w j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extN_fin]

/-- A parent row against the extension `(w, 0)` is `y ·` the child row against `w`. -/
theorem rowV_N (k : ℕ) (x y : R) (w : Fin (2 * k + 5) → R) :
    ∑ j : Fin (2 * k + 5 + 1), kpe (2 * k + 5) x y j * extN w j = y * gN k x y w := by
  have hS : ∑ j : Fin (2 * k + 5 + 1), kpe (2 * k + 5) x y j * extN w j =
      ∑ j ∈ Finset.range (2 * k + 5 + 1), kpe (2 * k + 5) x y j * extN w j :=
    Fin.sum_univ_eq_sum_range (fun j => kpe (2 * k + 5) x y j * extN w j) _
  rw [hS, Finset.sum_range_succ, gN_range, Finset.mul_sum]
  have h0 : extN w (2 * k + 5) = 0 := by simp [extN]
  rw [h0, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [kpe_odd_eq_mul_y k x y j (by simp at hj; omega)]; ring

/-- A parent row against the shift `(0, w)` is `-x ·` the child row against `w`, when `w_{k+2} = 0`. -/
theorem rowS_N (k : ℕ) (x y : R) (w : Fin (2 * k + 5) → R) (hw : w ⟨k + 2, by omega⟩ = 0) :
    ∑ j : Fin (2 * k + 5 + 1), kpe (2 * k + 5) x y j * shN (extN w) j = -x * gN k x y w := by
  have hS : ∑ j : Fin (2 * k + 5 + 1), kpe (2 * k + 5) x y j * shN (extN w) j =
      ∑ j ∈ Finset.range (2 * k + 5 + 1), kpe (2 * k + 5) x y j * shN (extN w) j :=
    Fin.sum_univ_eq_sum_range (fun j => kpe (2 * k + 5) x y j * shN (extN w) j) _
  rw [hS, Finset.sum_range_succ', gN_range, Finset.mul_sum]
  simp only [shN, if_true, mul_zero, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hm : j = k + 2
  · subst hm
    have : extN w (k + 2) = 0 := by rw [extN, dif_pos (by omega)]; exact hw
    rw [this]; ring
  · rw [kpe_odd_succ_eq_mul_x k x y j (by simp at hj; omega) hm]; ring

end J24

/-- With `P₀ ≠ 0`, a parent kernel vector with vanishing `P₀`-coordinate is zero. -/
theorem parent_ker_zero_of_P0 (k : ℕ) (d : Fin (2 * k + 5) → ℂ)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 ≠ 0)
    (X : Fin (2 * k + 5 + 1) → ℂ) (hX : KP (2 * k + 5) d (fun j => conj (d j)) *ᵥ X = 0)
    (hX0 : X 0 = 0) : X = 0 := by
  have hk := ker_eq_span_crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 hP0
  have hmem : X ∈ LinearMap.ker (KP (2 * k + 5) d (fun j => conj (d j))).mulVecLin := by simpa using hX
  rw [hk, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  have e0 := congrFun hs 0
  simp only [Pi.smul_apply, smul_eq_mul] at e0
  rw [hX0] at e0
  have hs0 : s = 0 := (mul_eq_zero.1 e0).resolve_right hP0
  rw [← hs, hs0, zero_smul]

/-- **Key lemma.** With `P₀ ≠ 0`, a child whose middle coordinate `P_{k+2}` vanishes has
vanishing cross vector (the child matrix is rank-deficient). No general-position hypothesis. -/
theorem child_crossVec_zero_of_P3 (k : ℕ) (d : Fin (2 * k + 5) → ℂ)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 ≠ 0) (i : Fin (2 * k + 5))
    (hi : crossVec (KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)))
      ⟨k + 2, by omega⟩ = 0) :
    crossVec (KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r))) = 0 := by
  set w := crossVec (KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r))) with hw
  set A := KP (2 * k + 5) d (fun j => conj (d j)) with hA
  have hw0 : w 0 = 0 := by
    have h := conj_crossVec_even (k + 1) (d ∘ i.succAbove)
    have h' : conj (w ⟨k + 2, by omega⟩) = w 0 := h
    rw [hi, map_zero] at h'
    exact h'.symm
  set V : Fin (2 * k + 5 + 1) → ℂ := fun j => extN w j with hV
  set S : Fin (2 * k + 5 + 1) → ℂ := fun j => shN (extN w) j with hS
  have hrowV : ∀ r, (A *ᵥ V) (i.succAbove r) = 0 := by
    intro r
    have e := rowV_N k (d (i.succAbove r)) (conj (d (i.succAbove r))) w
    have g := gN_crossVec k (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)) r
    change ∑ j : Fin (2 * k + 5 + 1), kpe (2 * k + 5) (d (i.succAbove r)) (conj (d (i.succAbove r))) j *
      extN w j = 0
    rw [e]
    change conj (d (i.succAbove r)) * gN k (d (i.succAbove r)) (conj (d (i.succAbove r))) w = 0
    have g' : gN k (d (i.succAbove r)) (conj (d (i.succAbove r))) w = 0 := g
    rw [g', mul_zero]
  have hrowS : ∀ r, (A *ᵥ S) (i.succAbove r) = 0 := by
    intro r
    have e := rowS_N k (d (i.succAbove r)) (conj (d (i.succAbove r))) w hi
    have g := gN_crossVec k (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)) r
    change ∑ j : Fin (2 * k + 5 + 1), kpe (2 * k + 5) (d (i.succAbove r)) (conj (d (i.succAbove r))) j *
      shN (extN w) j = 0
    rw [e]
    have g' : gN k (d (i.succAbove r)) (conj (d (i.succAbove r))) w = 0 := g
    rw [g', mul_zero]
  have hext : ∀ j : Fin (2 * k + 5), w j = extN w j := fun j => (extN_fin w j).symm
  have hV0 : V 0 = 0 := by
    change extN w 0 = 0
    rw [extN, dif_pos (by omega)]; exact hw0
  by_cases hβ : (A *ᵥ V) i = 0
  · have hAV : A *ᵥ V = 0 := by
      funext ρ
      rcases Fin.eq_self_or_eq_succAbove i ρ with rfl | ⟨r, rfl⟩
      · exact hβ
      · exact hrowV r
    have hVz := parent_ker_zero_of_P0 k d hP0 V hAV hV0
    funext j
    have := congrFun hVz ⟨j, by omega⟩
    rw [hext j]
    exact this
  · set α := (A *ᵥ S) i with hα
    set β := (A *ᵥ V) i with hβd
    have hAX : A *ᵥ (α • V - β • S) = 0 := by
      funext ρ
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      rcases Fin.eq_self_or_eq_succAbove i ρ with rfl | ⟨r, rfl⟩
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [← hα, ← hβd]; ring
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hrowV r, hrowS r]; ring
    have hX0 : (α • V - β • S) 0 = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hV0]
      change α * 0 - β * shN (extN w) 0 = 0
      simp [shN]
    have hXz := parent_ker_zero_of_P0 k d hP0 _ hAX hX0
    have hdown : ∀ t, t ≤ 2 * k + 5 → extN w (2 * k + 5 - t) = 0 := by
      intro t
      induction t with
      | zero => intro _; simp [extN]
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have hc := congrFun hXz ⟨2 * k + 5 - t, by omega⟩
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
        change α * extN w (2 * k + 5 - t) - β * shN (extN w) (2 * k + 5 - t) = 0 at hc
        rw [h1, shN, if_neg (by omega), show 2 * k + 5 - t - 1 = 2 * k + 5 - (t + 1) by omega] at hc
        have : β * extN w (2 * k + 5 - (t + 1)) = 0 := by linear_combination -hc
        exact (mul_eq_zero.1 this).resolve_left hβ
    funext j
    rw [hext j, show (j : ℕ) = 2 * k + 5 - (2 * k + 5 - j) by omega]
    exact hdown _ (by omega)

/-- **Laplace step.** A child with vanishing cross vector forces `Q_{k+2}(parent) = 0`: the parent
without its last column is singular. -/
theorem parent_detL_zero (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (i : Fin (2 * k + 5))
    (hw : crossVec (KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r))) = 0) :
    ((KP (2 * k + 5) d (fun j => conj (d j))).submatrix id (Fin.last (2 * k + 5)).succAbove).det = 0 := by
  rw [Matrix.det_succ_row _ i]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : ((KP (2 * k + 5) d (fun j => conj (d j))).submatrix id
      (Fin.last (2 * k + 5)).succAbove).submatrix i.succAbove j.succAbove =
      (subScaled (k + 1) d (fun j => conj (d j)) i).submatrix id j.succAbove := by
    rw [← KP_sub_eq_odd]; rfl
  have hc := crossVec_subScaled (k + 1) d (fun j => conj (d j)) i j
  have hw' : crossVec (KP (2 * (k + 1) + 2) (d ∘ i.succAbove) ((fun j => conj (d j)) ∘ i.succAbove)) = 0 :=
    hw
  have hz : crossVec (subScaled (k + 1) d (fun j => conj (d j)) i) j = 0 := by
    rw [hc]
    have hz' := congrFun hw' j
    simp only [Pi.zero_apply] at hz'
    erw [hz', mul_zero]
  unfold crossVec at hz
  have hdet := (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ (by norm_num))
  rw [e, hdet, mul_zero]

/-- **All finite children coincide** when `P₀ ≠ 0` and some child has `P_{k+2} = 0`. -/
theorem children_eq_of_P3_zero (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (h : GenPosN d)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 ≠ 0)
    (hsome : ∃ i : Fin (2 * k + 5), crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
               (fun r => conj ((d ∘ i.succAbove) r))) ⟨k + 2, by omega⟩ = 0) :
    ∃ p : ℂ, ∀ i : Fin (2 * k + 5),
      (crossVec (KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)))
          ⟨k + 2, by omega⟩ ≠ 0 →
        levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
          (fun r => conj ((d ∘ i.succAbove) r)))) = p) := by
  obtain ⟨i0, hi0⟩ := hsome
  have hd : ∀ j, d j ≠ 0 := hc_of_genPos (by omega) d h
  have hdet := parent_detL_zero k d i0 (child_crossVec_zero_of_P3 k d hP0 i0 hi0)
  obtain ⟨V, hV0, hV⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  exact ⟨-V (Fin.last _) / V ⟨k + 2, by omega⟩, fun i hi =>
    levelPointN_of_ker k _ hi V (child_mulVec_of_parentN k d hd V hV i) hV0⟩

/-- **Target 1.** A vanishing child `P_{k+2}` (with `P₀ ≠ 0`) puts the finite children on one line
`p + ℝ·u` (explicit witnesses: `p` the common point, `u = 1`). -/
theorem child_line_of_P3_zero (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (h : GenPosN d)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 ≠ 0)
    (hsome : ∃ i : Fin (2 * k + 5), crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
               (fun r => conj ((d ∘ i.succAbove) r))) ⟨k + 2, by omega⟩ = 0) :
    ∃ p u : ℂ, u ≠ 0 ∧ ∀ i : Fin (2 * k + 5),
      (crossVec (KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)))
          ⟨k + 2, by omega⟩ ≠ 0 →
        ∃ t : ℝ, levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
          (fun r => conj ((d ∘ i.succAbove) r)))) = p + (t : ℂ) * u) := by
  obtain ⟨p, hp⟩ := children_eq_of_P3_zero k d h hP0 hsome
  exact ⟨p, 1, one_ne_zero, fun i hi => ⟨0, by rw [hp i hi]; simp⟩⟩

/-- The third branch: `P₀ ≠ 0`, some child at `∞`; a line through the finite children and `∞`. -/
theorem hodd_inf_P0_ne_some (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (h : GenPosN d)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 ≠ 0)
    (hsome : ∃ i : Fin (2 * k + 5), crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
               (fun r => conj ((d ∘ i.succAbove) r))) ⟨k + 2, by omega⟩ = 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      ∀ i : Fin (2 * k + 5), EptInf (2 * k + 4) (d ∘ i.succAbove) ∈ Y := by
  obtain ⟨p, u, hu, ht⟩ := child_line_of_P3_zero k d h hP0 hsome
  refine ⟨Clifford.lineS p u, Or.inr ⟨p, u, hu, rfl⟩, fun i => ?_⟩
  by_cases hi : crossVec (KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)))
      ⟨k + 2, by omega⟩ = 0
  · rw [EptInf_child_eq_infty k d i hi]
    exact Set.mem_insert _ _
  · rw [EptInf_child_eq_coe k d i hi]
    obtain ⟨t, htt⟩ := ht i hi
    exact Set.mem_insert_of_mem _ ⟨_, ⟨t, by rw [Complex.real_smul]; exact htt⟩, rfl⟩

/-- **Target 2.** The odd payload for `E := EptInf`, with **no hypothesis** beyond general position. -/
theorem hodd_inf' (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (h : GenPosN d) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      ∀ i : Fin (2 * k + 5), EptInf (2 * k + 4) (d ∘ i.succAbove) ∈ Y := by
  by_cases hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 = 0
  · exact hodd_inf_P0_eq k d h hP0
  · by_cases hall : ∀ i : Fin (2 * k + 5), crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
        (fun r => conj ((d ∘ i.succAbove) r))) ⟨k + 2, by omega⟩ ≠ 0
    · exact hodd_inf_P0_ne k d h hP0 hall
    · push Not at hall
      exact hodd_inf_P0_ne_some k d h hP0 hall

/-- **Target 3a.** `hodd` in the exact form consumed by `cliffordChainS_all_of` (`E := EptInf`). -/
theorem hodd_inf_all' :
    ∀ (k : ℕ) (d : Fin (2 * k + 5) → ℂ), GenPosN d →
      ∃ Y, Clifford.IsGCircleS Y ∧ ∀ i : Fin (2 * k + 5), EptInf (2 * k + 4) (d ∘ i.succAbove) ∈ Y :=
  fun k d h => hodd_inf' k d h

/-- **Target 3b.** The whole odd side discharged: the Clifford chain on the sphere for all `n ≥ 3`
from the even payload alone. -/
theorem cliffordChainS_of_inf'
    (heven : ∀ (k : ℕ) (c : Fin (2 * k + 6) → ℂ), GenPosN c → ∀ i : Fin (2 * k + 6),
      ∃ Y, Clifford.IsGCircleS Y ∧ EptInf (2 * k + 6) c ∈ Y ∧
        ∀ j : Fin (2 * k + 5), EptInf (2 * k + 4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y)
    (n : ℕ) (hn : 3 ≤ n) : CliffordChainS n :=
  Clifford.cliffordChainS_all_of EptInf h4_pt_inf hodd_inf_all' heven n hn

end Clifford.MorleyKernel

#print axioms Clifford.MorleyKernel.kpe_odd_eq_mul_y
#print axioms Clifford.MorleyKernel.kpe_odd_succ_eq_mul_x
#print axioms Clifford.MorleyKernel.gN_range
#print axioms Clifford.MorleyKernel.rowV_N
#print axioms Clifford.MorleyKernel.rowS_N
#print axioms Clifford.MorleyKernel.parent_ker_zero_of_P0
#print axioms Clifford.MorleyKernel.child_crossVec_zero_of_P3
#print axioms Clifford.MorleyKernel.parent_detL_zero
#print axioms Clifford.MorleyKernel.children_eq_of_P3_zero
#print axioms Clifford.MorleyKernel.child_line_of_P3_zero
#print axioms Clifford.MorleyKernel.hodd_inf_P0_ne_some
#print axioms Clifford.MorleyKernel.hodd_inf'
#print axioms Clifford.MorleyKernel.hodd_inf_all'
#print axioms Clifford.MorleyKernel.cliffordChainS_of_inf'
#check @Clifford.MorleyKernel.child_crossVec_zero_of_P3
#check @Clifford.MorleyKernel.parent_detL_zero
#check @Clifford.MorleyKernel.children_eq_of_P3_zero
#check @Clifford.MorleyKernel.child_line_of_P3_zero
#check @Clifford.MorleyKernel.hodd_inf_P0_ne_some
#check @Clifford.MorleyKernel.hodd_inf'
#check @Clifford.MorleyKernel.hodd_inf_all'
#check @Clifford.MorleyKernel.cliffordChainS_of_inf'
