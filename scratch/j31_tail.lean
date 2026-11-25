
/-! ## J31: the even payload `heven_inf` -/

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

/-- Packaging: a line `p + ℝ u` through the parent level point (when finite) and the finite
grandchildren gives the `heven` conclusion (`lineS` contains `∞`). -/
theorem heven_of_line (k : ℕ) (c : Fin (2*k+6) → ℂ) (i : Fin (2*k+6)) (p u : ℂ) (hu : u ≠ 0)
    (hpar : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ ≠ 0 →
      ∃ t : ℝ, levelPointN (2*k+6) (crossVec (KP (2*k+6) c (fun j => conj (c j)))) = p + (t : ℂ) * u)
    (hch : ∀ j : Fin (2*k+5), crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
        (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0 →
      ∃ t : ℝ, levelPointN (2*k+4) (crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
        (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r)))) = p + (t : ℂ) * u) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf (2*k+6) c ∈ Y ∧
      ∀ j : Fin (2*k+5), EptInf (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  refine ⟨Clifford.lineS p u, Or.inr ⟨p, u, hu, rfl⟩, ?_, fun j => ?_⟩
  · have he : (⟨(2*k+6)/2, by omega⟩ : Fin (2*k+6+1)) = ⟨k+3, by omega⟩ :=
      Fin.ext (by show (2*k+6)/2 = k+3; omega)
    by_cases hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ = 0
    · rw [EptInf_eq_infty _ _ (by rw [he]; exact hmid)]
      exact Set.mem_insert _ _
    · rw [EptInf_eq_coe _ _ (by rw [he]; exact hmid)]
      obtain ⟨t, ht⟩ := hpar hmid
      exact Set.mem_insert_of_mem _ ⟨_, ⟨t, by rw [Complex.real_smul]; exact ht⟩, rfl⟩
  · by_cases hj : crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
        (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ = 0
    · rw [EptInf_child_eq_infty k _ j hj]
      exact Set.mem_insert _ _
    · rw [EptInf_child_eq_coe k _ j hj]
      obtain ⟨t, ht⟩ := hch j hj
      exact Set.mem_insert_of_mem _ ⟨_, ⟨t, by rw [Complex.real_smul]; exact ht⟩, rfl⟩

/-- A line through a point `z` and a common point `q` of the finite grandchildren. -/
theorem heven_of_common (k : ℕ) (c : Fin (2*k+6) → ℂ) (i : Fin (2*k+6)) (q : ℂ)
    (hq : ∀ j : Fin (2*k+5), crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
        (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0 →
      levelPointN (2*k+4) (crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
        (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r)))) = q) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf (2*k+6) c ∈ Y ∧
      ∀ j : Fin (2*k+5), EptInf (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  set z := levelPointN (2*k+6) (crossVec (KP (2*k+6) c (fun j => conj (c j)))) with hz
  by_cases h0 : z - q = 0
  · refine heven_of_line k c i q 1 one_ne_zero (fun _ => ⟨0, ?_⟩) (fun j hj => ⟨0, ?_⟩)
    · rw [← hz]; simp; linear_combination h0
    · rw [hq j hj]; simp
  · refine heven_of_line k c i q (z - q) h0 (fun _ => ⟨1, ?_⟩) (fun j hj => ⟨0, ?_⟩)
    · rw [← hz]; push_cast; ring
    · rw [hq j hj]; simp

/-- **The `P₀ = 0` line branch** (both `hmid` cases). -/
theorem heven_line_of_P0 (k : ℕ) (c : Fin (2*k+6) → ℂ) (h : GenPosN c) (i : Fin (2*k+6))
    (hP0 : crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 = 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf (2*k+6) c ∈ Y ∧
      ∀ j : Fin (2*k+5), EptInf (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  have hdg : GenPosN (c ∘ i.succAbove) := h.comp_succAbove i
  have hd : ∀ j, (c ∘ i.succAbove) j ≠ 0 := hc_of_genPos (by omega) _ hdg
  by_cases hQ0 : crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r)))
      ⟨k+3, by omega⟩ = 0
  · have hL := QL_zero_of_P0_Q0 k _ hP0 hQ0
    have hdet : ((KP (2 * k + 5) (c ∘ i.succAbove) (fun j => conj ((c ∘ i.succAbove) j))).submatrix id
        (Fin.last (2 * k + 5)).succAbove).det = 0 := by
      unfold crossVec at hL
      exact (mul_eq_zero.1 hL).resolve_left (pow_ne_zero _ (by norm_num))
    obtain ⟨W, hW0, hW⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact heven_of_common k c i (-W (Fin.last _) / W ⟨k + 2, by omega⟩) (fun j hj =>
      levelPointN_of_ker k _ hj W (child_mulVec_of_parentN k _ hd W hW j) hW0)
  · have hl0 : (-1 : ℂ) ^ (k + 3) * crossVec (KP (2 * k + 5) (c ∘ i.succAbove)
        (fun j => conj ((c ∘ i.succAbove) j))) ⟨k + 3, by omega⟩ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hQ0
    by_cases hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ = 0
    · -- parent at `∞`: only the finite grandchildren need a line
      by_cases hne : ∃ j0 : Fin (2*k+5), crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j0.succAbove)
          (fun r => conj (((c ∘ i.succAbove) ∘ j0.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0
      · obtain ⟨j0, hj0⟩ := hne
        obtain ⟨p, u, hu, ht⟩ := collinear_of_reallin
          (fun j : {j : Fin (2*k+5) // crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
              (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0} =>
            levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) ((c ∘ i.succAbove) ∘ j.1.succAbove)
              (fun r => conj (((c ∘ i.succAbove) ∘ j.1.succAbove) r))))) ⟨j0, hj0⟩
          ((-1 : ℂ) ^ (k + 3) * crossVec (KP (2 * k + 5) (c ∘ i.succAbove)
            (fun j => conj ((c ∘ i.succAbove) j))) ⟨k + 3, by omega⟩)
          (MN k (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))
            (fun r => -conj ((c ∘ i.succAbove) r) ^ (k + 2))
            (fun r => -(-(c ∘ i.succAbove) r) ^ (k + 3))).det
          (MN k (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))
            (fun r => conj ((c ∘ i.succAbove) r) ^ (k + 3))
            (fun r => -(-(c ∘ i.succAbove) r) ^ (k + 3))).det hl0
          (fun j => by
            have hl := child_line_P0N k _ hd hP0 j.1 j.2
            simp only at hl
            linear_combination hl)
        exact heven_of_line k c i p u hu (fun h' => absurd hmid h') (fun j hj => ht ⟨j, hj⟩)
      · push Not at hne
        exact heven_of_line k c i 0 1 one_ne_zero (fun h' => absurd hmid h')
          (fun j hj => absurd (hne j) hj)
    · -- parent finite: one real-linear equation for the parent and the finite grandchildren
      obtain ⟨p, u, hu, ht⟩ := collinear_of_reallin
        (fun o : Option {j : Fin (2*k+5) // crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
              (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0} =>
          Option.elim o (levelPointN (2*k+6) (crossVec (KP (2*k+6) c (fun j => conj (c j)))))
            (fun j => levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) ((c ∘ i.succAbove) ∘ j.1.succAbove)
              (fun r => conj (((c ∘ i.succAbove) ∘ j.1.succAbove) r)))))) none
        ((-1 : ℂ) ^ (k + 3) * crossVec (KP (2 * k + 5) (c ∘ i.succAbove)
          (fun j => conj ((c ∘ i.succAbove) j))) ⟨k + 3, by omega⟩)
        (MN k (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))
          (fun r => -conj ((c ∘ i.succAbove) r) ^ (k + 2))
          (fun r => -(-(c ∘ i.succAbove) r) ^ (k + 3))).det
        (MN k (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))
          (fun r => conj ((c ∘ i.succAbove) r) ^ (k + 3))
          (fun r => -(-(c ∘ i.succAbove) r) ^ (k + 3))).det hl0
        (fun o => by
          rcases o with _ | j
          · have hl := parent_on_child_line k c h i hmid hP0 hQ0
            simp only at hl
            simp only [Option.elim]
            linear_combination hl
          · have hl := child_line_P0N k _ hd hP0 j.1 j.2
            simp only at hl
            simp only [Option.elim]
            linear_combination hl)
      exact heven_of_line k c i p u hu (fun _ => ht none) (fun j hj => ht (some ⟨j, hj⟩))

/-- **The even payload with the residual corner as an explicit hypothesis.** `hcorner` is used
only when `V = 0` (`hmid = hlast = 0`, `P₀(d) ≠ 0`) and every grandchild is finite. -/
theorem heven_inf_of_corner (k : ℕ) (c : Fin (2*k+6) → ℂ) (h : GenPosN c) (i : Fin (2*k+6))
    (hcorner : crossVec (KP (2*k+6) c (fun j => conj (c j))) = 0 →
      crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 ≠ 0 →
      (∀ j : Fin (2*k+5), crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
          (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0) →
      ∃ p u : ℂ, u ≠ 0 ∧ ∀ j : Fin (2*k+5), ∃ t : ℝ,
        levelPointN (2*k+4) (crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
          (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r)))) = p + (t : ℂ) * u) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf (2*k+6) c ∈ Y ∧
      ∀ j : Fin (2*k+5), EptInf (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  by_cases hP0 : crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 = 0
  · exact heven_line_of_P0 k c h i hP0
  have hdg : GenPosN (c ∘ i.succAbove) := h.comp_succAbove i
  by_cases hall : ∀ j : Fin (2*k+5), crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
      (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0
  · by_cases hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ = 0
    · have hV := parent_crossVec_zero_of_mid k c i hmid hP0
      obtain ⟨p, u, hu, ht⟩ := hcorner hV hP0 hall
      exact heven_of_line k c i p u hu (fun h' => absurd hmid h') (fun j _ => ht j)
    · exact heven_kernel k c h i hmid hP0 hall
  · push Not at hall
    obtain ⟨q, hq⟩ := children_eq_of_P3_zero k _ hdg hP0 hall
    exact heven_of_common k c i q hq

end Clifford.MorleyKernel

#check @Clifford.MorleyKernel.heven_of_line
#check @Clifford.MorleyKernel.heven_of_common
#check @Clifford.MorleyKernel.heven_line_of_P0
#check @Clifford.MorleyKernel.heven_inf_of_corner
#print axioms Clifford.MorleyKernel.heven_of_line
#print axioms Clifford.MorleyKernel.heven_of_common
#print axioms Clifford.MorleyKernel.heven_line_of_P0
#print axioms Clifford.MorleyKernel.heven_inf_of_corner

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

/-- **The residual corner, as a named proposition** (NOT proved): `V = 0`, `P₀(d) ≠ 0`, every
grandchild finite ⇒ the grandchildren are collinear. -/
def EvenCorner : Prop :=
  ∀ (k : ℕ) (c : Fin (2*k+6) → ℂ), GenPosN c → ∀ i : Fin (2*k+6),
    crossVec (KP (2*k+6) c (fun j => conj (c j))) = 0 →
    crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 ≠ 0 →
    (∀ j : Fin (2*k+5), crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
        (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0) →
    ∃ p u : ℂ, u ≠ 0 ∧ ∀ j : Fin (2*k+5), ∃ t : ℝ,
      levelPointN (2*k+4) (crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
        (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r)))) = p + (t : ℂ) * u

theorem heven_inf_all_of_corner (hC : EvenCorner) :
    ∀ (k : ℕ) (c : Fin (2*k+6) → ℂ), GenPosN c → ∀ i : Fin (2*k+6),
      ∃ Y, Clifford.IsGCircleS Y ∧ EptInf (2*k+6) c ∈ Y ∧
        ∀ j : Fin (2*k+5), EptInf (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y :=
  fun k c h i => heven_inf_of_corner k c h i (hC k c h i)

theorem cliffordChainS_of_corner (hC : EvenCorner) (n : ℕ) (hn : 3 ≤ n) : CliffordChainS n :=
  cliffordChainS_of_inf' (heven_inf_all_of_corner hC) n hn

end Clifford.MorleyKernel

#check @Clifford.MorleyKernel.heven_inf_all_of_corner
#check @Clifford.MorleyKernel.cliffordChainS_of_corner
#print axioms Clifford.MorleyKernel.heven_inf_all_of_corner
#print axioms Clifford.MorleyKernel.cliffordChainS_of_corner
