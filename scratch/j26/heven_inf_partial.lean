import J25Base
-- PARTIAL (scratch only): heven_kernel stubbed here; real proof is in ChainEvenHeven.lean

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

section J26inf

theorem heven_kernel (k : ℕ) (c : Fin (2*k+6) → ℂ) (h : GenPosN c) (i : Fin (2*k+6))
    (hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ ≠ 0)
    (hP0  : crossVec (KP (2*k+5) (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 ≠ 0)
    (hPi  : ∀ j : Fin (2*k+5), crossVec (KP (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove)
              (fun r => conj (((c ∘ i.succAbove) ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf (2*k+6) c ∈ Y ∧
      ∀ j : Fin (2*k+5), EptInf (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  sorry

theorem heven_inf (k : ℕ) (c : Fin (2*k+6) → ℂ) (h : GenPosN c) (i : Fin (2*k+6)) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf (2*k+6) c ∈ Y ∧
      ∀ j : Fin (2*k+5), EptInf (2*k+4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  set d : Fin (2*k+5) → ℂ := c ∘ i.succAbove with hd_def
  have hdg : GenPosN d := h.comp_succAbove i
  have hdc : ∀ j, d j ≠ 0 := hc_of_genPos (by omega) d hdg
  -- all finite children equal to one point `p`: a line through `p`, the parent and `∞`
  have hpt : ∀ p : ℂ, (∀ j : Fin (2*k+5), crossVec (KP (2*k+4) (d ∘ j.succAbove)
      (fun r => conj ((d ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0 →
        levelPointN (2*k+4) (crossVec (KP (2*k+4) (d ∘ j.succAbove)
          (fun r => conj ((d ∘ j.succAbove) r)))) = p) →
      ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧ EptInf (2*k+6) c ∈ Y ∧
        ∀ j : Fin (2*k+5), EptInf (2*k+4) (d ∘ j.succAbove) ∈ Y := by
    intro p hp
    have hch : ∀ u : ℂ, ∀ j : Fin (2*k+5), EptInf (2*k+4) (d ∘ j.succAbove) ∈ Clifford.lineS p u := by
      intro u j
      by_cases hj : crossVec (KP (2*k+4) (d ∘ j.succAbove)
          (fun r => conj ((d ∘ j.succAbove) r))) ⟨k+2, by omega⟩ = 0
      · rw [EptInf_child_eq_infty k d j hj]; exact Set.mem_insert _ _
      · rw [EptInf_child_eq_coe k d j hj, hp j hj]
        exact Set.mem_insert_of_mem _ ⟨p, ⟨0, by simp⟩, rfl⟩
    generalize EptInf (2*k+6) c = e
    induction e using OnePoint.rec with
    | infty => exact ⟨Clifford.lineS p 1, Or.inr ⟨p, 1, one_ne_zero, rfl⟩, Set.mem_insert _ _, hch 1⟩
    | coe q =>
      by_cases hq : q = p
      · subst hq
        exact ⟨Clifford.lineS q 1, Or.inr ⟨q, 1, one_ne_zero, rfl⟩,
          Set.mem_insert_of_mem _ ⟨q, ⟨0, by simp⟩, rfl⟩, hch 1⟩
      · exact ⟨Clifford.lineS p (q - p), Or.inr ⟨p, q - p, sub_ne_zero.2 hq, rfl⟩,
          Set.mem_insert_of_mem _ ⟨q, ⟨1, by simp⟩, rfl⟩, hch _⟩
  by_cases hP0 : crossVec (KP (2*k+5) d (fun j => conj (d j))) 0 = 0
  · by_cases hQ0 : crossVec (KP (2*k+5) d (fun j => conj (d j))) ⟨k+3, by omega⟩ = 0
    · -- `P₀ = Q₀ = 0`: all finite children coincide
      have hL := QL_zero_of_P0_Q0 k d hP0 hQ0
      have hdet : ((KP (2*k+5) d (fun j => conj (d j))).submatrix id
          (Fin.last (2*k+5)).succAbove).det = 0 := by
        unfold crossVec at hL
        exact (mul_eq_zero.1 hL).resolve_left (pow_ne_zero _ (by norm_num))
      obtain ⟨V, hV0, hV⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      exact hpt _ (fun j hj => levelPointN_of_ker k _ hj V (child_mulVec_of_parentN k d hdc V hV j) hV0)
    · have hl0 : (-1 : ℂ) ^ (k + 3) * crossVec (KP (2 * k + 5) d (fun j => conj (d j)))
          ⟨k + 3, by omega⟩ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hQ0
      set G : Fin (2 * k + 5) → Prop := fun j => crossVec (KP (2 * k + 4) (d ∘ j.succAbove)
        (fun r => conj ((d ∘ j.succAbove) r))) ⟨k + 2, by omega⟩ ≠ 0 with hG
      by_cases hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨(2*k+6)/2, by omega⟩ = 0
      · -- parent at `∞`: any line through the finite children
        have hline : ∃ p u : ℂ, u ≠ 0 ∧ ∀ j (hj : G j), ∃ t : ℝ,
            levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) (d ∘ j.succAbove)
              (fun r => conj ((d ∘ j.succAbove) r)))) = p + t • u := by
          by_cases hne : ∃ j0, G j0
          · obtain ⟨j0, hj0⟩ := hne
            obtain ⟨p, u, hu, ht⟩ := collinear_of_reallin
              (fun j : {j : Fin (2 * k + 5) // G j} => levelPointN (2 * k + 4)
                (crossVec (KP (2 * k + 4) (d ∘ j.1.succAbove)
                (fun r => conj ((d ∘ j.1.succAbove) r))))) ⟨j0, hj0⟩
              ((-1 : ℂ) ^ (k + 3) * crossVec (KP (2 * k + 5) d (fun j => conj (d j))) ⟨k + 3, by omega⟩)
              (MN k d (fun r => conj (d r)) (fun r => -conj (d r) ^ (k + 2))
                (fun r => -(-d r) ^ (k + 3))).det
              (MN k d (fun r => conj (d r)) (fun r => conj (d r) ^ (k + 3))
                (fun r => -(-d r) ^ (k + 3))).det hl0
              (fun j => by
                have hl := child_line_P0N k d hdc hP0 j.1 j.2
                simp only at hl
                linear_combination hl)
            refine ⟨p, u, hu, fun j hj => ?_⟩
            obtain ⟨t, htt⟩ := ht ⟨j, hj⟩
            exact ⟨t, by rw [Complex.real_smul]; exact htt⟩
          · exact ⟨0, 1, one_ne_zero, fun j hj => absurd ⟨j, hj⟩ hne⟩
        obtain ⟨p, u, hu, ht⟩ := hline
        refine ⟨Clifford.lineS p u, Or.inr ⟨p, u, hu, rfl⟩, ?_, fun j => ?_⟩
        · rw [EptInf_eq_infty _ _ hmid]; exact Set.mem_insert _ _
        · by_cases hj : G j
          · rw [EptInf_child_eq_coe k d j hj]
            obtain ⟨t, htt⟩ := ht j hj
            exact Set.mem_insert_of_mem _ ⟨_, ⟨t, htt⟩, rfl⟩
          · rw [EptInf_child_eq_infty k d j (not_not.1 hj)]
            exact Set.mem_insert _ _
      · -- RESIDUAL (b): `P₀ = 0`, `Q₀ ≠ 0`, parent finite
        sorry
  · by_cases hall : ∀ j : Fin (2*k+5), crossVec (KP (2*k+4) (d ∘ j.succAbove)
        (fun r => conj ((d ∘ j.succAbove) r))) ⟨k+2, by omega⟩ ≠ 0
    · by_cases hmid : crossVec (KP (2*k+6) c (fun j => conj (c j))) ⟨k+3, by omega⟩ ≠ 0
      · exact heven_kernel k c h i hmid hP0 hall
      · -- RESIDUAL (a): parent at `∞`, children finite on the kernel circle
        sorry
    · push Not at hall
      obtain ⟨p, hp⟩ := children_eq_of_P3_zero k d hdg hP0 hall
      exact hpt p hp

end J26inf
end Clifford.MorleyKernel
