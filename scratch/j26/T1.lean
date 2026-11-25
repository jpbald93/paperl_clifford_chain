import J25Base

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
