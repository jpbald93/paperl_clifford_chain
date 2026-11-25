import Clifford
namespace Clifford
open Complex ComplexConjugate
def cx : Fin 6 → ℂ := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩]
theorem t1 (i j : Fin 6) (h : i ≠ j) : Transversal (cx i) (cx j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (intro h; have := congrArg Complex.im h; simp [cx] at this; norm_num at this)
theorem t2 (i j k : Fin 6) (h1 : i < j) (h2 : j < k) : GenTriple (cx i) (cx j) (cx k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h1 h2 <;>
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> have := congrArg Complex.im h <;> simp [cx, triP, cycP, det3] at this <;> norm_num at this
example (Y : Set ℂ) : Chain 5 (cx ∘ Fin.succAbove 4) Y ↔ IsGCircle Y ∧ ∀ j : Fin 5, ∃ q, Chain 4 (cx ∘ Fin.succAbove 4 ∘ Fin.succAbove j) {q} ∧ q ∈ Y := Iff.rfl
example : cx ∘ Fin.succAbove 4 ∘ Fin.succAbove 0 = ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩] := by
  funext k; fin_cases k <;> rfl
end Clifford
