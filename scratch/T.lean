import Clifford
namespace Clifford
open Complex ComplexConjugate
def cx : Fin 6 → ℂ := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩]
example : (cx ∘ Fin.succAbove 4 ∘ Fin.succAbove 0) 1 = cx 2 := rfl
example : (cx ∘ Fin.succAbove 4 ∘ Fin.succAbove 0) = ![cx 1, cx 2, cx 3, cx 5] := by
  funext k; fin_cases k <;> rfl
theorem second_eq {c d z : ℂ} (h : c ≠ d) (hz : conj c * d - c * conj d = z * (conj c - conj d)) :
    second c d = z := by
  rw [second, div_eq_iff (conj_sub_ne_zero h)]; exact hz
example : second (cx 0) (cx 1) = ⟨9, -9⟩ := by
  apply second_eq
  · intro h; have := congrArg Complex.re h; simp [cx] at this; norm_num at this
  · apply Complex.ext <;> simp [cx] <;> norm_num
example : Transversal (cx 0) (cx 2) := by
  intro h; have := congrArg Complex.im h; simp [cx] at this; norm_num at this
end Clifford
