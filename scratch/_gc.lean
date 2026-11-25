import scratch.BlindCompareFull
open OnePoint Complex ComplexConjugate PaperLBlind
namespace GCTest
noncomputable section

lemma gc_of_blind {X : Set BlindS} (h : BlindIsGCircle X) : Clifford.IsGCircleS X := by
  rcases h with ⟨z, r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact Or.inl ⟨z, r, rfl⟩
  · refine Or.inr ⟨a, b - a, sub_ne_zero.mpr (Ne.symm hab), ?_⟩
    ext x
    simp [Clifford.lineS, BlindEmb, Complex.real_smul]

end
end GCTest
