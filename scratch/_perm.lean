import scratch.BlindCompareFull
open OnePoint Complex ComplexConjugate PaperLBlind
namespace Test
noncomputable section

lemma genTriple_swap23 {a b c : ℂ} (h : Clifford.GenTriple a b c) : Clifford.GenTriple a c b := by
  have ht : Clifford.triP a c b (conj a) (conj c) (conj b) = - Clifford.triP a b c (conj a) (conj b) (conj c) := by
    unfold Clifford.triP Clifford.det3; ring_nf
  have hc : Clifford.cycP a c b (conj a) (conj c) (conj b) = - Clifford.cycP a b c (conj a) (conj b) (conj c) := by
    unfold Clifford.cycP Clifford.det3; ring_nf
  rw [Clifford.GenTriple] at h ⊢
  rw [ht, hc]
  exact ⟨neg_ne_zero.mpr h.1, neg_ne_zero.mpr h.2⟩

lemma genTriple_cycle {a b c : ℂ} (h : Clifford.GenTriple a b c) : Clifford.GenTriple b c a := by
  have ht : Clifford.triP b c a (conj b) (conj c) (conj a) = Clifford.triP a b c (conj a) (conj b) (conj c) := by
    unfold Clifford.triP Clifford.det3; ring_nf
  have hc : Clifford.cycP b c a (conj b) (conj c) (conj a) = Clifford.cycP a b c (conj a) (conj b) (conj c) := by
    unfold Clifford.cycP Clifford.det3; ring_nf
  rw [Clifford.GenTriple] at h ⊢
  rw [ht, hc]
  exact h

lemma genTriple_of_ne {n : ℕ} {c : Fin n → ℂ} (h : Clifford.GenPosN c) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Clifford.GenTriple (c i) (c j) (c k) := by
  rcases lt_trichotomy i j with hijlt | rfl | hjilt
  · rcases lt_trichotomy j k with hjlt | rfl | hklt
    · exact h.2 i j k hijlt hjlt
    · exact (hjk rfl).elim
    · rcases lt_trichotomy i k with hiklt | rfl | hkilt
      · exact genTriple_swap23 (h.2 i k j hiklt hklt)
      · exact (hik rfl).elim
      · exact genTriple_cycle (h.2 k i j hkilt hijlt)
  · exact (hij rfl).elim
  · rcases lt_trichotomy i k with hiklt | rfl | hkilt
    · exact genTriple_cycle (genTriple_cycle (genTriple_swap23 (h.2 j i k hjilt hiklt)))
    · exact (hik rfl).elim
    · rcases lt_trichotomy j k with hjlt | rfl | hklt
      · exact genTriple_cycle (genTriple_cycle (h.2 j k i hjlt hkilt))
      · exact (hjk rfl).elim
      · exact genTriple_cycle (genTriple_swap23 (h.2 k j i hklt hjilt))

end
end Test
