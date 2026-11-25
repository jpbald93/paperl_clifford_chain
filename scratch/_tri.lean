import scratch.BlindCompareFull
open OnePoint Complex ComplexConjugate PaperLBlind
namespace Test
noncomputable section

lemma triP_eq_zero_of_common {a b c z : ℂ} (hz0 : z ≠ 0)
    (ha : Clifford.OnCircleM a z) (hb : Clifford.OnCircleM b z) (hc : Clifford.OnCircleM c z) :
    Clifford.triP a b c (conj a) (conj b) (conj c) = 0 := by
  have hza := (Clifford.onCircleM_iff a z).1 ha
  have hzb := (Clifford.onCircleM_iff b z).1 hb
  have hzc := (Clifford.onCircleM_iff c z).1 hc
  have hd : conj z * Clifford.triP a b c (conj a) (conj b) (conj c) = 0 := by
    rw [Clifford.triP, Clifford.det3]
    linear_combination (conj c - conj b) * hza + (conj a - conj c) * hzb + (conj b - conj a) * hzc
  exact (mul_eq_zero.mp hd).resolve_left ((map_ne_zero conj).2 hz0)

end
end Test
