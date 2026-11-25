import scratch.BlindCompareFull
open OnePoint
open Complex ComplexConjugate PaperLBlind
namespace Test
noncomputable section

lemma mem_sphere_iff_onCircleM (c z : ℂ) :
    z ∈ Metric.sphere c ‖c‖ ↔ Clifford.OnCircleM c z := by
  rw [Metric.mem_sphere, Complex.dist_eq]
  constructor
  · intro h
    have hsq : ‖z - c‖ ^ 2 = ‖c‖ ^ 2 := by rw [h]
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp [Complex.normSq_apply] at hsq
    rw [Clifford.OnCircleM]
    nlinarith [hsq]
  · intro h
    have hsq : ‖z - c‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      rw [Clifford.OnCircleM] at h
      nlinarith [h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with heq | heq
    · exact heq
    · have hz := norm_nonneg (z - c); have hc := norm_nonneg c
      nlinarith

lemma point_eq_second {c d z : ℂ} (hcd : c ≠ d) (hz0 : z ≠ 0)
    (hz1 : z ∈ BlindCircle c) (hz2 : z ∈ BlindCircle d) : z = Clifford.second c d := by
  have h1 : z * conj z = conj c * z + c * conj z :=
    (Clifford.onCircleM_iff c z).1 (mem_sphere_iff_onCircleM c z |>.1 (by simpa [BlindCircle] using hz1))
  have h2 : z * conj z = conj d * z + d * conj z :=
    (Clifford.onCircleM_iff d z).1 (mem_sphere_iff_onCircleM d z |>.1 (by simpa [BlindCircle] using hz2))
  have hE : (conj c - conj d) * z + (c - d) * conj z = 0 := by
    linear_combination h2 - h1
  have hA : conj c - conj d ≠ 0 := Clifford.conj_sub_ne_zero hcd
  have hE' : (c - d) * conj z = -((conj c - conj d) * z) := by
    linear_combination hE
  have h1B' : z * ((c - d) * conj z) = (c - d) * (conj c * z) + c * ((c - d) * conj z) := by
    have h1B : (c - d) * (z * conj z) = (c - d) * (conj c * z + c * conj z) := by rw [h1]
    linear_combination h1B
  rw [hE'] at h1B'
  have hzfac : z * ((conj c - conj d) * z + (c - d) * conj c - c * (conj c - conj d)) = 0 := by
    linear_combination -h1B'
  have hkey0 : (conj c - conj d) * z + (c - d) * conj c - c * (conj c - conj d) = 0 :=
    (mul_eq_zero.mp hzfac).resolve_left hz0
  have hzkey : (conj c - conj d) * z = conj c * d - c * conj d := by
    linear_combination hkey0
  rw [eq_comm, Clifford.second]
  rw [div_eq_iff hA]
  simpa [mul_comm] using hzkey.symm

lemma blindTransversal_ne {c d : ℂ} (h : BlindTransversal c d) : c ≠ d := by
  rcases h.exists with ⟨z, hz0, hzc, hzd⟩
  intro hcd
  subst d
  by_cases hc0 : c = 0
  · subst c
    rw [BlindCircle, Metric.mem_sphere, dist_zero_right] at hzc
    rw [norm_zero] at hzc
    exact hz0 (norm_eq_zero.mp hzc)
  · have hI1 : (1 + Complex.I : ℂ) ≠ 0 := by
      intro hh
      have := congrArg Complex.im hh
      norm_num at this
    have hI2 : (1 - Complex.I : ℂ) ≠ 0 := by
      intro hh
      have := congrArg Complex.im hh
      norm_num at this
    have hp0 : c + c * Complex.I ≠ 0 := by
      rw [show c + c * Complex.I = c * (1 + Complex.I) by ring]
      exact mul_ne_zero hc0 hI1
    have hq0 : c - c * Complex.I ≠ 0 := by
      rw [show c - c * Complex.I = c * (1 - Complex.I) by ring]
      exact mul_ne_zero hc0 hI2
    have hp_mem : c + c * Complex.I ∈ BlindCircle c := by
      rw [BlindCircle, Metric.mem_sphere, Complex.dist_eq]
      rw [show c + c * Complex.I - c = c * Complex.I by ring]
      simp
    have hq_mem : c - c * Complex.I ∈ BlindCircle c := by
      rw [BlindCircle, Metric.mem_sphere, Complex.dist_eq]
      rw [show c - c * Complex.I - c = -(c * Complex.I) by ring]
      simp
    have hpq : c + c * Complex.I ≠ c - c * Complex.I := by
      intro he
      have he' : (2 : ℂ) * c * Complex.I = 0 := by linear_combination he
      exact (mul_ne_zero (mul_ne_zero (by norm_num) hc0) (by norm_num : Complex.I ≠ 0)) he'
    exact hpq (h.unique ⟨hp0, hp_mem, hp_mem⟩ ⟨hq0, hq_mem, hq_mem⟩)

lemma bt_iff {c d : ℂ} : BlindTransversal c d ↔ Clifford.Transversal c d := by
  constructor
  · intro h
    rcases h.exists with ⟨z, hz0, hzc, hzd⟩
    have hcd := blindTransversal_ne h
    have hzkey := point_eq_second hcd hz0 hzc hzd
    have hsec0 : Clifford.second c d ≠ 0 := by simpa [hzkey] using hz0
    intro htr
    apply hsec0
    rw [Clifford.second, sub_eq_zero.mpr htr, zero_div]
  · intro h
    refine ⟨Clifford.second c d, ?_, ?_⟩
    · exact ⟨Clifford.second_ne_zero h,
        by rw [BlindCircle]; exact mem_sphere_iff_onCircleM c (Clifford.second c d) |>.2 (Clifford.second_onCircleM_left h.ne),
        by rw [BlindCircle]; exact mem_sphere_iff_onCircleM d (Clifford.second c d) |>.2 (Clifford.second_onCircleM_right h.ne)⟩
    · intro z hz
      exact point_eq_second h.ne hz.1 hz.2.1 hz.2.2

lemma second_blind {c d : ℂ} (h : Clifford.Transversal c d) :
    BlindSecond c d = Clifford.second c d := by
  classical
  have hbt : BlindTransversal c d := bt_iff.2 h
  rw [BlindSecond, dif_pos hbt]
  have hspec := Classical.choose_spec hbt.exists
  have hsecond : Clifford.second c d ≠ 0 ∧ (Clifford.second c d) ∈ BlindCircle c ∧
      (Clifford.second c d) ∈ BlindCircle d := ⟨Clifford.second_ne_zero h,
    by rw [BlindCircle]; exact mem_sphere_iff_onCircleM c (Clifford.second c d) |>.2 (Clifford.second_onCircleM_left h.ne),
    by rw [BlindCircle]; exact mem_sphere_iff_onCircleM d (Clifford.second c d) |>.2 (Clifford.second_onCircleM_right h.ne)⟩
  have heq := hbt.unique hspec hsecond
  exact heq

end
end Test
