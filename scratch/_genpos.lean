import scratch._bridge_work
import scratch._tri
import scratch._perm
open OnePoint Complex ComplexConjugate PaperLBlind
open Test
namespace GenTest
noncomputable section

lemma no_common {n : ℕ} {c : Fin n → ℂ} (h : Clifford.GenPosN c) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ ∃ z : ℂ, z ≠ 0 ∧ z ∈ BlindCircle (c i) ∧ z ∈ BlindCircle (c j) ∧ z ∈ BlindCircle (c k) := by
  rintro ⟨z, hz0, hzi, hzj, hzk⟩
  have ht := (genTriple_of_ne h hij hik hjk).1
  apply ht
  apply triP_eq_zero_of_common hz0
  · exact mem_sphere_iff_onCircleM (c i) z |>.1 (by simpa [BlindCircle] using hzi)
  · exact mem_sphere_iff_onCircleM (c j) z |>.1 (by simpa [BlindCircle] using hzj)
  · exact mem_sphere_iff_onCircleM (c k) z |>.1 (by simpa [BlindCircle] using hzk)

lemma blind_genpos {n : ℕ} {c : Fin n → ℂ} (h : Clifford.GenPosN c) : BlindGenPos c := by
  refine ⟨fun i j hij => bt_iff.2 (h.1 i j hij), ?_⟩
  intro i j k hij hik hjk
  refine ⟨no_common h hij hik hjk, ?_, ?_, ?_⟩
  · have hijt := h.1 i j hij
    have hikt := h.1 i k hik
    intro he
    rw [second_blind hijt, second_blind hikt] at he
    have hq0 : Clifford.second (c i) (c j) ≠ 0 := Clifford.second_ne_zero hijt
    have hqi : Clifford.second (c i) (c j) ∈ BlindCircle (c i) := by
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c i) _ |>.2 (Clifford.second_onCircleM_left hijt.ne)
    have hqj : Clifford.second (c i) (c j) ∈ BlindCircle (c j) := by
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c j) _ |>.2 (Clifford.second_onCircleM_right hijt.ne)
    have hqk : Clifford.second (c i) (c j) ∈ BlindCircle (c k) := by
      rw [he]
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c k) (Clifford.second (c i) (c k)) |>.2 (Clifford.second_onCircleM_right hikt.ne)
    exact (no_common h hij hik hjk) ⟨_, hq0, hqi, hqj, hqk⟩
  · have hijt := h.1 i j hij
    have hjkt := h.1 j k hjk
    intro he
    rw [second_blind hijt, second_blind hjkt] at he
    have hq0 : Clifford.second (c i) (c j) ≠ 0 := Clifford.second_ne_zero hijt
    have hqi : Clifford.second (c i) (c j) ∈ BlindCircle (c i) := by
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c i) _ |>.2 (Clifford.second_onCircleM_left hijt.ne)
    have hqj : Clifford.second (c i) (c j) ∈ BlindCircle (c j) := by
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c j) _ |>.2 (Clifford.second_onCircleM_right hijt.ne)
    have hqk : Clifford.second (c i) (c j) ∈ BlindCircle (c k) := by
      rw [he]
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c k) (Clifford.second (c j) (c k)) |>.2 (Clifford.second_onCircleM_right hjkt.ne)
    exact (no_common h hij hik hjk) ⟨_, hq0, hqi, hqj, hqk⟩
  · have hikt := h.1 i k hik
    have hjkt := h.1 j k hjk
    intro he
    rw [second_blind hikt, second_blind hjkt] at he
    have hq0 : Clifford.second (c i) (c k) ≠ 0 := Clifford.second_ne_zero hikt
    have hqi : Clifford.second (c i) (c k) ∈ BlindCircle (c i) := by
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c i) _ |>.2 (Clifford.second_onCircleM_left hikt.ne)
    have hqj : Clifford.second (c i) (c k) ∈ BlindCircle (c j) := by
      rw [he]
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c j) (Clifford.second (c j) (c k)) |>.2 (Clifford.second_onCircleM_left hjkt.ne)
    have hqk : Clifford.second (c i) (c k) ∈ BlindCircle (c k) := by
      rw [BlindCircle]; exact mem_sphere_iff_onCircleM (c k) _ |>.2 (Clifford.second_onCircleM_right hikt.ne)
    exact (no_common h hij hik hjk) ⟨_, hq0, hqi, hqj, hqk⟩

end
end GenTest
