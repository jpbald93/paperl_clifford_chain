theorem heven_mid_line_c6 (i : Fin 6) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf 6 c6 ∈ Y ∧
      ∀ j : Fin 5, EptInf 4 ((c6 ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  refine ⟨Clifford.lineS (p6 i) (u6 i), Or.inr ⟨p6 i, u6 i, u6_ne_zero i, rfl⟩, ?_, fun j => ?_⟩
  · rw [EptInf_c6]; exact Clifford.infty_mem_lineS _ _
  · have hg : GenPosN ((c6 ∘ i.succAbove) ∘ j.succAbove) :=
      (c6_genPosN.comp_succAbove i).comp_succAbove j
    rw [EptInf_eq_coe 4 _ (crossVec_KP4_P2_ne_zero _ hg), Ept]
    refine Clifford.mem_lineS (t := tt6 i j) ?_
    rw [Complex.real_smul]
    exact z6_collinear i j

end Clifford.MorleyKernel

#print axioms Clifford.MorleyKernel.z6_eq_div
#print axioms Clifford.MorleyKernel.z6_0_0
#print axioms Clifford.MorleyKernel.z6_0_1
#print axioms Clifford.MorleyKernel.z6_0_2
#print axioms Clifford.MorleyKernel.z6_0_3
#print axioms Clifford.MorleyKernel.z6_0_4
#print axioms Clifford.MorleyKernel.z6_1_0
#print axioms Clifford.MorleyKernel.z6_1_1
#print axioms Clifford.MorleyKernel.z6_1_2
#print axioms Clifford.MorleyKernel.z6_1_3
#print axioms Clifford.MorleyKernel.z6_1_4
#print axioms Clifford.MorleyKernel.z6_2_0
#print axioms Clifford.MorleyKernel.z6_2_1
#print axioms Clifford.MorleyKernel.z6_2_2
#print axioms Clifford.MorleyKernel.z6_2_3
#print axioms Clifford.MorleyKernel.z6_2_4
#print axioms Clifford.MorleyKernel.z6_3_0
#print axioms Clifford.MorleyKernel.z6_3_1
#print axioms Clifford.MorleyKernel.z6_3_2
#print axioms Clifford.MorleyKernel.z6_3_3
#print axioms Clifford.MorleyKernel.z6_3_4
#print axioms Clifford.MorleyKernel.z6_4_0
#print axioms Clifford.MorleyKernel.z6_4_1
#print axioms Clifford.MorleyKernel.z6_4_2
#print axioms Clifford.MorleyKernel.z6_4_3
#print axioms Clifford.MorleyKernel.z6_4_4
#print axioms Clifford.MorleyKernel.z6_5_0
#print axioms Clifford.MorleyKernel.z6_5_1
#print axioms Clifford.MorleyKernel.z6_5_2
#print axioms Clifford.MorleyKernel.z6_5_3
#print axioms Clifford.MorleyKernel.z6_5_4
#print axioms Clifford.MorleyKernel.u6_ne_zero
#print axioms Clifford.MorleyKernel.z6_collinear
#print axioms Clifford.MorleyKernel.c6_children_collinear_i0
#print axioms Clifford.MorleyKernel.c6_children_collinear
#print axioms Clifford.MorleyKernel.heven_mid_line_c6
#check @Clifford.MorleyKernel.c6_children_collinear_i0
#check @Clifford.MorleyKernel.c6_children_collinear
#check @Clifford.MorleyKernel.heven_mid_line_c6
#check @Clifford.MorleyKernel.z6_collinear
#check @Clifford.MorleyKernel.u6_ne_zero

/-! ## J16 Target B — the general `k = 0` line lemma (with two explicit non-degeneracies)

Mechanism. Under `hmid` (`P₃(v) = 0`) also `P₀(v) = conj P₃(v) = 0`, and row relation 2
(`rowRel2_gen`, `m = 2`) collapses to `Q₂(v) · P₀(w) = 0`, `w` = cross vector of the
5-subfamily `c ∘ i.succAbove`. With `Q₂(v) ≠ 0` this forces `P₀(w) = k3 = 0`, so the Clifford
equation of the subfamily is the real-linear `k0 − z k1 − z̄ k2 = 0` (`k2 = conj k1`); every child
Miquel point satisfies it (`cliffordEq_miquel_noT`), and with `Q₀(w) = k1 ≠ 0` it is a line. -/

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

/-- Every child level point of a 5-family satisfies the family's Clifford equation (no `k3 ≠ 0`
needed; this is the body of `stepOdd_two` before the `k3` factor is attached). -/
theorem cliffordEq_child (d : Fin 5 → ℂ) (j : Fin 5)
    (hP : crossVec (KP 4 (d ∘ j.succAbove) (fun k => conj ((d ∘ j.succAbove) k))) ⟨2, by omega⟩ ≠ 0) :
    cliffordEq (d 0) (d 1) (d 2) (d 3) (d 4)
      (levelPointN 4 (crossVec (KP 4 (d ∘ j.succAbove) (fun k => conj ((d ∘ j.succAbove) k))))) = 0 := by
  rw [levelPointN_four_cross _ hP]
  have hD : mD (d (j.succAbove 0)) (d (j.succAbove 1)) (d (j.succAbove 2)) (d (j.succAbove 3))
      (conj (d (j.succAbove 0))) (conj (d (j.succAbove 1))) (conj (d (j.succAbove 2)))
      (conj (d (j.succAbove 3))) ≠ 0 := by
    have h2 : crossVec (KP 4 (d ∘ j.succAbove) (fun k => conj ((d ∘ j.succAbove) k))) 2 ≠ 0 := hP
    rwa [crossVec_KP4_P2] at h2
  have H := cliffordEq_miquel_noT (e := d j) hD
  simp only [Function.comp_apply]
  fin_cases j
  · rw [cliffordEq, kK_p23451] at H; exact H
  · rw [cliffordEq, kK_p13452, neg_eq_zero] at H; exact H
  · rw [cliffordEq, kK_p12453] at H; exact H
  · rw [cliffordEq, kK_p12354, neg_eq_zero] at H; exact H
  · exact H

/-- `conj k1 = k2` at `y = conj x`. -/
theorem conj_k1_eq_k2 (x₁ x₂ x₃ x₄ x₅ : ℂ) :
    conj (k1 x₁ x₂ x₃ x₄ x₅ (conj x₁) (conj x₂) (conj x₃) (conj x₄) (conj x₅)) =
      k2 x₁ x₂ x₃ x₄ x₅ (conj x₁) (conj x₂) (conj x₃) (conj x₄) (conj x₅) := by
  rw [map_k1]; simp only [starRingEnd_self_apply]; rw [k2_swap]

/-- **The `hmid` consequence.** `P₃(v) = 0` and `Q₂(v) ≠ 0` force `P₀(w) = 0` for every
5-subfamily (row relation 2 at `m = 2`). -/
theorem subfamily_P0_zero (c : Fin 6 → ℂ)
    (hmid : crossVec (KP 6 c (fun j => conj (c j))) ⟨3, by omega⟩ = 0)
    (hlast : crossVec (KP 6 c (fun j => conj (c j))) 6 ≠ 0) (i : Fin 6) :
    crossVec (KP 5 (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 = 0 := by
  have h3 : crossVec (KP 6 c (fun j => conj (c j))) 3 = 0 := hmid
  have h0 : crossVec (KP 6 c (fun j => conj (c j))) 0 = 0 := by
    rw [← conj_crossVec_KP6_P, h3, map_zero]
  have R := rowRel2_gen 2 (by norm_num) c (fun j => conj (c j)) i
  have e3 : (⟨2 + 1, by omega⟩ : Fin (2 * 2 + 2 + 1)) = 3 := rfl
  have e6 : (Fin.last (2 * 2 + 2) : Fin (2 * 2 + 2 + 1)) = 6 := rfl
  rw [e3, e6] at R
  change -(crossVec (KP 6 c (fun j => conj (c j))) 0 * _) +
      crossVec (KP 6 c (fun j => conj (c j))) 3 * _ +
      crossVec (KP 6 c (fun j => conj (c j))) 6 *
        crossVec (KP 5 (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 0 = 0 at R
  rw [h0, h3] at R
  simp only [zero_mul, neg_zero, zero_add] at R
  exact (mul_eq_zero.1 R).resolve_left hlast

/-- **Target B (with explicit non-degeneracies).** At `n = 6` with vanishing middle coordinate,
the parent level point `EptInf 6 c = ∞` and the five children of every 5-subfamily lie on one
line through `∞` (`lineS`), provided
* `hlast` — the last parent coordinate `Q₂(v) = crossVec (KP 6 c c̄) 6` is nonzero, and
* `hQ0`  — the subfamily coordinate `Q₀(w) = crossVec (KP 5 (c ∘ i.succAbove) …) 3` (= `k1`) is
  nonzero (it is the normal vector of the line). -/
theorem heven_mid_line' (c : Fin 6 → ℂ) (h : GenPosN c)
    (hmid : crossVec (KP 6 c (fun j => conj (c j))) ⟨3, by omega⟩ = 0)
    (hlast : crossVec (KP 6 c (fun j => conj (c j))) 6 ≠ 0) (i : Fin 6)
    (hQ0 : crossVec (KP 5 (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 3 ≠ 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf 6 c ∈ Y ∧
      ∀ j : Fin 5, EptInf 4 ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y := by
  set d := c ∘ i.succAbove with hd
  have hw0 := subfamily_P0_zero c hmid hlast i
  rw [← hd, crossVec_KP5_P0] at hw0
  rw [crossVec_KP5_Q0] at hQ0
  set K0 := k0 (d 0) (d 1) (d 2) (d 3) (d 4) (conj (d 0)) (conj (d 1)) (conj (d 2)) (conj (d 3))
    (conj (d 4))
  set K1 := k1 (d 0) (d 1) (d 2) (d 3) (d 4) (conj (d 0)) (conj (d 1)) (conj (d 2)) (conj (d 3))
    (conj (d 4)) with hK1
  have hK2 : k2 (d 0) (d 1) (d 2) (d 3) (d 4) (conj (d 0)) (conj (d 1)) (conj (d 2)) (conj (d 3))
      (conj (d 4)) = conj K1 := (conj_k1_eq_k2 _ _ _ _ _).symm
  have hv : I / K1 ≠ 0 := div_ne_zero I_ne_zero hQ0
  refine ⟨Clifford.lineS (K0 / (2 * K1)) (I / K1), Or.inr ⟨_, _, hv, rfl⟩, ?_, fun j => ?_⟩
  · rw [EptInf_eq_infty 6 c hmid]; exact Clifford.infty_mem_lineS _ _
  · have hg : GenPosN (d ∘ j.succAbove) := (h.comp_succAbove i).comp_succAbove j
    have hP := crossVec_KP4_P2_ne_zero _ hg
    rw [EptInf_eq_coe 4 _ hP, Ept]
    have H := cliffordEq_child d j hP
    rw [cliffordEq, kK_expand, hw0, hK2] at H
    obtain ⟨t, ht⟩ := Clifford.mem_line_of (g₀ := K0) (g₁ := K1)
      (z := levelPointN 4 (crossVec (KP 4 (d ∘ j.succAbove) (fun k => conj ((d ∘ j.succAbove) k)))))
      hQ0 (by linear_combination H)
    exact Clifford.mem_lineS ht

end Clifford.MorleyKernel

#print axioms Clifford.MorleyKernel.cliffordEq_child
#print axioms Clifford.MorleyKernel.conj_k1_eq_k2
#print axioms Clifford.MorleyKernel.subfamily_P0_zero
#print axioms Clifford.MorleyKernel.heven_mid_line'
#check @Clifford.MorleyKernel.heven_mid_line'

namespace Clifford.MorleyKernel
open Complex ComplexConjugate Matrix

/-- Row `k` of `KP 6 x y *ᵥ v` when `v₀ = v₃ = v₄ = v₆ = 0`: `x y (v₂ x − v₁ y + v₅)`. -/
theorem KP6_mulVec_sparse {R : Type*} [CommRing R] (x y : Fin 6 → R) (v : Fin 7 → R)
    (h0 : v 0 = 0) (h3 : v 3 = 0) (h4 : v 4 = 0) (h6 : v 6 = 0) (k : Fin 6) :
    (KP 6 x y *ᵥ v) k = x k * y k * (v 2 * x k - v 1 * y k + v 5) := by
  simp only [mulVec, dotProduct]
  rw [Fin.sum_univ_seven]
  simp [KP, h0, h3, h4, h6]
  ring

/-- Three points satisfying one nontrivial affine relation `e + a x + b y = 0` have `det3 = 0`. -/
theorem det3_of_affine {K : Type*} [Field K] (e a b x₁ y₁ x₂ y₂ x₃ y₃ : K)
    (hne : e ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0)
    (r₁ : e + a * x₁ + b * y₁ = 0) (r₂ : e + a * x₂ + b * y₂ = 0) (r₃ : e + a * x₃ + b * y₃ = 0) :
    det3 1 x₁ y₁ 1 x₂ y₂ 1 x₃ y₃ = 0 := by
  have he : det3 1 x₁ y₁ 1 x₂ y₂ 1 x₃ y₃ * e = 0 := by
    unfold det3
    linear_combination (x₂ * y₃ - x₃ * y₂) * r₁ - (x₁ * y₃ - x₃ * y₁) * r₂ + (x₁ * y₂ - x₂ * y₁) * r₃
  have ha : det3 1 x₁ y₁ 1 x₂ y₂ 1 x₃ y₃ * a = 0 := by
    unfold det3
    linear_combination (y₂ - y₃) * r₁ + (y₃ - y₁) * r₂ + (y₁ - y₂) * r₃
  have hb : det3 1 x₁ y₁ 1 x₂ y₂ 1 x₃ y₃ * b = 0 := by
    unfold det3
    linear_combination (x₃ - x₂) * r₁ + (x₁ - x₃) * r₂ + (x₂ - x₁) * r₃
  rcases hne with h | h | h
  · exact (mul_eq_zero.1 he).resolve_right h
  · exact (mul_eq_zero.1 ha).resolve_right h
  · exact (mul_eq_zero.1 hb).resolve_right h

/-- **`Q₂(v) ≠ 0` from the rank condition.** Under general position, `P₃(v) = 0` and `v ≠ 0`
the last coordinate is nonzero: otherwise `v₀ = v₃ = v₄ = v₆ = 0` and every centre satisfies
the affine relation `v₅ + v₂ x − v₁ y = 0`, so `triP (c 0) (c 1) (c 2) = 0`. -/
theorem mid_last_ne_zero (c : Fin 6 → ℂ) (h : GenPosN c)
    (hmid : crossVec (KP 6 c (fun j => conj (c j))) ⟨3, by omega⟩ = 0)
    (hv : crossVec (KP 6 c (fun j => conj (c j))) ≠ 0) :
    crossVec (KP 6 c (fun j => conj (c j))) 6 ≠ 0 := by
  set v := crossVec (KP 6 c (fun j => conj (c j))) with hvdef
  intro h6
  have h3 : v 3 = 0 := hmid
  have h0 : v 0 = 0 := by rw [hvdef, ← conj_crossVec_KP6_P, ← hvdef, h3, map_zero]
  have h4 : v 4 = 0 := by
    have := conj_crossVec_KP6_Q c
    rw [← hvdef, h6, map_zero] at this
    exact neg_eq_zero.1 this.symm
  have hc := hc_of_genPos (by norm_num) c h
  have row : ∀ k : Fin 6, v 5 + v 2 * c k + (-v 1) * conj (c k) = 0 := by
    intro k
    have hk := congrFun (mulVec_crossVec (KP 6 c (fun j => conj (c j)))) k
    rw [← hvdef, KP6_mulVec_sparse _ _ v h0 h3 h4 h6 k, Pi.zero_apply] at hk
    have hxy : c k * conj (c k) ≠ 0 := mul_ne_zero (hc k) ((map_ne_zero _).2 (hc k))
    have := (mul_eq_zero.1 hk).resolve_left hxy
    linear_combination this
  have hne : v 5 ≠ 0 ∨ v 2 ≠ 0 ∨ -v 1 ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not, neg_eq_zero] at hcon
    obtain ⟨h5, h2, h1⟩ := hcon
    apply hv
    funext j
    fin_cases j <;> assumption
  have ht := det3_of_affine _ _ _ _ _ _ _ _ _ hne (row 0) (row 1) (row 2)
  exact (h.2 0 1 2 (by decide) (by decide)).1 ht

/-- **Target B** (`heven` shape; non-degeneracies: the rank condition `v ≠ 0` on the parent, and
the line normal `Q₀(w) = k1 ≠ 0` on the subfamily). -/
theorem heven_mid_line (c : Fin 6 → ℂ) (hc : ∀ j, c j ≠ 0) (h : GenPosN c)
    (hmid : crossVec (KP 6 c (fun j => conj (c j))) ⟨3, by omega⟩ = 0)
    (hv : crossVec (KP 6 c (fun j => conj (c j))) ≠ 0) (i : Fin 6)
    (hQ0 : crossVec (KP 5 (c ∘ i.succAbove) (fun r => conj ((c ∘ i.succAbove) r))) 3 ≠ 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      EptInf 6 c ∈ Y ∧
      ∀ j : Fin 5, EptInf 4 ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y :=
  heven_mid_line' c h hmid (mid_last_ne_zero c h hmid hv) i hQ0

end Clifford.MorleyKernel

#print axioms Clifford.MorleyKernel.KP6_mulVec_sparse
#print axioms Clifford.MorleyKernel.det3_of_affine
#print axioms Clifford.MorleyKernel.mid_last_ne_zero
#print axioms Clifford.MorleyKernel.heven_mid_line
#check @Clifford.MorleyKernel.heven_mid_line
