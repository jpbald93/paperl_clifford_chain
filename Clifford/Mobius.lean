import Clifford.Classify

/-!
# Clifford's chain on the Riemann sphere

`Clifford.Chain` (in `Clifford/Clean.lean`) lives in the finite plane `ℂ`, and
`Clifford.Counter6.not_chain6` shows that this is too small: for the six centres `Counter6.cx` the
level-6 Clifford point is the point at infinity. Here the carrier is `OnePoint ℂ`:

* `IsGCircleS X`: `X` is a circle `↑(Metric.sphere o r)` or a line together with `∞` (`lineS p v`);
* `ChainS n c X`: the same alternation as `Chain`, with objects in `Set (OnePoint ℂ)`.

`liftS Y` is the closure of a generalized circle of `ℂ` in the sphere (add `∞` iff `Y` is
unbounded); `chainS_of_chain` transports every finite chain object, which ports the base cases
`n ≤ 5`. The headline `Counter6.chainS_six` proves `ChainS 6 Counter6.cx {∞}`, and
`Counter6.chainS_six_unique` shows `{∞}` is the only level-6 object.
-/

namespace Clifford

open Complex ComplexConjugate EuclideanGeometry OnePoint

/-- The line through `p` with direction `v` on the Riemann sphere: it contains `∞`. -/
def lineS (p v : ℂ) : Set (OnePoint ℂ) :=
  insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z | ∃ t : ℝ, z = p + t • v})

/-- A generalized circle on the Riemann sphere: a circle of `ℂ`, or a line of `ℂ` plus `∞`. -/
def IsGCircleS (X : Set (OnePoint ℂ)) : Prop :=
  (∃ o : ℂ, ∃ r : ℝ, X = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere o r) ∨
    ∃ p v : ℂ, v ≠ 0 ∧ X = lineS p v

/-- `ChainS n c X`: `X` is a Clifford object of level `n` of the circles through `M = 0` with
centres `c`, on the Riemann sphere. Same recursion as `Chain`; for even `n ≥ 4`, `X = {p}` with
`p : OnePoint ℂ` (`∞` allowed), for odd `n ≥ 3`, `X` is an `IsGCircleS`. -/
def ChainS : (n : ℕ) → (Fin n → ℂ) → Set (OnePoint ℂ) → Prop
  | 0, _, X => X = {((0 : ℂ) : OnePoint ℂ)}
  | 1, c, X => X = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (c 0) ‖c 0‖
  | 2, c, X => X = {((second (c 0) (c 1) : ℂ) : OnePoint ℂ)}
  | n + 3, c, X =>
    if n % 2 = 0 then
      IsGCircleS X ∧ ∀ i : Fin (n + 3), ∃ p, ChainS (n + 2) (c ∘ i.succAbove) {p} ∧ p ∈ X
    else
      ∃ p, X = {p} ∧ ∀ i : Fin (n + 3), ∃ Y, ChainS (n + 2) (c ∘ i.succAbove) Y ∧ p ∈ Y

/-- The Clifford chain on the Riemann sphere. -/
def CliffordChainS (n : ℕ) : Prop := ∀ c : Fin n → ℂ, GenPosN c → ∃ X, ChainS n c X

/-! ## From the plane to the sphere -/

/-- The closure in `OnePoint ℂ` of a generalized circle: add `∞` iff the set is unbounded. -/
def liftS (Y : Set ℂ) : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' Y ∪ {x | x = ∞ ∧ ¬ Bornology.IsBounded Y}

theorem coe_mem_liftS {Y : Set ℂ} {z : ℂ} : (z : OnePoint ℂ) ∈ liftS Y ↔ z ∈ Y := by
  constructor
  · rintro (⟨w, hw, hwz⟩ | ⟨h, -⟩)
    · rwa [← coe_injective hwz]
    · exact absurd h (coe_ne_infty z)
  · intro h; exact Or.inl ⟨z, h, rfl⟩

theorem liftS_of_bounded {Y : Set ℂ} (h : Bornology.IsBounded Y) :
    liftS Y = ((↑) : ℂ → OnePoint ℂ) '' Y := by
  ext x; constructor
  · rintro (hx | ⟨-, hx⟩)
    · exact hx
    · exact absurd h hx
  · exact Or.inl

theorem liftS_singleton (p : ℂ) : liftS {p} = {(p : OnePoint ℂ)} := by
  rw [liftS_of_bounded Bornology.isBounded_singleton, Set.image_singleton]

theorem not_bounded_line {p v : ℂ} (hv : v ≠ 0) :
    ¬ Bornology.IsBounded {z : ℂ | ∃ t : ℝ, z = p + t • v} := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t : ℝ := (|C| + ‖p‖ + 1) / ‖v‖
  have h1 := hC (p + t • v) ⟨t, rfl⟩
  have h2 : ‖t • v‖ = |C| + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hnv.ne']
  have h3 : ‖t • v‖ ≤ ‖p + t • v‖ + ‖p‖ := by
    have := norm_sub_le (p + t • v) p
    rwa [add_sub_cancel_left] at this
  linarith [le_abs_self C]

theorem IsGCircle.liftS {Y : Set ℂ} (h : IsGCircle Y) : IsGCircleS (liftS Y) := by
  rcases h with ⟨o, r, rfl⟩ | ⟨p, v, hv, rfl⟩
  · exact Or.inl ⟨o, r, liftS_of_bounded Metric.isBounded_sphere⟩
  · refine Or.inr ⟨p, v, hv, ?_⟩
    ext x; constructor
    · rintro (hx | ⟨rfl, -⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
    · rintro (rfl | hx)
      · exact Or.inr ⟨rfl, not_bounded_line hv⟩
      · exact Or.inl hx

/-- The finite part of a generalized circle on the sphere is a generalized circle of `ℂ`. -/
theorem IsGCircleS.preimage {X : Set (OnePoint ℂ)} (h : IsGCircleS X) :
    IsGCircle (((↑) : ℂ → OnePoint ℂ) ⁻¹' X) := by
  rcases h with ⟨o, r, rfl⟩ | ⟨p, v, hv, rfl⟩
  · exact Or.inl ⟨o, r, Set.preimage_image_eq _ coe_injective⟩
  · refine Or.inr ⟨p, v, hv, ?_⟩
    ext z; constructor
    · rintro (h | ⟨w, hw, hwz⟩)
      · exact absurd h (coe_ne_infty z)
      · rwa [← coe_injective hwz]
    · intro hz; exact Or.inr ⟨z, hz, rfl⟩

/-- `∞` lies on a generalized circle of the sphere only if it is a line. -/
theorem IsGCircleS.infty_mem {X : Set (OnePoint ℂ)} (h : IsGCircleS X) (hX : ∞ ∈ X) :
    ∃ p v : ℂ, v ≠ 0 ∧ X = lineS p v := by
  rcases h with ⟨o, r, rfl⟩ | h
  · obtain ⟨w, -, hw⟩ := hX; exact absurd hw (coe_ne_infty w)
  · exact h

/-- **Transport.** Every Clifford object of the finite plane, closed up in the sphere, is a
Clifford object on the sphere. -/
theorem chainS_of_chain : (n : ℕ) → (c : Fin n → ℂ) → (Y : Set ℂ) → Chain n c Y →
    ChainS n c (liftS Y)
  | 0, c, Y, h => by
    have h' : Y = {0} := h
    show liftS Y = _
    rw [h', liftS_singleton]
  | 1, c, Y, h => by
    have h' : Y = Metric.sphere (c 0) ‖c 0‖ := h
    show liftS Y = _
    rw [h', liftS_of_bounded Metric.isBounded_sphere]
  | 2, c, Y, h => by
    have h' : Y = {second (c 0) (c 1)} := h
    show liftS Y = _
    rw [h', liftS_singleton]
  | n + 3, c, Y, h => by
    unfold Chain at h
    unfold ChainS
    by_cases hn : n % 2 = 0
    · rw [if_pos hn] at h
      rw [if_pos hn]
      obtain ⟨hY, hi⟩ := h
      refine ⟨hY.liftS, fun i => ?_⟩
      obtain ⟨p, hp, hpY⟩ := hi i
      refine ⟨(p : OnePoint ℂ), ?_, coe_mem_liftS.2 hpY⟩
      have := chainS_of_chain (n + 2) _ _ hp
      rwa [liftS_singleton] at this
    · rw [if_neg hn] at h
      rw [if_neg hn]
      obtain ⟨p, rfl, hi⟩ := h
      refine ⟨(p : OnePoint ℂ), liftS_singleton p, fun i => ?_⟩
      obtain ⟨Z, hZ, hpZ⟩ := hi i
      exact ⟨liftS Z, chainS_of_chain (n + 2) _ _ hZ, coe_mem_liftS.2 hpZ⟩

theorem chainS_of_chain_pt {n : ℕ} {c : Fin n → ℂ} {p : ℂ} (h : Chain n c {p}) :
    ChainS n c {(p : OnePoint ℂ)} := by
  have := chainS_of_chain n c _ h
  rwa [liftS_singleton] at this

theorem cliffordChainS_of_cliffordChain {n : ℕ} (h : CliffordChain n) : CliffordChainS n :=
  fun c hc => let ⟨Y, hY⟩ := h c hc; ⟨liftS Y, chainS_of_chain n c Y hY⟩

/-! ## The base cases, on the sphere -/

theorem chain3_ofS (c : Fin 3 → ℂ) (q : ℂ)
    (hq : OnCircle3 (second (c 0) (c 1)) (second (c 0) (c 2)) (second (c 1) (c 2)) q) :
    ∃ Y, ChainS 3 c Y ∧ (q : OnePoint ℂ) ∈ Y := by
  obtain ⟨Y, hY, hqY⟩ := chain3_of c q hq
  exact ⟨liftS Y, chainS_of_chain 3 c Y hY, coe_mem_liftS.2 hqY⟩

theorem chain4_ofS (c : Fin 4 → ℂ) (h : GenPos4 (c 0) (c 1) (c 2) (c 3)) :
    ChainS 4 c {((miquel (c 0) (c 1) (c 2) (c 3) : ℂ) : OnePoint ℂ)} :=
  chainS_of_chain_pt (chain4_of c h)

theorem exists_gcircleS {s : Set ℂ} (h : Cospherical s ∨ Collinear ℝ s) :
    ∃ X, IsGCircleS X ∧ ((↑) : ℂ → OnePoint ℂ) '' s ⊆ X := by
  obtain ⟨Y, hY, hs⟩ := exists_gcircle h
  exact ⟨liftS Y, hY.liftS, fun x ⟨z, hz, hzx⟩ => hzx ▸ coe_mem_liftS.2 (hs hz)⟩

/-- Every level `n ≤ 5` holds on the sphere (from `cliffordChain_iff`). -/
theorem cliffordChainS_of_le_five {n : ℕ} (hn : n ≤ 5) : CliffordChainS n :=
  cliffordChainS_of_cliffordChain ((cliffordChain_iff n).2 hn)

theorem cliffordChain_threeS : CliffordChainS 3 :=
  cliffordChainS_of_cliffordChain cliffordChain_three

theorem cliffordChain_fourS : CliffordChainS 4 := by
  intro c h
  exact ⟨_, chain4_ofS c h.pos4⟩

theorem cliffordChain_fiveS : CliffordChainS 5 := by
  intro c h
  have h5 := h.pos5
  obtain ⟨X, hX, hs⟩ := exists_gcircleS (clifford_two_clean h5)
  refine ⟨X, hX, fun i => ?_⟩
  fin_cases i
  · exact ⟨((miquel (c 1) (c 2) (c 3) (c 4) : ℂ) : OnePoint ℂ), chain4_ofS (c ∘ Fin.succAbove 0) h5.pos4_bcde,
      hs (Set.mem_image_of_mem _ (by simp))⟩
  · exact ⟨((miquel (c 0) (c 2) (c 3) (c 4) : ℂ) : OnePoint ℂ), chain4_ofS (c ∘ Fin.succAbove 1) h5.pos4_acde,
      hs (Set.mem_image_of_mem _ (by simp))⟩
  · exact ⟨((miquel (c 0) (c 1) (c 3) (c 4) : ℂ) : OnePoint ℂ), chain4_ofS (c ∘ Fin.succAbove 2) h5.pos4_abde,
      hs (Set.mem_image_of_mem _ (by simp))⟩
  · exact ⟨((miquel (c 0) (c 1) (c 2) (c 4) : ℂ) : OnePoint ℂ), chain4_ofS (c ∘ Fin.succAbove 3) h5.pos4_abce,
      hs (Set.mem_image_of_mem _ (by simp))⟩
  · exact ⟨((miquel (c 0) (c 1) (c 2) (c 3) : ℂ) : OnePoint ℂ), chain4_ofS (c ∘ Fin.succAbove 4) h5.pos4_abcd,
      hs (Set.mem_image_of_mem _ (by simp))⟩


/-! ## Reading back a sphere chain at low levels -/

/-- Real collinearity determinant of three points. -/
def colD (a b c : ℂ) : ℝ := det3 1 a.re a.im 1 b.re b.im 1 c.re c.im

theorem colD_eq_zero {p v a b c : ℂ} (ha : (a : OnePoint ℂ) ∈ lineS p v)
    (hb : (b : OnePoint ℂ) ∈ lineS p v) (hc : (c : OnePoint ℂ) ∈ lineS p v) : colD a b c = 0 := by
  rcases ha with ha | ⟨a', ⟨ta, rfl⟩, ha⟩
  · exact absurd ha (coe_ne_infty a)
  rcases hb with hb | ⟨b', ⟨tb, rfl⟩, hb⟩
  · exact absurd hb (coe_ne_infty b)
  rcases hc with hc | ⟨c', ⟨tc, rfl⟩, hc⟩
  · exact absurd hc (coe_ne_infty c)
  rw [← coe_injective ha, ← coe_injective hb, ← coe_injective hc]
  simp only [colD, det3, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem chain3S_mem {x y z : ℂ} {Y : Set (OnePoint ℂ)} (h : ChainS 3 ![x, y, z] Y) :
    IsGCircleS Y ∧ ((second y z : ℂ) : OnePoint ℂ) ∈ Y ∧ ((second x z : ℂ) : OnePoint ℂ) ∈ Y ∧
      ((second x y : ℂ) : OnePoint ℂ) ∈ Y := by
  obtain ⟨hY, h⟩ := (h : IsGCircleS Y ∧
    ∀ i : Fin 3, ∃ p, ChainS 2 (![x, y, z] ∘ i.succAbove) {p} ∧ p ∈ Y)
  obtain ⟨p0, e0, m0⟩ := h 0
  obtain ⟨p1, e1, m1⟩ := h 1
  obtain ⟨p2, e2, m2⟩ := h 2
  rw [Set.singleton_eq_singleton_iff.1 e0] at m0
  rw [Set.singleton_eq_singleton_iff.1 e1] at m1
  rw [Set.singleton_eq_singleton_iff.1 e2] at m2
  exact ⟨hY, m0, m1, m2⟩

/-- A level-3 object on the sphere has, as finite part, a level-3 object of the plane. -/
theorem chain3_of_chainS {d : Fin 3 → ℂ} {Y : Set (OnePoint ℂ)} (h : ChainS 3 d Y) :
    Chain 3 d (((↑) : ℂ → OnePoint ℂ) ⁻¹' Y) := by
  have e : d = ![d 0, d 1, d 2] := by funext k; fin_cases k <;> rfl
  rw [e] at h ⊢
  obtain ⟨hY, m0, m1, m2⟩ := chain3S_mem h
  refine ⟨hY.preimage, fun i => ?_⟩
  fin_cases i
  · exact ⟨_, rfl, m0⟩
  · exact ⟨_, rfl, m1⟩
  · exact ⟨_, rfl, m2⟩

/-- A finite level-4 point on the sphere is a level-4 point of the plane. -/
theorem chain4_of_chainS {d : Fin 4 → ℂ} {q : ℂ} (h : ChainS 4 d {(q : OnePoint ℂ)}) :
    Chain 4 d {q} := by
  obtain ⟨p, hp, h⟩ := (h : ∃ p, ({(q : OnePoint ℂ)} : Set (OnePoint ℂ)) = {p} ∧
    ∀ i : Fin 4, ∃ Y, ChainS 3 (d ∘ i.succAbove) Y ∧ p ∈ Y)
  rw [← Set.singleton_eq_singleton_iff.1 hp] at h
  refine ⟨q, rfl, fun i => ?_⟩
  obtain ⟨Y, hY, hq⟩ := h i
  exact ⟨_, chain3_of_chainS hY, hq⟩

/-- If `∞` is a level-4 point, the three second intersections of the last three circles are
collinear. -/
theorem chain4S_infty {x y z w : ℂ} (h : ChainS 4 ![x, y, z, w] {∞}) :
    colD (second z w) (second y w) (second y z) = 0 := by
  obtain ⟨p, hp, h⟩ := (h : ∃ p, ({∞} : Set (OnePoint ℂ)) = {p} ∧
    ∀ i : Fin 4, ∃ Y, ChainS 3 (![x, y, z, w] ∘ i.succAbove) Y ∧ p ∈ Y)
  rw [← Set.singleton_eq_singleton_iff.1 hp] at h
  have e0 : ![x, y, z, w] ∘ Fin.succAbove 0 = ![y, z, w] := by funext k; fin_cases k <;> rfl
  obtain ⟨Y, hY, hi⟩ := h 0
  rw [e0] at hY
  obtain ⟨g, a, b, c⟩ := chain3S_mem hY
  obtain ⟨p, v, -, rfl⟩ := g.infty_mem hi
  exact colD_eq_zero a b c

theorem chain5S_mem {a b c d e : ℂ} {Y : Set (OnePoint ℂ)} (h : ChainS 5 ![a, b, c, d, e] Y) :
    IsGCircleS Y ∧ (∃ q, ChainS 4 ![b, c, d, e] {q} ∧ q ∈ Y) ∧
      (∃ q, ChainS 4 ![a, c, d, e] {q} ∧ q ∈ Y) ∧ (∃ q, ChainS 4 ![a, b, d, e] {q} ∧ q ∈ Y) := by
  obtain ⟨hY, h⟩ := (h : IsGCircleS Y ∧
    ∀ i : Fin 5, ∃ q, ChainS 4 (![a, b, c, d, e] ∘ i.succAbove) {q} ∧ q ∈ Y)
  have e0 : ![a, b, c, d, e] ∘ Fin.succAbove 0 = ![b, c, d, e] := by funext k; fin_cases k <;> rfl
  have e1 : ![a, b, c, d, e] ∘ Fin.succAbove 1 = ![a, c, d, e] := by funext k; fin_cases k <;> rfl
  have e2 : ![a, b, c, d, e] ∘ Fin.succAbove 2 = ![a, b, d, e] := by funext k; fin_cases k <;> rfl
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  exact ⟨hY, h0, h1, h2⟩

theorem cD_eq_zeroS {Y : Set (OnePoint ℂ)} (hY : IsGCircleS Y) {a b c q : ℂ}
    (ha : (a : OnePoint ℂ) ∈ Y) (hb : (b : OnePoint ℂ) ∈ Y) (hc : (c : OnePoint ℂ) ∈ Y)
    (hq : (q : OnePoint ℂ) ∈ Y) : cD a b c q = 0 :=
  cD_eq_zero hY.preimage ha hb hc hq

/-! ## The six circles `Counter6.cx` on the sphere -/

theorem GenPosN.comp_succAbove {n : ℕ} {c : Fin (n + 1) → ℂ} (h : GenPosN c) (i : Fin (n + 1)) :
    GenPosN (c ∘ i.succAbove) :=
  ⟨fun _ _ hab => h.1 _ _ (Fin.succAbove_right_injective.ne hab),
    fun _ _ _ h1 h2 => h.2 _ _ _ (Fin.strictMono_succAbove i h1) (Fin.strictMono_succAbove i h2)⟩

theorem mem_lineS {p v z : ℂ} {t : ℝ} (h : z = p + t • v) : (z : OnePoint ℂ) ∈ lineS p v :=
  Or.inr ⟨z, ⟨t, h⟩, rfl⟩

theorem infty_mem_lineS (p v : ℂ) : (∞ : OnePoint ℂ) ∈ lineS p v := Or.inl rfl

theorem chain4S_of_eq {d : Fin 4 → ℂ} (h : GenPos4 (d 0) (d 1) (d 2) (d 3)) {m : ℂ}
    (hm : ∀ q, Chain 4 d {q} → q = m) : ChainS 4 d {(m : OnePoint ℂ)} := by
  have h4 := chain4_of d h
  rw [hm _ h4] at h4
  exact chainS_of_chain_pt h4

theorem chain5S_of {d : Fin 5 → ℂ} {X : Set (OnePoint ℂ)} (hX : IsGCircleS X)
    (h : ∀ j : Fin 5, ∃ p, ChainS 4 (d ∘ j.succAbove) {p} ∧ p ∈ X) : ChainS 5 d X := ⟨hX, h⟩

theorem chain6S_of {d : Fin 6 → ℂ} {p : OnePoint ℂ}
    (h : ∀ i : Fin 6, ∃ Y, ChainS 5 (d ∘ i.succAbove) Y ∧ p ∈ Y) : ChainS 6 d {p} :=
  ⟨p, rfl, h⟩

/-! ## General `n`: reduction to two incidence statements -/

theorem chainS_odd {m : ℕ} {c : Fin (2 * m + 3) → ℂ} {X : Set (OnePoint ℂ)} :
    ChainS (2 * m + 3) c X ↔
      IsGCircleS X ∧ ∀ i : Fin (2 * m + 3), ∃ p, ChainS (2 * m + 2) (c ∘ i.succAbove) {p} ∧ p ∈ X := by
  rw [ChainS, if_pos (by omega)]

theorem chainS_even {m : ℕ} {c : Fin (2 * m + 4) → ℂ} {X : Set (OnePoint ℂ)} :
    ChainS (2 * m + 4) c X ↔
      ∃ p, X = {p} ∧ ∀ i : Fin (2 * m + 4), ∃ Y, ChainS (2 * m + 3) (c ∘ i.succAbove) Y ∧ p ∈ Y := by
  show ChainS ((2 * m + 1) + 3) c X ↔ _
  rw [ChainS, if_neg (by omega)]

/-- **Reduction of the general chain on the sphere** to two incidence statements about a
candidate even-level point `E` (see the report). -/
theorem cliffordChainS_all_of (E : (n : ℕ) → (Fin n → ℂ) → OnePoint ℂ)
    (h4 : ∀ c : Fin 4 → ℂ, GenPosN c → ChainS 4 c {E 4 c})
    (hodd : ∀ (k : ℕ) (d : Fin (2 * k + 5) → ℂ), GenPosN d →
      ∃ Y, IsGCircleS Y ∧ ∀ i : Fin (2 * k + 5), E (2 * k + 4) (d ∘ i.succAbove) ∈ Y)
    (heven : ∀ (k : ℕ) (c : Fin (2 * k + 6) → ℂ), GenPosN c → ∀ i : Fin (2 * k + 6),
      ∃ Y, IsGCircleS Y ∧ E (2 * k + 6) c ∈ Y ∧
        ∀ j : Fin (2 * k + 5), E (2 * k + 4) ((c ∘ i.succAbove) ∘ j.succAbove) ∈ Y)
    (n : ℕ) (hn : 3 ≤ n) : CliffordChainS n := by
  have P : ∀ (k : ℕ) (c : Fin (2 * k + 4) → ℂ), GenPosN c →
      ChainS (2 * k + 4) c {E (2 * k + 4) c} := by
    intro k
    induction k with
    | zero => exact h4
    | succ k ih =>
      intro c hc
      have hc' : GenPosN (c : Fin (2 * k + 6) → ℂ) := hc
      show ChainS (2 * (k + 1) + 4) c {E (2 * k + 6) c}
      rw [chainS_even]
      refine ⟨_, rfl, fun i => ?_⟩
      obtain ⟨Y, hY, hE, hj⟩ := heven k c hc' i
      refine ⟨Y, ?_, hE⟩
      show ChainS (2 * (k + 1) + 3) _ Y
      rw [chainS_odd]
      exact ⟨hY, fun j => ⟨_, ih _ ((hc'.comp_succAbove i).comp_succAbove j), hj j⟩⟩
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 3 ∨ n = 2 * m + 4 := ⟨(n - 3) / 2, by omega⟩
  · rcases m with _ | k
    · exact cliffordChain_threeS
    · intro d hd
      have hd' : GenPosN (d : Fin (2 * k + 5) → ℂ) := hd
      obtain ⟨Y, hY, hi⟩ := hodd k d hd'
      refine ⟨Y, ?_⟩
      rw [chainS_odd]
      exact ⟨hY, fun i => ⟨_, P k _ (hd'.comp_succAbove i), hi i⟩⟩
  · exact fun c hc => ⟨_, P m c hc⟩

namespace Counter6S

theorem w0123 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩] {q}) : q = ⟨4, -4⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s01, Counter6.s02, Counter6.s03, Counter6.s12, Counter6.s13, Counter6.s23] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (119/5400) * h1 + (-17/675) * h2 + (17/5400) * h3
  · linear_combination (-17/5400) * h1 + (17/2700) * h2 + (-17/5400) * h3

theorem w0124 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨0, -4⟩] {q}) : q = ⟨24, -4⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s01, Counter6.s02, Counter6.s04, Counter6.s12, Counter6.s14, Counter6.s24] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (1369/78400) * h1 + (-8177/192000) * h2 + (481/72000) * h3
  · linear_combination (1369/1411200) * h1 + (-8177/1152000) * h2 + (-481/432000) * h3

theorem w0125 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨4, 0⟩] {q}) : q = ⟨4, 6⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s01, Counter6.s02, Counter6.s05, Counter6.s12, Counter6.s15, Counter6.s25] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (1183/28800) * h1 + (-8177/1152000) * h2 + (481/432000) * h3
  · linear_combination (-507/6400) * h1 + (8177/768000) * h2 + (481/288000) * h3

theorem w0134 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩] {q}) : q = ⟨-6, -4⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s01, Counter6.s03, Counter6.s04, Counter6.s13, Counter6.s14, Counter6.s34] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (8177/768000) * h1 + (-507/6400) * h2 + (-481/288000) * h3
  · linear_combination (-8177/1152000) * h1 + (1183/28800) * h2 + (-481/432000) * h3

theorem w0135 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨4, 0⟩] {q}) : q = ⟨4, -24⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s01, Counter6.s03, Counter6.s05, Counter6.s13, Counter6.s15, Counter6.s35] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-8177/1152000) * h1 + (1369/1411200) * h2 + (481/432000) * h3
  · linear_combination (-8177/192000) * h1 + (1369/78400) * h2 + (-481/72000) * h3

theorem w0145 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨6, -3⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ⟨-16, 16⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s01, Counter6.s04, Counter6.s05, Counter6.s14, Counter6.s15, Counter6.s45] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-5291/288000) * h1 + (3367/288000) * h2 + (-481/54000) * h3
  · linear_combination (481/36000) * h1 + (-481/72000) * h2 + (481/54000) * h3

theorem w0234 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩] {q}) : q = ⟨-8/3, -4⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s02, Counter6.s03, Counter6.s04, Counter6.s23, Counter6.s24, Counter6.s34] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (481/72000) * h1 + (-1859/43200) * h2 + (8177/1728000) * h3
  · linear_combination (481/48000) * h1 + (-1183/28800) * h2 + (-8177/1152000) * h3

theorem w0235 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩] {q}) : q = ⟨4, -2/3⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s02, Counter6.s03, Counter6.s05, Counter6.s23, Counter6.s25, Counter6.s35] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-481/48000) * h1 + (-1369/1411200) * h2 + (-8177/1152000) * h3
  · linear_combination (481/288000) * h1 + (23273/8467200) * h2 + (-8177/6912000) * h3

theorem w0245 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨1, 2⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ⟨32/3, 8/3⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s02, Counter6.s04, Counter6.s05, Counter6.s24, Counter6.s25, Counter6.s45] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-481/48000) * h1 + (-481/144000) * h2 + (-8177/576000) * h3
  · linear_combination (-5291/384000) * h1 + (481/1152000) * h2 + (-8177/576000) * h3

theorem w0345 {q : ℂ} (h : Chain 4 ![⟨3, -6⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ⟨-16/3, -16/3⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s03, Counter6.s04, Counter6.s05, Counter6.s34, Counter6.s35, Counter6.s45] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-6253/480000) * h1 + (5291/1440000) * h2 + (-1369/126000) * h3
  · linear_combination (-481/120000) * h1 + (481/180000) * h2 + (-1369/882000) * h3

theorem w1234 {q : ℂ} (h : Chain 4 ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩] {q}) : q = ⟨2/3, -4⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s12, Counter6.s13, Counter6.s14, Counter6.s23, Counter6.s24, Counter6.s34] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-481/288000) * h1 + (-8177/6912000) * h2 + (23273/8467200) * h3
  · linear_combination (481/48000) * h1 + (-8177/1152000) * h2 + (-1369/1411200) * h3

theorem w1235 {q : ℂ} (h : Chain 4 ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩] {q}) : q = ⟨4, 8/3⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s12, Counter6.s13, Counter6.s15, Counter6.s23, Counter6.s25, Counter6.s35] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-481/48000) * h1 + (-8177/1152000) * h2 + (-1183/28800) * h3
  · linear_combination (-481/72000) * h1 + (8177/1728000) * h2 + (-1859/43200) * h3

theorem w1245 {q : ℂ} (h : Chain 4 ![⟨6, -3⟩, ⟨1, 2⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ⟨16/3, 16/3⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s12, Counter6.s14, Counter6.s15, Counter6.s24, Counter6.s25, Counter6.s45] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (481/480000) * h1 + (-3367/1440000) * h2 + (-169/18000) * h3
  · linear_combination (-481/60000) * h1 + (-481/360000) * h2 + (-1183/18000) * h3

theorem w1345 {q : ℂ} (h : Chain 4 ![⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ⟨-8/3, -32/3⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s13, Counter6.s14, Counter6.s15, Counter6.s34, Counter6.s35, Counter6.s45] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-481/96000) * h1 + (481/288000) * h2 + (-8177/576000) * h3
  · linear_combination (-3367/384000) * h1 + (6253/1152000) * h2 + (-8177/576000) * h3

theorem w2345 {q : ℂ} (h : Chain 4 ![⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ⟨16/9, -16/9⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := chain4_cD h
  simp only [Counter6.s23, Counter6.s24, Counter6.s25, Counter6.s34, Counter6.s35, Counter6.s45] at h1 h2 h3
  simp only [cD, det4, det3] at h1 h2 h3
  apply Complex.ext
  · linear_combination (-481/864000) * h1 + (6253/864000) * h2 + (-481/54000) * h3
  · linear_combination (-481/108000) * h1 + (-481/216000) * h2 + (481/54000) * h3

theorem e0 : Counter6.cx ∘ Fin.succAbove 0 = ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩] := by
  funext k; fin_cases k <;> rfl

/-- The level-5 object of the circles other than circle 0: the line through `⟨16/9, -16/9⟩` with
direction `⟨-40/9, -80/9⟩`, together with `∞`. -/
theorem line0 : ChainS 5 (Counter6.cx ∘ Fin.succAbove 0) (lineS ⟨16/9, -16/9⟩ ⟨-40/9, -80/9⟩) := by
  have hg := Counter6.cx_genPosN.comp_succAbove 0
  rw [e0] at hg ⊢
  have h5 := hg.pos5
  refine chain5S_of (Or.inr ⟨_, _, by intro h0; have := congrArg Complex.re h0; norm_num at this, rfl⟩) fun j => ?_
  fin_cases j
  · refine ⟨((⟨16/9, -16/9⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 0) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_bcde fun q hq => w2345 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-8/3, -32/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 1) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_acde fun q hq => w1345 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨16/3, 16/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -4/5) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨6, -3⟩, ⟨1, 2⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_abde fun q hq => w1245 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, 8/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -1/2) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩]) h5.pos4_abce fun q hq => w1235 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨2/3, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 1/4) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩]) h5.pos4_abcd fun q hq => w1234 hq using 2
    funext k; fin_cases k <;> rfl

theorem e1 : Counter6.cx ∘ Fin.succAbove 1 = ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩] := by
  funext k; fin_cases k <;> rfl

/-- The level-5 object of the circles other than circle 1: the line through `⟨16/9, -16/9⟩` with
direction `⟨-64/9, -32/9⟩`, together with `∞`. -/
theorem line1 : ChainS 5 (Counter6.cx ∘ Fin.succAbove 1) (lineS ⟨16/9, -16/9⟩ ⟨-64/9, -32/9⟩) := by
  have hg := Counter6.cx_genPosN.comp_succAbove 1
  rw [e1] at hg ⊢
  have h5 := hg.pos5
  refine chain5S_of (Or.inr ⟨_, _, by intro h0; have := congrArg Complex.re h0; norm_num at this, rfl⟩) fun j => ?_
  fin_cases j
  · refine ⟨((⟨16/9, -16/9⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 0) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_bcde fun q hq => w2345 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-16/3, -16/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 1) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_acde fun q hq => w0345 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨32/3, 8/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -5/4) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨1, 2⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_abde fun q hq => w0245 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, -2/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -5/16) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩]) h5.pos4_abce fun q hq => w0235 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-8/3, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 5/8) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩]) h5.pos4_abcd fun q hq => w0234 hq using 2
    funext k; fin_cases k <;> rfl

theorem e2 : Counter6.cx ∘ Fin.succAbove 2 = ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩] := by
  funext k; fin_cases k <;> rfl

/-- The level-5 object of the circles other than circle 2: the line through `⟨-8/3, -32/3⟩` with
direction `⟨-8/3, 16/3⟩`, together with `∞`. -/
theorem line2 : ChainS 5 (Counter6.cx ∘ Fin.succAbove 2) (lineS ⟨-8/3, -32/3⟩ ⟨-8/3, 16/3⟩) := by
  have hg := Counter6.cx_genPosN.comp_succAbove 2
  rw [e2] at hg ⊢
  have h5 := hg.pos5
  refine chain5S_of (Or.inr ⟨_, _, by intro h0; have := congrArg Complex.re h0; norm_num at this, rfl⟩) fun j => ?_
  fin_cases j
  · refine ⟨((⟨-8/3, -32/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 0) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_bcde fun q hq => w1345 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-16/3, -16/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 1) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_acde fun q hq => w0345 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-16, 16⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 5) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_abde fun q hq => w0145 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, -24⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -5/2) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨4, 0⟩]) h5.pos4_abce fun q hq => w0135 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-6, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 5/4) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩]) h5.pos4_abcd fun q hq => w0134 hq using 2
    funext k; fin_cases k <;> rfl

theorem e3 : Counter6.cx ∘ Fin.succAbove 3 = ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨0, -4⟩, ⟨4, 0⟩] := by
  funext k; fin_cases k <;> rfl

/-- The level-5 object of the circles other than circle 3: the line through `⟨16/3, 16/3⟩` with
direction `⟨16/3, -8/3⟩`, together with `∞`. -/
theorem line3 : ChainS 5 (Counter6.cx ∘ Fin.succAbove 3) (lineS ⟨16/3, 16/3⟩ ⟨16/3, -8/3⟩) := by
  have hg := Counter6.cx_genPosN.comp_succAbove 3
  rw [e3] at hg ⊢
  have h5 := hg.pos5
  refine chain5S_of (Or.inr ⟨_, _, by intro h0; have := congrArg Complex.re h0; norm_num at this, rfl⟩) fun j => ?_
  fin_cases j
  · refine ⟨((⟨16/3, 16/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 0) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨6, -3⟩, ⟨1, 2⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_bcde fun q hq => w1245 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨32/3, 8/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 1) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨1, 2⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_acde fun q hq => w0245 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-16, 16⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -4) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨0, -4⟩, ⟨4, 0⟩]) h5.pos4_abde fun q hq => w0145 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, 6⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -1/4) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨4, 0⟩]) h5.pos4_abce fun q hq => w0125 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨24, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 7/2) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨0, -4⟩]) h5.pos4_abcd fun q hq => w0124 hq using 2
    funext k; fin_cases k <;> rfl

theorem e4 : Counter6.cx ∘ Fin.succAbove 4 = ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩] := by
  funext k; fin_cases k <;> rfl

/-- The level-5 object of the circles other than circle 4: the line through `⟨4, 8/3⟩` with
direction `⟨0, -10/3⟩`, together with `∞`. -/
theorem line4 : ChainS 5 (Counter6.cx ∘ Fin.succAbove 4) (lineS ⟨4, 8/3⟩ ⟨0, -10/3⟩) := by
  have hg := Counter6.cx_genPosN.comp_succAbove 4
  rw [e4] at hg ⊢
  have h5 := hg.pos5
  refine chain5S_of (Or.inr ⟨_, _, by intro h0; have := congrArg Complex.im h0; norm_num at this, rfl⟩) fun j => ?_
  fin_cases j
  · refine ⟨((⟨4, 8/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 0) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩]) h5.pos4_bcde fun q hq => w1235 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, -2/3⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 1) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩]) h5.pos4_acde fun q hq => w0235 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, -24⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 8) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨4, 0⟩]) h5.pos4_abde fun q hq => w0135 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, 6⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -1) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨4, 0⟩]) h5.pos4_abce fun q hq => w0125 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 2) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩]) h5.pos4_abcd fun q hq => w0123 hq using 2
    funext k; fin_cases k <;> rfl

theorem e5 : Counter6.cx ∘ Fin.succAbove 5 = ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩] := by
  funext k; fin_cases k <;> rfl

/-- The level-5 object of the circles other than circle 5: the line through `⟨2/3, -4⟩` with
direction `⟨-10/3, 0⟩`, together with `∞`. -/
theorem line5 : ChainS 5 (Counter6.cx ∘ Fin.succAbove 5) (lineS ⟨2/3, -4⟩ ⟨-10/3, 0⟩) := by
  have hg := Counter6.cx_genPosN.comp_succAbove 5
  rw [e5] at hg ⊢
  have h5 := hg.pos5
  refine chain5S_of (Or.inr ⟨_, _, by intro h0; have := congrArg Complex.re h0; norm_num at this, rfl⟩) fun j => ?_
  fin_cases j
  · refine ⟨((⟨2/3, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 0) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩]) h5.pos4_bcde fun q hq => w1234 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-8/3, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 1) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩]) h5.pos4_acde fun q hq => w0234 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨-6, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := 2) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩]) h5.pos4_abde fun q hq => w0134 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨24, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -7) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨0, -4⟩]) h5.pos4_abce fun q hq => w0124 hq using 2
    funext k; fin_cases k <;> rfl
  · refine ⟨((⟨4, -4⟩ : ℂ) : OnePoint ℂ), ?_, mem_lineS (t := -1) (by apply Complex.ext <;> norm_num)⟩
    convert chain4S_of_eq (d := ![⟨3, -6⟩, ⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩]) h5.pos4_abcd fun q hq => w0123 hq using 2
    funext k; fin_cases k <;> rfl

/-- **Headline.** On the Riemann sphere the six circles `Counter6.cx`, which have no level-6
Clifford object in the finite plane (`Counter6.not_chain6`), have the level-6 Clifford point `∞`. -/
theorem chainS_six : ChainS 6 Counter6.cx {∞} := by
  refine chain6S_of fun i => ?_
  fin_cases i
  · exact ⟨_, line0, Or.inl rfl⟩
  · exact ⟨_, line1, Or.inl rfl⟩
  · exact ⟨_, line2, Or.inl rfl⟩
  · exact ⟨_, line3, Or.inl rfl⟩
  · exact ⟨_, line4, Or.inl rfl⟩
  · exact ⟨_, line5, Or.inl rfl⟩

theorem v0134 {q : OnePoint ℂ} (h : ChainS 4 ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩] {q}) : q = ((⟨-6, -4⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s13, Counter6.s14, Counter6.s34, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w0134 (chain4_of_chainS h)]

theorem v0135 {q : OnePoint ℂ} (h : ChainS 4 ![⟨3, -6⟩, ⟨6, -3⟩, ⟨-2, -1⟩, ⟨4, 0⟩] {q}) : q = ((⟨4, -24⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s13, Counter6.s15, Counter6.s35, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w0135 (chain4_of_chainS h)]

theorem v0234 {q : OnePoint ℂ} (h : ChainS 4 ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩] {q}) : q = ((⟨-8/3, -4⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s23, Counter6.s24, Counter6.s34, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w0234 (chain4_of_chainS h)]

theorem v0235 {q : OnePoint ℂ} (h : ChainS 4 ![⟨3, -6⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩] {q}) : q = ((⟨4, -2/3⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s23, Counter6.s25, Counter6.s35, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w0235 (chain4_of_chainS h)]

theorem v1234 {q : OnePoint ℂ} (h : ChainS 4 ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩] {q}) : q = ((⟨2/3, -4⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s23, Counter6.s24, Counter6.s34, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w1234 (chain4_of_chainS h)]

theorem v1235 {q : OnePoint ℂ} (h : ChainS 4 ![⟨6, -3⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨4, 0⟩] {q}) : q = ((⟨4, 8/3⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s23, Counter6.s25, Counter6.s35, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w1235 (chain4_of_chainS h)]

theorem v1245 {q : OnePoint ℂ} (h : ChainS 4 ![⟨6, -3⟩, ⟨1, 2⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ((⟨16/3, 16/3⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s24, Counter6.s25, Counter6.s45, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w1245 (chain4_of_chainS h)]

theorem v1345 {q : OnePoint ℂ} (h : ChainS 4 ![⟨6, -3⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ((⟨-8/3, -32/3⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s34, Counter6.s35, Counter6.s45, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w1345 (chain4_of_chainS h)]

theorem v2345 {q : OnePoint ℂ} (h : ChainS 4 ![⟨1, 2⟩, ⟨-2, -1⟩, ⟨0, -4⟩, ⟨4, 0⟩] {q}) : q = ((⟨16/9, -16/9⟩ : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec with
  | infty =>
    have h0 := chain4S_infty h
    simp only [Counter6.s34, Counter6.s35, Counter6.s45, colD, det3] at h0
    norm_num at h0
  | coe q => rw [w2345 (chain4_of_chainS h)]

/-- `{∞}` is the only level-6 object of `Counter6.cx` on the sphere. -/
theorem chainS_six_unique {X : Set (OnePoint ℂ)} (h : ChainS 6 Counter6.cx X) : X = {∞} := by
  obtain ⟨p, rfl, h⟩ := (h : ∃ p, X = {p} ∧
    ∀ i : Fin 6, ∃ Y, ChainS 5 (Counter6.cx ∘ i.succAbove) Y ∧ p ∈ Y)
  induction p using OnePoint.rec with
  | infty => rfl
  | coe p =>
  exfalso
  obtain ⟨Y4, hY4, p4⟩ := h 4
  rw [e4] at hY4
  obtain ⟨g4, a4, b4, c4⟩ := chain5S_mem hY4
  obtain ⟨r4a, hr4a, m4a⟩ := a4
  rw [v1235 hr4a] at m4a
  obtain ⟨r4b, hr4b, m4b⟩ := b4
  rw [v0235 hr4b] at m4b
  obtain ⟨r4c, hr4c, m4c⟩ := c4
  rw [v0135 hr4c] at m4c
  have l4 := cD_eq_zeroS g4 m4a m4b m4c p4
  simp only [cD, det4, det3] at l4
  obtain ⟨Y5, hY5, p5⟩ := h 5
  rw [e5] at hY5
  obtain ⟨g5, a5, b5, c5⟩ := chain5S_mem hY5
  obtain ⟨r5a, hr5a, m5a⟩ := a5
  rw [v1234 hr5a] at m5a
  obtain ⟨r5b, hr5b, m5b⟩ := b5
  rw [v0234 hr5b] at m5b
  obtain ⟨r5c, hr5c, m5c⟩ := c5
  rw [v0134 hr5c] at m5c
  have l5 := cD_eq_zeroS g5 m5a m5b m5c p5
  simp only [cD, det4, det3] at l5
  obtain ⟨Y0, hY0, p0⟩ := h 0
  rw [e0] at hY0
  obtain ⟨g0, a0, b0, c0⟩ := chain5S_mem hY0
  obtain ⟨r0a, hr0a, m0a⟩ := a0
  rw [v2345 hr0a] at m0a
  obtain ⟨r0b, hr0b, m0b⟩ := b0
  rw [v1345 hr0b] at m0b
  obtain ⟨r0c, hr0c, m0c⟩ := c0
  rw [v1245 hr0c] at m0c
  have l0 := cD_eq_zeroS g0 m0a m0b m0c p0
  simp only [cD, det4, det3] at l0
  have : (1 : ℝ) = 0 := by
    linear_combination (-81/560000) * l4 + (-81/40000) * l5 + (243/1024000) * l0
  norm_num at this

/-- The corrected predicate holds where the finite one fails: `ChainS 6 cx X ↔ X = {∞}`. -/
theorem chainS_six_iff (X : Set (OnePoint ℂ)) : ChainS 6 Counter6.cx X ↔ X = {∞} :=
  ⟨chainS_six_unique, fun h => h ▸ chainS_six⟩

theorem cliffordChainS_six_cx : ∃ X, ChainS 6 Counter6.cx X := ⟨_, chainS_six⟩


end Counter6S

end Clifford
