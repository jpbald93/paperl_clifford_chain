# PROGRESS — Clifford circle theorems

## 2026-10-11
- Setup: M = 0 in ℂ; circle i through M with centre cᵢ is `z z̄ = c̄ᵢ z + cᵢ z̄` (`OnCircleM`,
  equivalent to `x²+y² = 2(px+qy)` by `onCircleM_iff`). Second intersection
  `second c d = (c̄d − c d̄)/(c̄ − d̄)`; `second_eq_coords` proves it equals the brief's real formula.
- Algebra is done once over a `CommRing` with independent variables xᵢ (centres) and yᵢ
  (conjugates), then specialised to yᵢ = conj xᵢ.
- (A) `clifford_one`: Miquel point `miquel = mN/mD` (ratio of 4×4 determinants). Certificates
  `certA₁/certA₂` were found with sympy (exact division, remainder 0) and are checked by `ring`.
  `mD ≠ 0` follows from general position via the resultant identity `resD_id` (eliminating x₄
  from mD and its conjugate leaves a product of non-degeneracy factors).
- (B) `clifford_two`: the Clifford circle is `kK` (a 5×5 determinant). Instead of a 120-term
  cofactor, the proof uses the Desnanot–Jacobi identity (`det5_mul_det3`) for P_{1234}; the other
  four points follow by row permutations of the same determinant (`kK_p*`), i.e. the symmetric
  pattern.
- An extra non-degeneracy hypothesis `CliffordNondeg` (the z z̄ coefficient k3 ≠ 0) is required.
  Numerically, the centres 1+0.3i, −0.4+1.1i, −1.2−0.5i, 0.6−1.3i, −0.333484+0.9i are in general
  position, yet k3 = 0 there and the five points are collinear (collinearity residual 1e-13):
  a line, not a proper circle.
- Gate: PASS (7 declarations, standard axioms only). Tamper: ALL TAMPERING TESTS REJECTED
  (including falsehyp, which drops `hk : CliffordNondeg`).

## 2026-10-11 (later) — hypothesis-free Clifford II and the chain predicate
- New file `Clifford/Clean.lean` (imported from `Clifford.lean`); `Basic.lean` unchanged.
- `clifford_two_clean (h : GenPos5 a b c d e) : Cospherical {P_S} ∨ Collinear ℝ {P_S}` — PROVED,
  with no hypothesis beyond `GenPos5`. Split of the Clifford equation
  `k0 − z k1 − z̄ k2 + z z̄ k3 = 0` (`clifford_points_on`), where `k2 = conj k1` and `k3` is real:
  * `k3 ≠ 0`: circle, i.e. the old `clifford_two`;
  * `k3 = 0`, `k1 ≠ 0`: the equation is `k0 = 2 Re(z k1)`, a real line (`mem_line_of`,
    `collinear_of_line`);
  * `k3 = k1 = 0` (hence `k2 = 0` and `k0 = 0`): `kK ≡ 0` in independent `z, Z`. Desnanot–Jacobi
    (`kK_dj`) evaluated at `Z = conj P₁₂₃₄ − 1` forces `P₁₂₃₅ = P₁₂₃₄`, and by symmetry all five
    points coincide (`miquel_all_eq`), so the set is a single point, which is trivially cospherical.
    No extra hypothesis was needed.
- Numeric sanity check of the line case (mpmath, 40 digits): centres 1+0.3i, −0.4+1.1i, −1.2−0.5i,
  0.6−1.3i, e = −0.33348449997131941523…+0.9i give k3 ≈ 2·10⁻³⁹. The five P_S are distinct
  (0.1408−0.0694i, −0.0278−0.1359i, 2.0437+0.6809i, 0.1242−0.0759i, −2.2724−1.0208i) with
  collinearity residuals ≤ 1e-40. So the `Collinear` disjunct really does occur.
- Stretch: `Chain : (n : ℕ) → (Fin n → ℂ) → Set ℂ → Prop` (levels 0, 1, 2 explicit: M, the circle,
  the second intersection; for n ≥ 3, odd n gives a generalized circle `IsGCircle` (circle or line)
  through one level-(n−1) point per omitted circle, even n gives a point `{p}` on one
  level-(n−1) object per omitted circle; omission via `Fin.succAbove`).
  `CliffordChain n := ∀ c, GenPosN c → ∃ X, Chain n c X`. Base cases `cliffordChain_four`
  (from `clifford_one`) and `cliffordChain_five` (from `clifford_two_clean`) are PROVED.
  The general induction was not attempted. Caveat: `Chain` asks only that *some* level-(n−1)
  object of each subfamily pass through the new point; it does not require that object to be
  unique.
- Tamper: new test `cleanand` (replace `∨` with `∧` in `clifford_two_clean`) must fail to build.
