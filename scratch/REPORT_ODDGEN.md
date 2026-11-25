# REPORT_ODDGEN — Paper L / J19

**Status: both targets done, in full generality. No `sorry`.** `hodd_one_P0_line` is proved for every
seven-centre family with `GenPosN`, `P₀ = 0` and the seven child `P₃ ≠ 0` hypotheses, exactly as stated in the brief.

- File: `~/paperL_jack/scratch/ChainOddGen.lean` (copy in this dir), 3692 lines, sha256
  `d2dafdb3408675cb832d52befa2669caedcd7d4d3493f3e88633a5d161c8fc7a`.
- `head -n 3343 scratch/ChainOddGen.lean | cmp - scratch/ChainOddOne.lean && echo PREFIX_OK` → `PREFIX_OK`.
- Full-file compile `lake env lean scratch/ChainOddGen.lean`: rc 0, 0 errors, 0 `sorry`. Wall time **55.45 s**
  (the prefix alone takes 48.4 s, so the new section costs about 7 s).
- New section (lines 3344–3692): no `sorry`/`admit`/`native_decide`/`axiom`/`opaque`. Nothing outside `scratch/` was changed.
- Checkpoints: 15:57 EST (prefix only), 16:38 EST (Target A), 16:47 EST (final). All compiled.

## Target A — the row relation for seven general centres

- `g7 x y w` is the `KP 6` row form. `u7v xi yi w` is `symB.py`'s `u`. `M7g x y a b` is the 7×7 matrix
  `[a | −xy³ | x²y² | −x³y | xy² | −x²y | b]`.
- `rowRel7_scalar` is `symB.py`'s identity, proved by `ring`. **Sign correction:** the identity is
  `Σ cols·u − (yi·x − xi·y)·g = yi·x³·hz` **+** `xi·y³·hZ`. The brief wrote `−`. `symB.py` actually prints
  `hZ coef xi*y**3`, i.e. `+`, and Lean agrees.
- `M7g_mulVec` is the same identity in matrix form, `(M7g … *ᵥ u7v) k`, with `a = y⁴ − Z y³` and `b = z x³ − x⁴`.
- `det_M7_expand` is the bilinear expansion `det = E₀ + z·D + Z·G + zZ·F`.
  - `det_M7_D`: `D = crossVec (KP 7) 4 = Q₀(v)`.
  - `det_M7_F`: `F = sign σ · crossVec (KP 7) 0 = ±P₀(v)`.
- `child_det_M7`: at each child level point (`z w₃ + w₆ = 0`, `z̄ w₀ − w₄ = 0`), `u7v` is a nonzero kernel
  vector. The row of the removed centre vanishes by the identity, and the other rows by `KP6_row`. So `det M7(z, z̄) = 0`.
- `child_line_P0`: with `P₀ = 0`, every child level point satisfies the real-linear equation
  `E₀ + Q₀(v)·z + G·z̄ = 0`. This is the seven-centre analogue of the five-centre `k0 − z k1 − z̄ k2`.
- `collinear_of_reallin`: a family of points satisfying `l z + m z̄ + n = 0` with `l ≠ 0` lies on one line `p + t u`.

## Target B — `hodd_one_P0_line`

The proof splits on `Q₀(v) = crossVec (KP 7) 4`:
- **`Q₀ ≠ 0`:** `child_line_P0` plus `collinear_of_reallin` give a line `lineS p u` through all seven points.
- **`Q₀ = 0`:** `Q3_zero_of_P0_Q0` uses J15's odd Plücker relation `|Q₀|² = |Q₃|²` at `P₀ = 0` to get `Q₃ = 0`.
  The parent minor without its last column is then singular, so it has a nonzero kernel vector `V`.
  `child_mulVec_of_parent` (via `subRowsOdd_entry`) shows `V` is in every child kernel, and
  `levelPointN_six_of_ker` then gives all seven child level points `= −V₆/V₃`.
  The seven points coincide; they lie on `lineS p 1`.

The `Q₀ = 0` branch is not empty: high-precision numerics (40 digits) found families with `P₀ = Q₀ = 0`, and
there the seven child points agree to about 1e-13. So a real line really is needed only when `Q₀ ≠ 0`.

`d7_children_gcircleS'` re-derives J17's instance as `hodd_one_P0_line d7 d7_genPosN d7_P0 d7_children_P3`.

## Axioms
```
'Clifford.MorleyKernel.rowRel7_scalar' depends on axioms: [propext, Quot.sound]
'Clifford.MorleyKernel.M7g_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.det_M7g_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.det_M7g_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.det_M7_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.det_M7_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.det_M7_F' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.child_det_M7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.child_line_P0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.collinear_of_reallin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.child_mulVec_of_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.levelPointN_six_of_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.Q3_zero_of_P0_Q0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.children_eq_of_P0_Q0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.hodd_one_P0_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.MorleyKernel.d7_children_gcircleS'' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`rowRel7_scalar` uses `[propext, Quot.sound]`, a subset of the allowed set. Every other new theorem uses exactly `[propext, Classical.choice, Quot.sound]`.

## Final `#check` output (verbatim)
```
@Clifford.MorleyKernel.rowRel7_scalar : ∀ {R : Type u_1} [inst : CommRing R] (x y xi yi z Z : R) (w : Fin 7 → R),
  (y ^ 4 - Z * y ^ 3) * (-xi * w 0) + -x * y ^ 3 * (-yi * w 0 - xi * w 1) + x ^ 2 * y ^ 2 * (-yi * w 1 - xi * w 2) +
              -x ^ 3 * y * (-yi * w 2 - xi * w 3) +
            x * y ^ 2 * (-yi * w 4 - xi * w 5) +
          -x ^ 2 * y * (-yi * w 5 - xi * w 6) +
        (z * x ^ 3 - x ^ 4) * (yi * w 3) -
      (yi * x - xi * y) * Clifford.MorleyKernel.g7 x y w =
    yi * x ^ 3 * (z * w 3 + w 6) + xi * y ^ 3 * (Z * w 0 - w 4)
@Clifford.MorleyKernel.M7g_mulVec : ∀ {R : Type u_1} [inst : CommRing R] (x y : Fin 7 → R) (xi yi z Z : R)
  (w : Fin 7 → R) (k : Fin 7),
  (Clifford.MorleyKernel.M7g x y (fun k => y k ^ 4 - Z * y k ^ 3) fun k => z * x k ^ 3 - x k ^ 4).mulVec
      (Clifford.MorleyKernel.u7v xi yi w) k =
    (yi * x k - xi * y k) * Clifford.MorleyKernel.g7 (x k) (y k) w + yi * x k ^ 3 * (z * w 3 + w 6) +
      xi * y k ^ 3 * (Z * w 0 - w 4)
@Clifford.MorleyKernel.det_M7_expand : ∀ {R : Type u_1} [inst : CommRing R] (x y : Fin 7 → R) (z Z : R),
  (Clifford.MorleyKernel.M7g x y (fun k => y k ^ 4 - Z * y k ^ 3) fun k => z * x k ^ 3 - x k ^ 4).det =
    (Clifford.MorleyKernel.M7g x y (fun k => y k ^ 4) fun k => -x k ^ 4).det +
          z * (Clifford.MorleyKernel.M7g x y (fun k => y k ^ 4) fun k => x k ^ 3).det +
        Z * (Clifford.MorleyKernel.M7g x y (fun k => -y k ^ 3) fun k => -x k ^ 4).det +
      z * Z * (Clifford.MorleyKernel.M7g x y (fun k => -y k ^ 3) fun k => x k ^ 3).det
@Clifford.MorleyKernel.det_M7_D : ∀ {R : Type u_1} [inst : CommRing R] (x y : Fin 7 → R),
  (Clifford.MorleyKernel.M7g x y (fun k => y k ^ 4) fun k => x k ^ 3).det =
    Clifford.MorleyKernel.crossVec (Clifford.MorleyKernel.KP 7 x y) 4
@Clifford.MorleyKernel.det_M7_F : ∀ {R : Type u_1} [inst : CommRing R] (x y : Fin 7 → R),
  (Clifford.MorleyKernel.M7g x y (fun k => -y k ^ 3) fun k => x k ^ 3).det =
    ↑↑(Equiv.Perm.sign Clifford.MorleyKernel.sig7) * Clifford.MorleyKernel.crossVec (Clifford.MorleyKernel.KP 7 x y) 0
Clifford.MorleyKernel.child_det_M7 : ∀ (c : Fin 7 → ℂ),
  (∀ (j : Fin 7), c j ≠ 0) →
    ∀ (i : Fin 7),
      Clifford.MorleyKernel.crossVec
            (Clifford.MorleyKernel.KP 6 (c ∘ i.succAbove) fun r => (starRingEnd ℂ) ((c ∘ i.succAbove) r)) ⟨3, ⋯⟩ ≠
          0 →
        have z :=
          Clifford.MorleyKernel.levelPointN 6
            (Clifford.MorleyKernel.crossVec
              (Clifford.MorleyKernel.KP 6 (c ∘ i.succAbove) fun r => (starRingEnd ℂ) ((c ∘ i.succAbove) r)));
        (Clifford.MorleyKernel.M7g c (fun k => (starRingEnd ℂ) (c k))
              (fun k => (starRingEnd ℂ) (c k) ^ 4 - (starRingEnd ℂ) z * (starRingEnd ℂ) (c k) ^ 3) fun k =>
              z * c k ^ 3 - c k ^ 4).det =
          0
Clifford.MorleyKernel.child_line_P0 : ∀ (c : Fin 7 → ℂ),
  (∀ (j : Fin 7), c j ≠ 0) →
    Clifford.MorleyKernel.crossVec (Clifford.MorleyKernel.KP 7 c fun j => (starRingEnd ℂ) (c j)) 0 = 0 →
      ∀ (i : Fin 7),
        Clifford.MorleyKernel.crossVec
              (Clifford.MorleyKernel.KP 6 (c ∘ i.succAbove) fun r => (starRingEnd ℂ) ((c ∘ i.succAbove) r)) ⟨3, ⋯⟩ ≠
            0 →
          have z :=
            Clifford.MorleyKernel.levelPointN 6
              (Clifford.MorleyKernel.crossVec
                (Clifford.MorleyKernel.KP 6 (c ∘ i.succAbove) fun r => (starRingEnd ℂ) ((c ∘ i.succAbove) r)));
          (Clifford.MorleyKernel.M7g c (fun k => (starRingEnd ℂ) (c k)) (fun k => (starRingEnd ℂ) (c k) ^ 4) fun k =>
                    -c k ^ 4).det +
                Clifford.MorleyKernel.crossVec (Clifford.MorleyKernel.KP 7 c fun j => (starRingEnd ℂ) (c j)) 4 * z +
              (Clifford.MorleyKernel.M7g c (fun k => (starRingEnd ℂ) (c k)) (fun k => -(starRingEnd ℂ) (c k) ^ 3)
                    fun k => -c k ^ 4).det *
                (starRingEnd ℂ) z =
            0
@Clifford.MorleyKernel.collinear_of_reallin : ∀ {ι : Type u_1} (z : ι → ℂ) (i0 : ι) (l m n : ℂ),
  l ≠ 0 → (∀ (i : ι), l * z i + m * (starRingEnd ℂ) (z i) + n = 0) → ∃ p u, u ≠ 0 ∧ ∀ (i : ι), ∃ t, z i = p + ↑t * u
Clifford.MorleyKernel.children_eq_of_P0_Q0 : ∀ (d : Fin 7 → ℂ),
  (∀ (j : Fin 7), d j ≠ 0) →
    Clifford.MorleyKernel.crossVec (Clifford.MorleyKernel.KP 7 d fun j => (starRingEnd ℂ) (d j)) 0 = 0 →
      Clifford.MorleyKernel.crossVec (Clifford.MorleyKernel.KP 7 d fun j => (starRingEnd ℂ) (d j)) 4 = 0 →
        (∀ (i : Fin 7),
            Clifford.MorleyKernel.crossVec
                (Clifford.MorleyKernel.KP 6 (d ∘ i.succAbove) fun r => (starRingEnd ℂ) ((d ∘ i.succAbove) r)) ⟨3, ⋯⟩ ≠
              0) →
          ∃ p,
            ∀ (i : Fin 7),
              Clifford.MorleyKernel.levelPointN 6
                  (Clifford.MorleyKernel.crossVec
                    (Clifford.MorleyKernel.KP 6 (d ∘ i.succAbove) fun r => (starRingEnd ℂ) ((d ∘ i.succAbove) r))) =
                p
Clifford.MorleyKernel.hodd_one_P0_line : ∀ (d : Fin 7 → ℂ),
  Clifford.GenPosN d →
    Clifford.MorleyKernel.crossVec (Clifford.MorleyKernel.KP 7 d fun j => (starRingEnd ℂ) (d j)) 0 = 0 →
      (∀ (i : Fin 7),
          Clifford.MorleyKernel.crossVec
              (Clifford.MorleyKernel.KP 6 (d ∘ i.succAbove) fun r => (starRingEnd ℂ) ((d ∘ i.succAbove) r)) ⟨3, ⋯⟩ ≠
            0) →
        ∃ Y,
          Clifford.IsGCircleS Y ∧
            ∀ (i : Fin 7),
              ↑(Clifford.MorleyKernel.levelPointN 6
                    (Clifford.MorleyKernel.crossVec
                      (Clifford.MorleyKernel.KP 6 (d ∘ i.succAbove) fun r => (starRingEnd ℂ) ((d ∘ i.succAbove) r)))) ∈
                Y
Clifford.MorleyKernel.d7_children_gcircleS' : ∃ Y,
  Clifford.IsGCircleS Y ∧
    ∀ (i : Fin 7),
      ↑(Clifford.MorleyKernel.levelPointN 6
            (Clifford.MorleyKernel.crossVec
              (Clifford.MorleyKernel.KP 6 (Clifford.MorleyKernel.d7 ∘ i.succAbove) fun r =>
                (starRingEnd ℂ) ((Clifford.MorleyKernel.d7 ∘ i.succAbove) r)))) ∈
        Y
wall 55.45 s
```
