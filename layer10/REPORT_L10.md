# Layer 10: definition bridges (Paper L, jack)

New file: `Clifford/BridgeL10.lean`, imported from `Clifford.lean` with one added line
(`import Clifford.BridgeL10`). It imports `Clifford.Basic`, `.General`, `.Bridge`, `.Clean`,
`.Mobius` and `.MorleyKernel`. Mathlib comes in through `Clifford.Basic`, which does `import Mathlib`.
The file contains 19 theorems, all in `namespace Clifford`, each with a docstring. None of them is
in `gate.sh` REQUIRED, which still lists 36.

## Bridge table

| notion | mathlib counterpart | bridge lemma | status |
|---|---|---|---|
| `det3` | `Matrix.det` (Fin 3) | `det3_eq_det` | BRIDGED |
| `crs` | `Matrix.det` (Fin 2) | `crs_eq_det2` | BRIDGED |
| `det4` | `Matrix.det` (Fin 4) | `det4_eq_det`, `det_fin_four_eq_det4` (any `A : Matrix (Fin 4) (Fin 4) R`) | BRIDGED |
| `det5` | `Matrix.det` (Fin 5) | `det5_eq_det`, `det_fin_five_eq_det5` (Laplace `det_succ_row_zero` recursion onto det4, no brute expansion) | BRIDGED |
| `triP` | `Collinear ℝ` | `triP_eq_zero_iff_collinear` (exactly the proposed statement, via `collinear_iff_conj_mul`) | BRIDGED |
| `cD` | `EuclideanGeometry.Cospherical ∨ Collinear ℝ`; also `Matrix.det` | `cD_eq_zero_iff`, `cD_eq_det` (+ helpers `exists_eqn_of_cD`, `cospherical_or_collinear_of_eqn`) | BRIDGED (no extra hypothesis needed) |
| `crossVec` (2×3) | `crossProduct` (`Mathlib.LinearAlgebra.CrossProduct`) | `crossVec_eq_crossProduct` (`crossVec A = crossProduct (A 0) (A 1)`, any `CommRing`) | BRIDGED (signs match, no discrepancy) |
| `cycP` | `Cospherical ∨ Collinear` of `{0,a,b,c}` (through `cD`) | `cycP_eq_cD` (`cycP … = -2·I·cD 0 a b c`), `cycP_eq_zero_iff` | BRIDGED (the statement is my own; none was proposed) |
| `mN` | `Matrix.det` (Fin 4) | `mN_eq_det` | BRIDGED |
| `mD` | `Matrix.det` (Fin 4) | `mD_eq_det` | BRIDGED |
| `miquel` | ratio of two `Matrix.det` | `miquel_eq_det_div` | BRIDGED (det form only; see note) |
| `colD` | `Collinear ℝ` | `colD_eq_zero_iff_collinear` | BRIDGED |
| `OnCircle3` | `Cospherical` | `onCircle3_iff_cospherical` (`Iff.rfl`) | BRIDGED (definitional) |

**Note on `miquel`.** Mathlib has no "Miquel point" notion. The only Mathlib bridge available is to
`Matrix.det`. The geometric meaning (the point lies on the four circles) is already the content of
`clifford_one`.

**Corrected statements.** None. Every proposed statement (targets 1–6) was proved exactly as
written. `cD_eq_zero_iff` needed no nondegeneracy hypothesis, because coincident or degenerate point
sets fall under one of the two disjuncts. In the `←` direction, `Clean.exists_gcircle` plus
`General.cD_eq_zero` do the work. The `→` direction goes: nonzero kernel vector
(`Matrix.exists_mulVec_eq_zero_iff`), then a real equation `A|p|²+Bp.re+Cp.im+D=0`, then a circle
(if `A ≠ 0`, centre `(-B/2A, -C/2A)`) or a line (if `A = 0`).

**Stuck targets.** None. Intermediate compile errors in the probes were fixed. The main one was
`cycP_eq_cD`: the first sign guess `+2·I` was false (`ring` failed with goal `LHS = -LHS`), and
the correct factor is `-2·I`. `simp` also left `(↑x ^ 2).im` terms until I unfolded `cD 0 a b c`
to an explicit `det4` first.

## INTERNAL (no bridge needed)

`blockEquiv, blockRev, blockSign, colBorder, selCols, cramerCoef, subRows, elim1, elim2, colFront,
subVec, blockEquivOdd, blockRevOdd, blockSignOdd, elim3, subRowsOdd, subScaled, elimO, subVecOdd,
subScaledX, border, sigN, sig7, shN, extN`. These are index maps, permutations, row/column surgery
and sequence padding, used only inside the Cramer/Laplace proofs of `MorleyKernel`. They have no
mathematical meaning of their own to bridge.

## Count

**I moved 13 of the 113 NO-BRIDGE notions to bridged:** det3, det4, det5, crs, triP, cycP, mN, mD,
miquel, OnCircle3, cD, colD, crossVec. 25 more are INTERNAL (above). That leaves 75 unbridged
(13 + 25 + 75 = 113). Here they are with one line each, grouped where the reason is shared:

- `gq, gq0, gq1, gq2`: 3×3 polynomial coefficient determinants of the circle Γ₁₂₃. Mathlib has no
  counterpart. `det3_eq_det` already makes each one a `Matrix.det`.
- `k0, k1, k2, k3, kK, kA57, kA46, lap2`: 5×5 coefficient determinants and a Laplace/Plücker
  helper. No counterpart beyond `Matrix.det` (via `det5_eq_det`).
- `cliffordEq`: the polynomial equation of the Clifford circle. No Mathlib notion. Its geometric
  content is `clifford_two`.
- `CliffordNondeg`: `k3 ≠ 0`, a paper-specific nondegeneracy. No counterpart.
- `GenTriple`: already bridged by `Bridge.genTriple_iff` (inventory heuristic miss). I added nothing.
- `par, pZ, pZb, pA, pT, pC`: the parabola parametrisation and `Polynomial` witnesses (Classify).
  Concrete objects, not concepts. Each already has `eval_*` lemmas.
- `CliffordChainS, liftS`: Riemann-sphere chain and closure in `OnePoint ℂ`. Mathlib has no
  generalized-circle/Möbius-sphere notion to target. `coe_mem_liftS` and `IsGCircle.liftS` exist.
- `LineOf`: the inverted line `w = a + t·conj w`. The existing `lineOf_iff`, `lineOf_eq_line` and
  `onCircleM_iff_lineOf` already tie it to `OnCircleM` and a sphere. There is no `AffineSubspace`
  bridge (not attempted).
- `K, Kc, Kf, KPhi, aOf, tOf`: Morley interpolation matrices and the inversion parameters, which
  are paper-specific. `K` and `Kc` have existing `finrank` lemmas, but those are properties, not
  bridges.
- `StepEven, StepOdd`: named induction-step propositions. Paper-specific. No counterpart.
- `levelPoint, levelPointN, oddCircleEq, Ept, EptInf`: level-point and kernel-circle readouts.
  Paper-specific. No Mathlib counterpart.
- `EvenCorner, EvenCornerQL`: named open propositions (now proved in `MorleyKernel`). No counterpart.
- `c5, t5, c6, dX, ker7, w7_0…w7_6, B7_0…B7_6, p7, u7, t7`: concrete numeric witnesses
  (counterexample and certificate data). Nothing to bridge.
- `g7, u7v, M7g, kpe, gN, colN, uNat, uN, MN`: polynomial row forms and parent matrices of the
  J19–J24 induction. Paper-specific.
- `polyP, polyQ, polyPs, polyQs, polyF`: concrete polynomials of the J33 corner. No counterpart.

## Step 2: verification outputs (verbatim)

`lake build Clifford 2>&1 | tail -5`:
```
info: Clifford/MorleyKernel.lean:5597:0: 'Clifford.MorleyKernel.evenCornerQL_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Clifford/MorleyKernel.lean:5598:0: 'Clifford.MorleyKernel.EvenCorner_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Clifford/MorleyKernel.lean:5599:0: 'Clifford.MorleyKernel.heven_inf_all' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Clifford/MorleyKernel.lean:5600:0: 'Clifford.MorleyKernel.cliffordChainS_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8716 jobs).
rc=0
```

`bash gate.sh | tail -2`:
```
'Clifford.MorleyKernel.evenCornerQL_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS (36 declarations, standard axioms only)
```

`bash tests/tamper.sh | tail -2`:
```
ok    classify6 rejected (exit 1): FAIL: build
ALL TAMPERING TESTS REJECTED
```

`lake env lean /tmp/afmrun/paperL/j34_bridge10/ax.lean` (rc 0):
```
'Clifford.det3_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.crs_eq_det2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.det_fin_four_eq_det4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.det_fin_five_eq_det5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.det4_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.det5_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.mN_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.mD_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.crossVec_eq_crossProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.miquel_eq_det_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.triP_eq_zero_iff_collinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.colD_eq_zero_iff_collinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.cD_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.cospherical_or_collinear_of_eqn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.exists_eqn_of_cD' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.cD_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.cycP_eq_cD' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.cycP_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Clifford.onCircle3_iff_cospherical' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`diff SHA_BEFORE.txt SHA_AFTER.txt` shows exactly the two expected differences:
```
1a2
> 097722f3d2ff994965dcb1ccff5180d8a62404ea3dfc362bef345934c1ab6054  Clifford/BridgeL10.lean
9c10
< 80aabb5e4357e692ee79af6b2ee6ddce32a4ec5cf697ecee8cb4fdde5f21f6d2  Clifford.lean
---
> 8bb0f5f0d4663cb4e026980d88fae6e24d0c2046b32062fb6cce25a9e465f046  Clifford.lean
```
`sha256sum Clifford/MorleyKernel.lean`:
`dce7b011a8f224699f7ea1e879a159fc8066e15f3cb8c6e7664c03a779990a76` (unchanged).

## Step 4: scratch linter

The script was not modified. Its `sys.argv[1]` is a repo name relative to `$HOME`, not a path, and
it writes to `~/leancheck/out/<repo>/lint_scratch.json`. So I invoked it as
`cd ~/leancheck && export PATH=$HOME/.elan/bin:$PATH && python3 lintscratch.py paperL_jack`.
The suggested `~/paperL_jack` argument would also have resolved, but the output path would then
have pointed into the repo, so I used the name form.

Result: **`linter (scratch): 0 warnings in 37 files`** (about 23 min).

Caveat: 6 of the 37 files exit with rc=1, so they report no warnings at all. All 6 also fail with
the unmodified file, and none of the failures involves `BridgeL10`:
- `E.lean`: unknown constant `Set.Finite.exists_not_mem` (renamed in Mathlib).
- `G.lean`, `General.lean`: `Clifford.cD` already declared (stale copies of the library).
- `T.lean`: `Clifford.second_eq` already declared.
- `j28_test.lean`: unknown module prefix `J25Base`.
- `j31_tail.lean`: unknown namespace `Complex` (fragment without imports).

So the 0-warning figure covers 31 files that compile. The temporary `_lint_*` files were removed by
the script.
