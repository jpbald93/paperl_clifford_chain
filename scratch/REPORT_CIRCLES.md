# REPORT_CIRCLES — Paper L / J11 (jack)

File: `~/paperL_jack/scratch/ChainOddBridge.lean` (copy in this job dir). Line 1 is `import Clifford.Mobius`. Lines 2–2111 are `OddGen.lean` lines 2–2111 byte for byte (`PREFIX_OK` checked with the `cmp` from the brief). The new section is lines 2112–2196, in namespace `Clifford.MorleyKernel`.
Input `OddGen.lean` sha256 is `f4b6a6b9…f7ae` (checked), copied to jack as `scratch/OddGen_K.lean`.

**Gate:** `lake env lean scratch/ChainOddBridge.lean` rc = 0, wall time about 17 s (whole file). There are no errors. The warnings are linter warnings in the frozen prefix plus one deprecation warning (`Set.mem_setOf_eq`). The new section has no `sorry`/`admit`/`native_decide`/`axiom`/`opaque`; the only `axiom` text in it is inside the `#print axioms` lines. No `set_option`/`#eval`/macros. No files outside `scratch/` were touched.

## Target A — PROVED

Correction to the brief: the centre is **`conj Q / conj P`**, not `Q/P`. That is the docstring of `oddCircleEq` too. The equation is `|P z − Q̄|²`-type: `P̄P z z̄ − P̄Q z − P Q̄ z̄ + QQ̄ = |P̄ z − Q̄|²`. With `Q/P` the statement is false in general. The radius is `‖QL‖/‖P‖` as stated.

The completed square I settled on:
```lean
theorem kernelCircle_scalar (a b c z : ℂ) :
    conj a * a * z * conj z - conj a * b * z - a * conj b * conj z + b * conj b - c * conj c =
      ((‖conj a * z - conj b‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)

theorem kernelCircle_eq (m : ℕ) (v : Fin (2 * m + 2) → ℂ) (z : ℂ) :
    oddCircleEq m v z =
      ((‖conj (v 0) * z - conj (v ⟨m + 1, by omega⟩)‖ ^ 2 - ‖v (Fin.last _)‖ ^ 2 : ℝ) : ℂ)
```
This needs no hypothesis. It is proved with `normSq_eq_norm_sq`, `mul_conj`, `map_*`, `conj_conj` and `ring`, with no simp loop on `conj`.

The form from the brief, with the corrected centre:
```lean
theorem kernelCircle_eq_dist (m : ℕ) (v : Fin (2 * m + 2) → ℂ) (hv0 : v 0 ≠ 0) (z : ℂ) :
    oddCircleEq m v z =
      ((‖v 0‖ ^ 2 * (dist z (conj (v ⟨m + 1, by omega⟩) / conj (v 0)) ^ 2 -
        (‖v (Fin.last _)‖ / ‖v 0‖) ^ 2) : ℝ) : ℂ)

theorem kernelCircle_zeroSet (m : ℕ) (v : Fin (2 * m + 2) → ℂ) (hv0 : v 0 ≠ 0) :
    {z : ℂ | oddCircleEq m v z = 0} =
      Metric.sphere (conj (v ⟨m + 1, by omega⟩) / conj (v 0)) (‖v (Fin.last _)‖ / ‖v 0‖)

theorem kernelCircle_isGCircleS (m : ℕ) (v : Fin (2 * m + 2) → ℂ) (hv0 : v 0 ≠ 0) :
    Clifford.IsGCircleS (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | oddCircleEq m v z = 0})
```
`kernelCircle_isGCircleS` uses the first branch of `IsGCircleS` (sphere). `m` and `v` are fully symbolic; no `fin_cases`.

Axioms for `kernelCircle_eq`, `kernelCircle_eq_dist` and `kernelCircle_isGCircleS`: `[propext, Classical.choice, Quot.sound]`.

## Target B — PROVED, with two extra non-degeneracy hypotheses

```lean
theorem hodd_levelPoint (k : ℕ) (d : Fin (2 * k + 5) → ℂ) (hd : ∀ j, d j ≠ 0)
    (hP0 : crossVec (KP (2 * k + 5) d (fun j => conj (d j))) 0 ≠ 0)
    (hPi : ∀ i : Fin (2 * k + 5),
      crossVec (KP (2 * k + 4) (d ∘ i.succAbove) (fun r => conj ((d ∘ i.succAbove) r)))
        ⟨k + 2, by omega⟩ ≠ 0) :
    ∃ Y : Set (OnePoint ℂ), Clifford.IsGCircleS Y ∧
      ∀ i : Fin (2 * k + 5),
        (levelPointN (2 * k + 4) (crossVec (KP (2 * k + 4) (d ∘ i.succAbove)
          (fun r => conj ((d ∘ i.succAbove) r)))) : OnePoint ℂ) ∈ Y
```
Axioms: `[propext, Classical.choice, Quot.sound]`.

**Witness:** `Y = (↑) '' {z | oddCircleEq (k+2) (crossVec (KP (2*k+5) d (fun j => conj (d j)))) z = 0}`.
- Being a generalized circle comes from `kernelCircle_isGCircleS (k+2) _ hP0`.
- Membership comes from `stepOdd_gen (k+1) d hd i (hPi i)`.

Differences from the brief's statement, which are findings for the parent level:
1. **`hP0` (P = parent `crossVec … 0 ≠ 0`) is assumed, not derived.** It was not available at the parent level. It is the brief's `hv0`, and it is needed for Target A; `P = 0` is the degenerate case (the zero set is then not a sphere about `Q̄/P̄`). The next job has to get it from general position (`GenPosN`), or handle `P = 0` through the `lineS` branch.
2. **`hPi` is assumed.** For each subfamily, the middle coordinate `⟨k+2,_⟩` of its cross vector, the denominator of `levelPointN`, must be nonzero. It is not new: `StepOdd` itself has this premise (`crossVec … ⟨m, _⟩ ≠ 0`), so without it `stepOdd_gen` cannot be applied. It must also come from general position in the next job.
3. The membership is stated with the explicit coercion `(… : OnePoint ℂ) ∈ Y`, which is the intended meaning.

`ChainS`, `E` and the `E = levelPointN` identification were not touched.
