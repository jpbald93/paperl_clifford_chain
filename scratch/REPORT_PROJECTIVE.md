# J14 — projective level point `EptInf`, exact n = 6 middle-coordinate witness

File: `~/paperL_jack/scratch/ChainProjective.lean` (2602 lines, sha256 `077f48329d193e1e6007eb329cdec8902f1c9ede95d73fd79af0a24936b012ad`).
Copied here as `ChainProjective.lean`.

- `head -n 2495 scratch/ChainProjective.lean | cmp - ChainDegenerate.lean` → `PREFIX_OK`
- `lake env lean scratch/ChainProjective.lean`: 0 errors; the only warnings in the new section are unused-simp-arg lints.
  Wall time is 26.0 s for the whole file (real 0m26.011s, user 1m18.9s).
  Target A alone (checkpoint 1): real 0m25.96s.
- No `sorry`, `admit`, `native_decide`, `axiom` or `opaque` in lines 2496+. Nothing outside `scratch/` was touched;
  the temporary wip file was removed.

## Target A (done, checkpointed first)
- `c6`: the six Gaussian-rational centres. `mid_zero_witness.py` reconfirmed: v3 = 0 exactly, GenPosN holds, margins 1.562 / 0.272 / 3.590.
- `c6_genPosN : GenPosN c6`: same shape as `c5_genPosN` (`fin_cases` + `⟨re,im⟩` + `norm_num`).
- `KP6_c6_sub_mulVec`: `(KP 6 c6 c̄).submatrix id (Fin.succAbove ⟨3⟩) *ᵥ ![0,-1,1,1,⟨3,0⟩,1] = 0`.
  The literal `3` had to be written `⟨3, 0⟩`; `norm_num` does not simplify `⟨a,b⟩ * 3`.
- `c6_P3_zero`, using `Matrix.exists_mulVec_eq_zero_iff`. No 6×6 determinant is expanded.
- `genpos_mid_zero`
```
Clifford.MorleyKernel.genpos_mid_zero : Clifford.GenPosN Clifford.MorleyKernel.c6 ∧
  Clifford.MorleyKernel.crossVec
      (Clifford.MorleyKernel.KP 6 Clifford.MorleyKernel.c6 fun j => (starRingEnd ℂ) (Clifford.MorleyKernel.c6 j))
      ⟨3, ⋯⟩ =
    0
```

## Target B (done)
- `EptInf n c := if crossVec (KP n c c̄) ⟨n/2⟩ = 0 then OnePoint.infty else ↑(levelPointN n (crossVec …))`
  (non-dependent `if`; `∞` is `OnePoint.infty`). The finite branch is syntactically the body of `Ept`, so `EptInf_eq_coe` is just `if_neg h`.
- Extras: `EptInf_eq_infty` (`if_pos`) and `EptInf_c6 : EptInf 6 c6 = OnePoint.infty`.
- `h4_pt_inf`: proved from `crossVec_KP4_P2_ne_zero`, `EptInf_eq_coe` and `h4_pt`.
- `hc_of_genPos`: **needs the extra hypothesis `2 ≤ n`**. At n = 1, `GenPosN` holds vacuously for `c 0 = 0`, so the brief's signature without it is false.
```
Clifford.MorleyKernel.EptInf : (n : ℕ) → (Fin n → ℂ) → OnePoint ℂ
Clifford.MorleyKernel.EptInf_eq_coe : ∀ (n : ℕ) (c : Fin n → ℂ),
  Clifford.MorleyKernel.crossVec (Clifford.MorleyKernel.KP n c fun j => (starRingEnd ℂ) (c j)) ⟨n / 2, ⋯⟩ ≠ 0 →
    Clifford.MorleyKernel.EptInf n c = Clifford.MorleyKernel.Ept n c
Clifford.MorleyKernel.h4_pt_inf : ∀ (c : Fin 4 → ℂ),
  Clifford.GenPosN c → Clifford.ChainS 4 c {Clifford.MorleyKernel.EptInf 4 c}
@Clifford.MorleyKernel.hc_of_genPos : ∀ {n : ℕ}, 2 ≤ n → ∀ (c : Fin n → ℂ), Clifford.GenPosN c → ∀ (j : Fin n), c j ≠ 0
```

## Axioms
All 9 new theorems depend only on `[propext, Classical.choice, Quot.sound]`:
c6_genPosN, KP6_c6_sub_mulVec, c6_P3_zero, genpos_mid_zero, EptInf_eq_infty, EptInf_eq_coe, EptInf_c6, h4_pt_inf, hc_of_genPos.
