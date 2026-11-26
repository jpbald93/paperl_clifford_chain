# Clifford's chain for every n — Lean 4 development

Formalisation of Clifford's chain of circle theorems for arbitrary `n` on the Riemann sphere
(Paper L). For every `GenPosN` family of `n` circles through a common point, a Clifford object of
level `n` exists: for odd `n` a generalized circle (lines included), for even `n` a point of
`OnePoint ℂ` (∞ included). The even side includes the corner where the parent cross vector vanishes
(`EvenCornerQL`).

The audited tree is the tip of `main` (the commit named in §4.1 of the paper); every `File:line` anchor
in the paper resolves there. The additions on top of the original `d15464f` tree are `README.md`,
`check/` (two statement-level check files), the all-`n` declaration `cliffordChainS_all` (gate 36 → 37),
and the removal of eight unused hypotheses from auxiliary lemmas (v1.2).

## Layout

| path | contents |
|---|---|
| `Clifford.lean` | library root |
| `Clifford/Basic.lean`, `General.lean`, `Bridge.lean`, `Clean.lean`, `Mobius.lean` | carrier, transport, base cases `n ≤ 5` |
| `Clifford/Counter6.lean`, `Classify.lean` | the six-centre failure and its classification |
| `Clifford/MorleyKernel.lean` | the all-`n` induction, the corner and the headline theorem `cliffordChainS_inf` |
| `Clifford/BridgeL10.lean` | layer-10 definition bridges |
| `gate.sh` | 37 required declarations, standard axioms only, forbidden-token check |
| `tests/tamper.sh` | eight-test tamper suite |
| `check/allN.lean`, `check/not_UniqEven.lean` | all-`n` composition of the two headline theorems; counterexample to uniqueness of the even-level point |
| `layer10/`, `layer11/` | layer reports bundled at the pin |
| `scratch/` | round-by-round working files (`Clifford.lean.bak-r26`, `gate.sh.bak-r26` are the pre-promotion copies) |

## Reproducing

Toolchain `leanprover/lean4:v4.33.1`; Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`.

```bash
lake exe cache get      # or build Mathlib once
lake build
./gate.sh               # gate verdict + #print axioms for all 37 declarations
bash tests/tamper.sh    # eight tests; every mutant must be rejected
lake env lean check/allN.lean
lake env lean check/not_UniqEven.lean
```

`SCAFFOLD=1 ./gate.sh` tolerates `sorry`, for checking a partially finished tree.

## Paper and supporting material

The paper, the layer reports, the review rounds and the mutation, contradiction and satisfiability
reports are in the `PaperL` folder of <https://github.com/jpbald93/LEAN-verification>.

The code is released under the Apache License 2.0.
