# Paper L - layer 11 anchor table (machine-harvested, deterministic)

Generated on jack from `gate.sh` REQUIRED (36), `Clifford/BridgeL10.lean` (19 theorems) and the two layer reports.
Line numbers are the declaration keyword line in the pinned tree; axiom lists are quoted from the run that checked them.

## Citable declarations

| # | declaration | file:line | kind | axioms |
|---|---|---|---|---|
| 1 | `Clifford.clifford_one` | `Clifford/Basic.lean:601` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 2 | `Clifford.clifford_two` | `Clifford/Basic.lean:693` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 3 | `Clifford.second_onCircleM_left` | `Clifford/Basic.lean:445` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 4 | `Clifford.second_onCircleM_right` | `Clifford/Basic.lean:449` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 5 | `Clifford.second_eq_coords` | `Clifford/Basic.lean:424` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 6 | `Clifford.onCircleM_iff` | `Clifford/Basic.lean:385` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 7 | `Clifford.mD_ne_zero` | `Clifford/Basic.lean:520` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 8 | `Clifford.clifford_two_clean` | `Clifford/Clean.lean:123` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 9 | `Clifford.collinear_of_line` | `Clifford/Clean.lean:36` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 10 | `Clifford.miquel_all_eq` | `Clifford/Clean.lean:93` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 11 | `Clifford.clifford_points_on` | `Clifford/Clean.lean:43` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 12 | `Clifford.mem_line_of` | `Clifford/Clean.lean:24` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 13 | `Clifford.cliffordChain_four` | `Clifford/Clean.lean:226` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 14 | `Clifford.cliffordChain_five` | `Clifford/Clean.lean:245` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 15 | `Clifford.collinear_iff_conj_mul` | `Clifford/Bridge.lean:22` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 16 | `Clifford.transversal_iff` | `Clifford/Bridge.lean:58` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 17 | `Clifford.triP_ne_zero_iff` | `Clifford/Bridge.lean:62` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 18 | `Clifford.cross_second` | `Clifford/Bridge.lean:70` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 19 | `Clifford.cycP_ne_zero_iff` | `Clifford/Bridge.lean:83` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 20 | `Clifford.onCircleM_iff_mem_sphere` | `Clifford/Bridge.lean:104` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 21 | `Clifford.genTriple_iff` | `Clifford/Bridge.lean:110` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 22 | `Clifford.cD_eq_zero` | `Clifford/General.lean:32` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 23 | `Clifford.chain4_cD` | `Clifford/General.lean:61` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 24 | `Clifford.chain5_mem` | `Clifford/General.lean:87` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 25 | `Clifford.Counter6.cx_genPosN` | `Clifford/Counter6.lean:33` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 26 | `Clifford.Counter6.not_chain6` | `Clifford/Counter6.lean:182` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 27 | `Clifford.Counter6.not_cliffordChain_six` | `Clifford/Counter6.lean:227` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 28 | `Clifford.cliffordChain_three` | `Clifford/Classify.lean:43` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 29 | `Clifford.not_chain_of_extends` | `Clifford/Classify.lean:57` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 30 | `Clifford.not_cliffordChain_of_six_le` | `Clifford/Classify.lean:219` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 31 | `Clifford.cliffordChain_iff` | `Clifford/Classify.lean:227` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 32 | `Clifford.MorleyKernel.cliffordChainS_inf` | `Clifford/MorleyKernel.lean:5592` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 33 | `Clifford.MorleyKernel.heven_inf_all` | `Clifford/MorleyKernel.lean:5586` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 34 | `Clifford.MorleyKernel.EvenCorner_proof` | `Clifford/MorleyKernel.lean:5584` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 35 | `Clifford.MorleyKernel.evenCornerQL_proof` | `Clifford/MorleyKernel.lean:5539` | theorem | standard (propext, Classical.choice, Quot.sound) |
| 36 | `Clifford.GenPosN.exists_snoc` | `Clifford/Classify.lean:167` | theorem | standard (propext, Classical.choice, Quot.sound) |
| L10.1 | `det3_eq_det` | `Clifford/BridgeL10.lean:32` | theorem | propext, Classical.choice, Quot.sound |
| L10.2 | `crs_eq_det2` | `Clifford/BridgeL10.lean:38` | theorem | propext, Classical.choice, Quot.sound |
| L10.3 | `det_fin_four_eq_det4` | `Clifford/BridgeL10.lean:43` | theorem | propext, Classical.choice, Quot.sound |
| L10.4 | `det_fin_five_eq_det5` | `Clifford/BridgeL10.lean:53` | theorem | propext, Classical.choice, Quot.sound |
| L10.5 | `det4_eq_det` | `Clifford/BridgeL10.lean:63` | theorem | propext, Classical.choice, Quot.sound |
| L10.6 | `det5_eq_det` | `Clifford/BridgeL10.lean:70` | theorem | propext, Classical.choice, Quot.sound |
| L10.7 | `mN_eq_det` | `Clifford/BridgeL10.lean:78` | theorem | propext, Classical.choice, Quot.sound |
| L10.8 | `mD_eq_det` | `Clifford/BridgeL10.lean:86` | theorem | propext, Classical.choice, Quot.sound |
| L10.9 | `crossVec_eq_crossProduct` | `Clifford/BridgeL10.lean:95` | theorem | propext, Classical.choice, Quot.sound |
| L10.10 | `miquel_eq_det_div` | `Clifford/BridgeL10.lean:105` | theorem | propext, Classical.choice, Quot.sound |
| L10.11 | `triP_eq_zero_iff_collinear` | `Clifford/BridgeL10.lean:117` | theorem | propext, Classical.choice, Quot.sound |
| L10.12 | `colD_eq_zero_iff_collinear` | `Clifford/BridgeL10.lean:131` | theorem | propext, Classical.choice, Quot.sound |
| L10.13 | `cD_eq_det` | `Clifford/BridgeL10.lean:137` | theorem | propext, Classical.choice, Quot.sound |
| L10.14 | `cospherical_or_collinear_of_eqn` | `Clifford/BridgeL10.lean:145` | theorem | propext, Classical.choice, Quot.sound |
| L10.15 | `exists_eqn_of_cD` | `Clifford/BridgeL10.lean:189` | theorem | propext, Classical.choice, Quot.sound |
| L10.16 | `cD_eq_zero_iff` | `Clifford/BridgeL10.lean:209` | theorem | propext, Classical.choice, Quot.sound |
| L10.17 | `cycP_eq_cD` | `Clifford/BridgeL10.lean:221` | theorem | propext, Classical.choice, Quot.sound |
| L10.18 | `cycP_eq_zero_iff` | `Clifford/BridgeL10.lean:239` | theorem | propext, Classical.choice, Quot.sound |
| L10.19 | `onCircle3_iff_cospherical` | `Clifford/BridgeL10.lean:248` | theorem | propext, Classical.choice, Quot.sound |

REQUIRED resolved: 36/36 (GenPosN.exists_snoc is namespace-qualified in its declaration)
BridgeL10 theorems: 19

