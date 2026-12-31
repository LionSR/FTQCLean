# Buhrman et al., arXiv:quant-ph/0604141v2, Section 5: "the precise value of θ̂"

The paragraph "Worst case noise" defines `θ̃ = sup_{U∈SU(2)} p_U`, the worst-case noise that
makes every one-qubit gate a mixture of Clifford operations. It proves
`21% ≈ (1 − 1/√3)/2 ≤ θ̃` and `θ̃ ≤ (3/4)θ̂ ≈ 34%`, and notes that the π/8 gate needs only
about 15%. It then ends:

> We leave it as an interesting open question to determine the precise value of θ̂.

Read literally, the sentence asks for `θ̂`. But `θ̂ = (6 − 2√2)/7` is given exactly in the
abstract and in Lemma 2, so nothing about it is open. The paragraph is about `θ̃`, and only for
`θ̃` are the bounds left apart (21% and 34%). The open question is therefore the value of `θ̃`.

Lean: `FTQCLean/Clifford/NoisyGates/WorstCaseNoise.lean` and
`FTQCLean/Clifford/NoisyGates/WorstCaseNoiseUpper.lean` settle the open question completely,
proving `θ̃ = (5 − 2√2)/8 ≈ 27.1%` (`Clifford.WorstCaseNoise.thetaTilde_eq`). In addition,
`FTQCLean/Clifford/NoisyGates/DepolarizingThreshold.lean` formalizes BCLLSU's depolarizing
threshold `θ̂ = (6 − 2√2)/7 ≈ 45.3%` (`Clifford.WorstCaseNoise.thetaHat_eq`), the Section 5
bridge `θ̃ ≤ (3/4) θ̂` (`Clifford.WorstCaseNoise.pU_le_three_fourths_pDep`,
`Clifford.WorstCaseNoise.thetaTilde_le_three_fourths_thetaHat`), and the exact adversarial `T`-gate
threshold `p_T = (2 − √2)/4 ≈ 14.6%` (`Clifford.WorstCaseNoise.pU_T_eq`). Furthermore,
`FTQCLean/Clifford/NoisyGates/AdversarialZRotation.lean` proves the exact closed-form adversarial
noise threshold `1 − cos²(π/8) / cos²(π/8 − θ/2)` for every `Z`-rotation `θ ∈ [0, π/2]`
(`Clifford.WorstCaseNoise.pU_rzGate_eq`, `Clifford.WorstCaseNoise.pU_rzGate_eq_sin`) and shows that
`sup_{θ ∈ ℝ} pU (rzGate θ) = (2 − √2)/4 < θ̃` (`Clifford.WorstCaseNoise.sSup_pU_rzGate_eq`,
`Clifford.WorstCaseNoise.pU_rzGate_lt_thetaTilde`).
