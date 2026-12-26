# Buhrman et al., arXiv:quant-ph/0604141v2, Section 5: "the precise value of θ̂"

The paragraph "Worst case noise" defines `θ̃ = sup_{U∈SU(2)} p_U`, the worst-case noise that
makes every one-qubit gate a mixture of Clifford operations. It proves
`21% ≈ (1 − 1/√3)/2 ≤ θ̃` and `θ̃ ≤ (3/4)θ̂ ≈ 34%`, and notes that the π/8 gate needs only
about 15%. It then ends:

> We leave it as an interesting open question to determine the precise value of θ̂.

Read literally, the sentence asks for `θ̂`. But `θ̂ = (6 − 2√2)/7` is given exactly in the
abstract and in Lemma 2, so nothing about it is open. The paragraph is about `θ̃`, and only for
`θ̃` are the bounds left apart (21% and 34%). The open question is therefore the value of `θ̃`.

Lean: `FTQCLean/Clifford/NoisyGates/WorstCaseNoise.lean` proves `θ̃ ≥ (5 − 2√2)/8 ≈ 27.1%`
(`Clifford.WorstCaseNoise.le_thetaTilde`). The numerics in
`docs/research/bcllsu06-worst-case-noise.md` suggest equality. That is not proved.
