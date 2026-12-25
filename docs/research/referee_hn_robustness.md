# Referee report: gate robustness versus state robustness (Harrow–Nielsen §V.B)

Date: 2026-12-25. Reviewed: `docs/research/hn_gate_robustness.md` and `docs/research/scripts/hn_robustness/`, both on `claude/eager-pasteur-1slsni`. The source is Harrow–Nielsen (HN), arXiv:quant-ph/0301108v1, which is Phys. Rev. A 68, 012308 (2003). I read it from the arXiv PDF with `pdftotext`.

**Verdict: correct.** For `U = I − 2|1,2⟩⟨1,2|` on `ℂ²⊗ℂ³`:
- `R(ρ(U)) = 2√2/3`;
- `R_g(U) = R_s(U) = 1`.

So both (73) and (74) are strict for this `U`.

All three ingredients are now exact:
- the Vidal–Tarrach value, checked in sympy;
- the decomposition for `R_s ≤ 1`, checked in sympy;
- an **exact rational dual certificate for `R_g ≥ 1`**, new in this report. It is committed as `scripts/hn_robustness/certificate_Rg.json`, with the exact checker `verify_certificate.py`, which needs only sympy.

One side claim in the note is wrong: it says CX3 and CZ3 satisfy the hypothesis of Theorem 5. Equality does hold for them, but for another reason (§5).

## 1. HN's definitions, checked against the PDF

* **Choi state.** HN eqs. (3)–(5) define `ρ(E) ≡ (I_{R_A} ⊗ E_{AB} ⊗ I_{R_B})(|α⟩⟨α| ⊗ |β⟩⟨β|)`, where `|α⟩`, `|β⟩` are "normalized, maximally entangled states of R_A A and B R_B". So `ρ(E)` is a normalized state, and trace preservation means `tr_{AB} ρ(E) = I/(d_A d_B)` on `R_A R_B`. That is HN Theorem 3(b): "tr_{AB}(σ) is the completely mixed state of R_A R_B".
* **`R(ρ‖σ)`.** §IV, eq. (38): "the smallest non-negative number t such that the state 1/(1+t) ρ + t/(1+t) σ is separable. Equivalently, … the smallest non-negative number t such that ρ + tσ is separable." HN allow non-separable `σ`, with `R ≡ +∞` if no `t` exists.
* **`R(ρ)`.** "We now define the robustness of ρ, R(ρ), to be the minimum relative robustness R(ρ‖σ) over all separable σ."
* **`R_g(ρ)`.** "R_g(ρ) ≡ min_σ R(ρ‖σ)". Eq. (43): `R_g(ψ) = R(ψ) = (Σ_j ψ_j)² − 1` for pure `ψ`, followed by "We do not know whether R_g(ρ) = R(ρ) in general."
* **Gates.** `R(E‖F)` is "the minimal value of t such that E + tF is separable", for trace-preserving `E, F`. Eq. (51): "R(E‖F) = R^{R_A A : B R_B}(ρ(E)‖ρ(F))". **The cut is `R_A A : B R_B`**, which is the note's cut.
* **`R_s` and `R_g`.** The note quotes them correctly. `R_s(E)` is the minimum of `R(E‖F)` over "separable, trace-preserving quantum operations F". `R_g(E)` is the minimum "over all trace-preserving quantum operations F".
  - By eq. (51) and Theorem 3, `R_s` is the minimum of `t` with `ρ(E) + tσ` separable, over states `σ` that are separable across `R_A A : B R_B` and have `tr_{AB}σ = I/(d_A d_B)`.
  - `R_g` is the same with only the marginal condition.
* **(73), (74).** "R(ρ(E)) ≤ R_s(E), (73)" and "R(ρ(U)) ≤ R_g(U). (74)". **Both are with `R`, the robustness of the state relative to separable states**, across `R_A A : B R_B`. HN's proof of (74) "makes use of the fact, noted in Eq. (43), that R_g(ψ) = R(ψ) for any pure state ψ". So for unitaries, (74) could equally be read with the state's `R_g`; the two coincide.
  The open question is quoted verbatim and correctly in the note.

## 2. The Vidal–Tarrach value

Across `R_A A : B R_B`, `√6 ψ(U) = u₀⊗v₀ + u₁⊗v₁`, where:
- `u_a = |aa⟩_{R_A A}`;
- `v₀ = |00⟩ + |11⟩ + |22⟩` and `v₁ = |00⟩ + |11⟩ − |22⟩` on `B R_B`;
- `⟨v₀, v₁⟩ = 1`.

Sympy gives the Schmidt coefficients `√6/3 = √(2/3)` and `√3/3 = √(1/3)`. Then HN eq. (41) gives `R(ρ(U)) = (√(2/3) + √(1/3))² − 1 = 2√2/3`, exactly.

Equivalently, the operator-Schmidt decomposition is `U = I⊗diag(1,1,0) + Z⊗diag(0,0,1)`, with coefficients `2` and `√2` in Hilbert–Schmidt norm. Dividing by `√6` gives the same values.

The two coefficients are distinct, so the Schmidt decomposition is unique up to phases, and `diag(0,0,1)` is not proportional to a unitary. **Theorem 5 does not apply**, as the note says.

## 3. The upper bound `R_s(U) ≤ 1`

Checked in sympy, exactly:
1. `√6 ψ = u₀v₀ + u₁v₁`. This is the note's `g⊗e + h⊗f`, regrouped.
2. Let `x_φ = u₀ + φu₁` and `y_φ = v₀ + φ̄v₁`. Then `(1/4)Σ_{φ∈{±1,±i}} x_φx_φ† ⊗ y_φy_φ† = 6(ρ(U) + ρ(F))`, with `ρ(F) = (u₀u₀†⊗v₁v₁† + u₁u₁†⊗v₀v₀†)/6`.
   The averaging over `ℤ₄` keeps exactly the terms with `a − b = c − d` in `u_a u_b† ⊗ v_c v_d†`.
3. `tr ρ(F) = 1`, and `tr_{AB} ρ(F) = I/6` exactly, because `tr_B v_i v_i† = I₃` on `R_B`. `ρ(F)` is a mixture of products across `R_A A : B R_B`.

So by HN Theorem 3, `F` is a separable TP operation, `ρ(U) + 1·ρ(F)` is separable, and `R_s(U) ≤ 1`.

The same `ℤ₄` phase-average identity appears in Harrow–Lowe, arXiv:2403.01018, eq. (31). They attribute it to Eddins et al. (2022) and, implicitly, to Mitarai–Fujii (2021). The note could cite it.

## 4. The lower bound `R_g(U) ≥ 1`: an exact certificate

I reran `dual.py` (SCS): the dual value is `1.0000000004`, with `Y = diag(3/4, 3/4, 3/2, 3/4, 3/4, 3/2)`, as reported. I reran it with Clarabel, then averaged the solution over the symmetries of the problem:
- the phases `D̄⊗D` on `(R_A, A)` and on `(R_B, B)`;
- the swap of the levels 0 and 1 of `B`;
- `X` on `A, R_A` together with `diag(1,1,−1)` on `B`.

All of these preserve `ρ(U)` and the constraints. The averaged `Q`, `R` and `W` have entries in `ℤ/16`, so I rounded them to the nearest multiple of `1/16`.

The resulting certificate is checked **in exact arithmetic** by `verify_certificate.py`:
- `Q = Qᵀ ⪰ 0`, with eigenvalues `0 (×3)`, `1/4 (×22)`, `1/2 (×10)` and `9/4`;
- `R = Rᵀ ⪰ 0`, with eigenvalues `0 (×4)`, `1/4 (×22)` and `1/2 (×10)`;
- `W := Q^Γ + R`, with `Γ` the transpose on `R_B, B`;
- `Y⊗I − W ⪰ 0`, with eigenvalues `0 (×3)`, `1/4 (×22)`, `1/2 (×10)` and `9/4`, and `tr Y = 6`;
- `tr(W ρ(U)) = −1` exactly.

It has 66 nonzero entries in `Q` and 38 in `R`. The checker builds `ρ(U)` independently from `U`.

The argument is as follows. Take any `σ ⪰ 0` with `tr_{AB}σ = I/6` and `ρ(U) + tσ` separable across `R_A A : B R_B`.
- Then `ρ(U) + tσ` is PPT, so `tr(W(ρ+tσ)) = tr(Q(ρ+tσ)^Γ) + tr(R(ρ+tσ)) ≥ 0`.
- Also `tr(Wσ) ≤ tr((Y⊗I)σ) = tr(Y · I/6) = 1`.
- Hence `0 ≤ −1 + t`, so `t ≥ 1`.

The witness is decomposable, so the bound even holds for the PPT relaxation, which is what the note's SDP computed. With (73)–(74) and §3:

`R(ρ(U)) = 2√2/3 < 1 ≤ R_g(U) ≤ R_s(U) ≤ 1`.

The note's "not yet an exact rational certificate" is now resolved.

## 5. The other examples in the note

* `run3.py` reproduces the note's values:
  - the qubit-controlled shift `CX3` and `CZ3`: `R = R_g^{PPT} = 1`;
  - `c-diag(1,1,−1)`, `c-diag(1,−1,−1)` and `c-diag(1,i,−1)`: `R = 0.942809` against `R_g^{PPT} = 1`;
  - `SUM` (3×3): `R = R_g^{PPT} = 2`.
* **A correction.** The note says `CX3` and `CZ3` "satisfy the hypothesis of Theorem 5". They do not.
  - `CX3 = I⊗(I+X₃)/2 + Z⊗(I−X₃)/2` has two equal Schmidt coefficients, so its Schmidt decompositions are exactly the `U(2)` rotations of this one.
  - A rotated `B`-operator is `aI + bX₃`. It is proportional to a unitary only if `a b̄ = 0`. The matching `A`-operator is then proportional to `I ± Z`, a projector, which is not proportional to a unitary.
  - The same holds for `Z₃`. `SUM` does satisfy the hypothesis: it is a sum of Weyl products with equal coefficients.
* **Equality for `CX3` and `CZ3` holds for another reason, which can be given in general.** For any qubit-controlled `C-V = P₀⊗I + P₁⊗V` on `ℂ²⊗ℂ^d`:
  - `√(2d) ψ = u₀⊗v₀ + u₁⊗v₁`, with `v₀ = Φ_d` and `v₁ = (V⊗I)Φ_d`, where `Φ_d = Σ_j |jj⟩` is unnormalized.
  - The construction of §3 gives a separable TP `F` with `R_s(C-V) ≤ 1` for every `V`. The marginal works because `tr_B v₁v₁† = I`.
  - The Schmidt coefficients are `√((1 ± |c|)/2)` with `c = tr V/d`, so `R(ρ(C-V)) = √(1 − |c|²)`.

  So the gap closes when `tr V = 0`, which is the case for `CX3` and `CZ3`. When `tr V ≠ 0` there can be a gap.
  - Qubits do not give one: Theorem 5 forces equality for every two-qubit gate.
  - For `d = 3` all three `c-diag` examples have `|c| = 1/3` and show the gap.
* **Not checked.** The random qubit–qutrit gaps (0.08–0.23, from `run2.py`) were not rerun. They are numerical lower bounds and are not needed for the theorem.

## 6. Literature after 2003

I found no paper that answers HN's question, and none that states a strict inequality in (73)–(74). Related work:

* **[Harrow–Lowe, arXiv:2403.01018](https://arxiv.org/abs/2403.01018)** (PRX Quantum 6, 010316 (2025)).
  - It cites HN as [HN03].
  - Its Definition 3.4 is the "Choi–Jamiolkowski robustness" `R_c(U) = 1 + 2R(J_U)`.
  - It remarks that this "is similar to how one might define robustness for channels relative to entanglement breaking channels except that we relax the constraint that the states in the mixture must be Choi states of valid channels".
  - It does not discuss whether relaxing that constraint changes the value. Our example shows that it does.
  - Its eq. (31) is the `ℤ₄` identity of §3.
* **[Piveteau–Sutter, arXiv:2205.00016](https://arxiv.org/abs/2205.00016).**
  - It relates the quasi-probability cost `γ` of nonlocal gates to the robustness of entanglement.
  - It proves the Choi-state lower bound tight for a class of two-qubit gates, including the Cliffords.
  - According to a summary of its §5.2 that I could not check verbatim, the bounds do not match for `CRX(θ)` in a range of `θ`.

  This is a different quantity: quasi-probability decompositions over LO/LOCC, not HN's `R_s`/`R_g`. It does not cite HN in the parts read.
* The general resource-theory literature on channel robustness (for example [Seddon–Campbell, arXiv:1901.03322](https://arxiv.org/abs/1901.03322), for magic) treats the analogous Choi-state robustness and its defects. I did not look for an entanglement-theoretic statement there.

The search was short: web search plus two papers read. It was not exhaustive.

## 7. Requested changes

1. Replace "numerical lower bound (SDP dual); not yet an exact rational certificate" with a reference to `certificate_Rg.json` and `verify_certificate.py`.
2. Correct the statement that `CX3` and `CZ3` satisfy Theorem 5, and add the qubit-controlled formula `R(ρ(C-V)) = √(1 − |tr V/d|²)` together with `R_s(C-V) ≤ 1` (§5).
3. Add Harrow–Lowe 2403.01018 to the literature section. It cites HN and names the relaxation, but does not settle the question.
4. Optionally, cite the `ℤ₄` identity (Harrow–Lowe eq. (31), Eddins et al., Mitarai–Fujii).
