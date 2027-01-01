# Referee report: `noncommuting_bath_proof.md` (commit 3502b94f)

Referee: a separate session, on branch `claude/cubic-barrier-lean`. I read the paper proof against
the library names it cites. I checked the algebra by hand. Independent numerics are in the
scratchpad and not committed; they are described below.

## Verdict per part

| part | verdict |
|---|---|
| Lemma 1 (path formula) + Remark 1 (same-period pairs) | **no error** |
| Lemma 2 (thermal = vacuum ⊙ classical); hypothesis (T) | **fixable**: a factor 2 in the stated normalization |
| Lemma 3 (pair Walsh expansion) | **no error** |
| Lemma 4 (two-sided expansion, `faultSpan` of `Z` insertions) | **no error**, conditional on one library check (below) |
| Lemma 5 (decoupled bath, realization by `D_π`, Cauchy–Schwarz) | **no error**, same conditional; Lean caveat as stated by the author |
| Lemma 6 (covering, `(2 q_v e^{q_v²})^{|Q|}`) | **no error** |
| Lemma 7 (⊇Q bound, `P_eff`) | **no error** |
| Lemma 8 (good paths, `good_span` on ket and bra) | **no error** (the factor 2 has slack) |
| Lemma 9 (box hierarchy) | **no error**, given `Expands` as in `traceDistance_forced_le` |
| Hypothesis (Q) | **no error** |
| Hypothesis (J) | **no error** (unchanged from `commuting_bath_dephasing_memory`) |
| Novelty paragraph (§0) | **fixable**: quotes verified; two wording corrections |

No fatal error found.

## Details

### Lemma 1 and Remark 1

* The cocycle steps are correct:
  * `W(F_n)⋯W(F_1) = exp(−i ∑_{j>k} Im⟨F_j,F_k⟩/2) W(∑F)`;
  * `X'^* X` gives `e^{+i Im⟨G,F⟩/2} W(Δf)`;
  * `ω_T(W(Δf)) = exp(−¼ Re⟨Δf, TΔf⟩)`;
  * `Tr_B[X_z ρ X_{z'}^*] = ω(X_{z'}^* X_z)`.
* I re-derived the different-period identity
  `−Φ(z) + Φ(z') + ∑_{per l ≠ per m} A_{lm} z'_l z_m = −∑_{per l<per m} A_{ml}(z_m − z'_m)(z_l + z'_l)`
  by hand. It uses `A_{lm} = −A_{ml}`. I also checked it numerically: 2000 random antisymmetric
  `A`, random periods and signs, maximum error `7·10⁻¹⁵`.
* Same-period pairs give `exp(i ∑ A_{lm}(z'_l z_m − z'_m z_l))`, with modulus of the exponent
  `≤ 2|A| = |Im G|`. It vanishes on the diagonal `z = z'`. Remark 1 is right that the earlier
  note omitted it, and its absorption into Lemma 3 is correct.

### Lemma 2 and (T): a factor-2 inconsistency (fixable)

* `C_{lm} = ¼(Re⟨f_l,(T−1)f_m⟩ + Re⟨f_m,(T−1)f_l⟩) = ½ Re⟨f_l,(T−1)f_m⟩` for self-adjoint `T`.
* (T) correctly asks `∑_v w_{lv} w_{mv} = 2C_{lm}`, which is `Re⟨f_l,(T−1)f_m⟩`.
* The next sentence, "in the library's normalization this is `∑_v w w = Re⟨f_l,(T−1)f_m⟩/2`,
  symmetrized", gives `C`, not `2C`.
* The proof of Lemma 2 itself is right with covariance `2C`: `E e^{−iξ·Δ} = e^{−ΔᵀCΔ}`.
* **Fix:** decide which is meant, by the kick convention of `gaussian_memory` (`e^{−iφZ}` or
  `e^{−iφZ/2}`), and correct the sentence. This only rescales the constants of the scale form.

### Lemma 3

* The bound `|u_{lm}| ≤ 2|Re G| + 2|Im G| ≤ 3|G|` is correct.
* The step `‖ĉ‖_1 ≤ 4‖ĉ‖_2 ≤ 4 sup|e^u − 1|` is correct: Cauchy–Schwarz over 16 coefficients,
  then Parseval.
* The loop formula `‖ĉ‖_1 = 1 − e^{−‖f‖²}` is correct; I checked it exactly.
* Numerics: 3000 random `G` with `|G| ≤ 1/128`, plus the full phase circle at `|G| = 1/128`, for
  both the different-period (Feynman–Vernon) and the same-period form. The maximum of
  `‖ĉ‖_1/|G|` is **2.016**. The proof's 13 and the 32 used are safe.

### Lemma 4

* The Walsh monomials as `Z` insertions are correct.
* A subtlety: `K^{(a)}_Φ` is defined through the **product structure** of `K_Φ`, not as a
  function of the matrix `K_Φ`. The membership `K^{(a)}_Φ ∈ faultSpan(Φ ∪ a ∪ F)` therefore needs
  `K_Φ` to be a product of per-period components, each in its period's span. The proof should say
  so.
* I checked the coupling point. In `FT/LocalDecoder/SweepingMachine/Circuit/ChannelCircuit.lean` (eager-pasteur):
  * `noisyLayers` is `layerOp 5 v * (layerOp 4 v * (matchK … * (layerOp 3 v * …)))`;
  * the label `v s` of slot `s` is applied by `layerOp (stepOf s)` right after the ideal layer of
    its step;
  * operators of one step act on different qubits.

  So inserting `Z` at slot `s` is `slotOp s (v s) ↦ Z_s · slotOp s (v s)`: the same `Coef`
  family with the label multiplied by `Z`. It stays in the span of `Φ ∪ {s}`. This answers the
  author's point 4 positively, provided the per-period components of `forcedAmplitudes_memory`
  begin, on the left, with `layerOp i`. That is a Lean-level check I did not complete.

### Lemma 5

* The identity `∏_{e avoids Q₁}(1+E_e) = Γ_1[f^{Q₁}]` is correct. The direction needed is
  "touching ⇒ `u = 0`".
* The realization:
  * the Fock-space Weyl operators satisfy the same cocycle and the vacuum value `e^{−‖f‖²/4}`;
  * `D_π^{Q₁}` is diagonal on the period's slots, hence commutes with them;
  * Lemma 1 with `T = 1` applies to any ket/bra families of product form, so the left side is
    `|∑_rs ⟨Ṽ'_rs, (P⊗1) Ṽ_rs⟩|`.
* Cauchy–Schwarz is applied correctly. `P` enters only through its record-diagonal blocks, each
  of norm `≤ 1`.
* `∑_rs‖Ṽ_rs‖² ≤ q^{2|Q₂|}`: left multiplication of each per-period component by the unitary
  `D_π` (and by `Z`) preserves the per-period ⊇Q operator-norm bounds. The product construction of
  `forcedAmplitudes_memory` then gives the bound with the same `q`. This holds under the same
  condition as Lemma 4: the dressing and the insertion act on the left of each period's component.
* The author's "Norm used" paragraph is correct and important. Only the vector realization is
  used, not complete positivity of the multiplier.
* Lean caveat: the environment is infinite-dimensional, which the author already flags in
  Stage 3.

### Lemma 6

* Each step was checked:
  * every covering contains a minimal one;
  * each edge of a minimal cover has a private endpoint, and distinct edges have distinct private
    endpoints;
  * `|R| = |S₀| ≥ |Q₁|/2`;
  * `S₀ ↦ (R,(e_x))` is injective;
  * `∑_{e∋x} w_e ≤ q_v²`, by (Q) with the loop included;
  * `∏_{touch}(1+w) ≤ e^{q_v²|Q₁|}`;
  * `q_v^{2⌈k/2⌉} ≤ q_v^k`.
* Brute force: random symmetric weights on 6 points, loops included, normalized to (Q), and
  `|Q₁| ≤ 3`. The maximum of `τ(Q₁)/(2q_v e^{q_v²})^{|Q₁|}` is **0.28**.

### Lemma 7

* The inclusion–exclusion over `J ≠ ∅` is correct.
* The split `S = S' ⊔ S''` with `S' ⊆ touch(Q₁)` is correct, since covering `Q₁` depends on `S'`
  only. The free S'' sum gives `Γ_1[f^{Q₁}]`.
* The product gives `∏_x ∑_{J≠∅} ∏_{j∈J} r_j = ((1+r)(1+q)² − 1)^{|Q|}`.
* Note: `P_eff ≈ r + 2q` is linear in `q`, because the ket or the bra may cover a point. This is
  consistent with substituting `P_eff` for `q` in the rate condition of
  `field_kick_memory_scaled`.

### Lemma 8

* `Φ ∪ a ∪ F ⊆ Ψ ∪ F` holds, because `a ⊆ loc S ⊆ (loc S ∩ A_ξ) ∪ F`.
* `faultSpan` is monotone. `good_span` is applied to ket and bra separately.
* `ρ_D − ψψ* = Tr_rec B − (tr B) ψψ*` is correct. It even gives `TD ≤ sup_P |tr((P⊗1)B)|` with
  `TD = ½‖·‖₁`, so the stated factor 2 is slack.

### Lemma 9

The step is correct given `1_bad = ∑ a_i 1[S_i ⊆ Ψ]` with `∑|a_i| P_eff^{|S_i|} ≤ ε`, as in the
ket-only proof. Whether `Expands` / `restores_of_no_declaredBad` is purely combinatorial (no
`nsq`) is the author's go/no-go question for Stage 1. I agree it is the main Lean risk.

## Novelty (§0)

Quotes verified by fetching arXiv HTML. The tool limited each quote to about 125 characters.

* **Ng–Preskill, arXiv:0810.4953.** Only v1 exists on arXiv, so "latest" is v1.
  * Verified:
    * eq. (27) `ε² = C max_Loc(∫_{1,Loc}∫_{2,All}|Δ̄(1,2)|)`;
    * `C = 2e ≈ (2.34)²`;
    * "(and where we have assumed ε²≤e)";
    * eqs. (23)–(24);
    * the two domain sentences;
    * "a purified thermal state is a special case of such a squeezed state";
    * the thermal state with `coth(βω/2)` in eqs. (28)–(32);
    * eq. (36) `D + z < 2δ` with "Convergence in the infrared (finiteness of the limit R→∞) is
      ensured provided that".
  * Ng–Preskill also say: "The same criterion was previously stated by Novais et al. [20, 21],
    though without rigorous justification."
  * The proof's quote "at either zero or nonzero temperature" (Sec. I) was **not** among the text
    I retrieved verbatim. The author should re-check it.
  * The published PRA version was not compared.
* **NMB, arXiv:0710.1624 v2.** Verified:
  * eq. (79) `D+z−2δ_α<0`;
  * "Note the factor of 2 in this equation caused by QEC.";
  * the preceding sentence "the original criterion for the validity of the perturbative
    expansion in λ, D+z−δα<0, becomes";
  * eq. (7) with "|Ψ> is a fixed eigenstate of H0 (which we will usually take to be the ground
    state of the environment)";
  * "the environment is described by a free field theory in which thermal fluctuations can be
    effectively suppressed".

  The author's open item, eq. (79) not read verbatim, is now closed. No literal "zero temperature"
  appears in the part read.
* **Claims.**
  * Claim 1, no gain at `T = 0`, is correct and honestly stated.
  * Claim 2 needs two corrections:
    * "Ng–Preskill's condition fails" should read "Ng–Preskill's sufficient condition (27) does
      not apply". Their theorem is a sufficient condition; its failure is not a no-go.
    * The new regime is new **under (T)**: the thermal excess must have the scale form
      `CouplesAsScaleField`. It is not new for every thermal bath with a summable vacuum part.
  * The sub-Ohmic example is correct in order of magnitude:
    `∫ ω^s coth(βω/2) cos(ωt) dω ∼ 2T ∫ ω^{s−1} cos(ωt) ∼ T t^{−s}`, which is not integrable for
    `0 < s < 1`, while the vacuum part decays like `t^{−1−s}`. The author should still check that
    the classical excess field of this bath has the scale form required by (T), including its
    spatial dependence.
  * Claim 3, the limited survey, is appropriately stated.
