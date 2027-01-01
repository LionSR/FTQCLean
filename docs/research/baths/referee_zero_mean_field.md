# Referee report: `zero_mean_field.md` (no memory for `2α < D` under fresh random signs)

**Referee.** An independent referee in another session. It is an AI session.

**Text read.** `docs/research/baths/zero_mean_field.md` on `claude/eager-pasteur-1slsni`. The claim is in §2 (§3 is the
Lean estimate). I also read `FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/RandomSigns.lean` on the same branch.

**Sources** (arXiv PDFs): Novais–Mucciolo–Baranger quant-ph/0607155v2 and Ng–Preskill 0810.4953v1. I worked on paper
only.

## Verdict

| Step | Verdict |
|---|---|
| The averaged period is `E_N[Z^N · Z^N]`, `N = Σ X_ij (e_i + e_j)`, `X_ij ~ Bernoulli(sin² g_ij)` | **no error found** |
| Parseval on the even-weight space `V`, `‖μ − ν‖₁ ≤ (Σ_{[u]≠0} \|E(−1)^{u·N}\|²)^{1/2}` | **no error found** |
| The cut bound and `TV(N, unif_V) ≤ ½√η` | **no error found**, under `π_ij ≤ 1/2` for all pairs |
| The theorem (`‖ρ_+ − ρ_−‖₁ ≤ 2√η`, recovery bound, quenched form) | **no error found** |
| `η → 0` exactly when `2α < D` | **no error found** for the stated `η` |
| "for every `λ > 0`" | **fixable gap.** Proved only for `λ ≤ π/4` |
| The match with the library's model | **no error found** for the model itself. **Fixable gap** in applying the theorem to the library's round, where extraction precedes the data period |
| "Sharp" and the answer to NMB's question | **minor overclaim**, wording only |
| The quote of NMB eq. (14) | **minor**: NMB print `dim[F_α]`, not `2δ` |

No fatal error.

## The steps

**Averaging.**
* The terms commute, so the period's unitary is `∏ (cos g − iε sin g Z_iZ_j)`.
* For one factor, the cross terms carry the factor `ε` and average to zero. This gives
  `ρ ↦ cos² g ρ + sin² g ZZρZZ`.
* The signs of different pairs are independent, and every factor's conjugation depends on its own sign only. So the
  average of the composition is the composition of the averages, which is `E_N[Z^N ρ Z^N]` with `N` as stated.
* `N ∈ V`, since every `e_i + e_j` has even weight.

**Parseval.**
* For `y ∈ V` the character `(−1)^{u·y}` depends only on `u mod ⟨𝟙⟩`, because `𝟙·y = |y| = 0 (mod 2)`. These give all
  `|V|` characters of `V`.
* For `f = μ − ν`: `‖f‖₁ ≤ √|V| ‖f‖₂ = (Σ_χ |f̂(χ)|²)^{1/2}`. Here `f̂(trivial) = 0`, and `f̂(χ_u) = E(−1)^{u·N}`
  because the uniform law gives 0 for `u ∉ ⟨𝟙⟩`.
* By independence, `E(−1)^{u·N} = ∏_{u_i≠u_j} (1 − 2π_ij)`.

**The cut bound.**
* `(1 − 2π)² ≤ e^{−4π}` holds on `[0, 1/2]`. Choose the representative with `|U| = k ≤ n/2`. Then
  `cut ≥ k(n − k)π_min ≥ knπ_min/2`.
* The classes are counted at most once in `Σ_{k≥1} C(n,k)`. This gives `(1 + e^{−2nπ_min})^n − 1 ≤ η`.
* Hence `‖μ − ν‖₁ ≤ √η`, that is `TV ≤ ½√η`.
* **The condition `π_ij ≤ 1/2` is needed for every pair, not only for the minimum** (see the `λ` point below).

**The theorem.**
* `ψ_− = Z̄ψ_+`, and `N + y` is uniform on `V` if `N` is.
* `‖E_μ[Z^N σ Z^N] − E_ν[Z^N σ Z^N]‖₁ ≤ ‖μ − ν‖₁ ≤ √η`, since every term has trace norm 1. So both averaged states
  are within `√η` of the same state, and `‖ρ_+ − ρ_−‖₁ ≤ 2√η`.
* Channels contract the trace norm. `TD(ψ_+, ψ_−) = 1`, and the triangle inequality gives
  `max_± TD ≥ (1 − √η)/2`.
* The quenched form follows: by convexity, and since `TD ≤ 1`, `P(X ≥ a/2) ≥ a/2` for `E X ≥ a`.
* The size estimates are also right:
  * `sin x ≥ 2x/π`;
  * `η ≤ ε'` exactly when `2nπ_min ≥ log n + log(1/log(1 + ε'))`;
  * for the torus, `n π_min ≥ (8/π²)λ² L^{2−2α}`, which gives the stated condition on `L`.

**`η → 0` exactly when `2α < D`.** With `n ≍ d_max^D` and `π_min ≍ λ² d_max^{−2α}`, `nπ_min ≍ d_max^{D−2α}`:
* this tends to `∞` for `2α < D`, and then `η → 0`;
* it is bounded for `2α = D` and tends to 0 for `2α > D`, and then `η → ∞`.

This is a property of this bound, and the note says so for `2α = D`.

**The even-weight hypothesis is necessary, not technical.** This point is worth adding.
* For odd `L`, `Z̄` along a cycle has odd weight. Also `Z^{𝟙}` (all edges) commutes with every star and is a logical
  operator.
* `Z^{𝟙}` commutes with every `Z^N`, so its eigenvalue survives the noise exactly. One logical bit is kept.
* So "no code with an even-weight `Z`-logical" is the right scope. The parity of the even-weight coset is the obstacle
  to anything stronger.

## Gaps and wording points

1. **`λ ≤ π/4`, not every `λ > 0`.**
   * The step `(1 − 2π)² ≤ e^{−4π}` needs `π_ij ≤ 1/2` for **all** pairs, that is `g_ij ≤ π/4`. The size paragraph
     assumes `λ ≤ π/4`, but "What it shows" claims "every `λ > 0`".
   * For larger `λ` some nearby pairs have `π_ij > 1/2`, and some may be exactly `1` (`g = π/2`). Such a pair gives
     no suppression.
   * *Fix:* use `|1 − 2π| ≤ e^{−2 min(π, 1−π)}`, and keep in the cut only the pairs at distance
     `≥ d₀ = (4λ/π)^{1/α}`, where `g ≤ π/4`. For `|U| = k ≤ n/2` the cut still has at least `k(n/2 − O(d₀^D))` such
     pairs. So the same bound holds with `n/2 − O(d₀^D)` in place of `n/2`, which costs only a constant for fixed `λ`.
   * Alternatively, state the theorem for `λ ≤ π/4`. Larger `λ` is not the interesting regime anyway.
2. **The model of the library, and where the period sits.**
   * `RandomSigns.lean`: "the Hamiltonian of a period is `∑ s s', ε s s' g s s' O s s'` … The signs `ε s s' = ±1` are
     independent, uniform and new in every period".
   * `PairErrors` allows any commuting self-adjoint Pauli pair labels, with "The last period … on the data qubits
     only" (`stepPairs L 6`). `randomSignState` averages over `ε : Fin T × (Slot L × Slot L) → Bool`.
   * The note's model (`Z_iZ_j` on data in the data-idle period, nothing elsewhere) is one instance: `ZZ` labels in
     period 6 and `g = 0` elsewhere.
   * The library's pairs are **ordered** (`stepSet × stepSet`), with an independent sign for each order. That is
     harmless: set one order to 0, or note that the two orders give one pair error with probability `p₁(1 − p₂) + p₂(1 − p₁)`, `p_k = sin² g_k`.
   * The library's `random_sign_power_law_memory` assumes the upper bound `|g| ≤ lam (1 + d)^{−α}`. The failure
     instance `g = λ d^{−α}` satisfies it with `lam = 2^α λ`.
   * **The gap.** In the library's round the extraction periods (`k < 6`, with their own averaged pair noise) come
     before the data-idle period, so the theorem's "the noise period acts once, first" does not literally apply.
   * The argument extends. The extraction circuit and the averaged Pauli channels commute with conjugation by `Z̄ ⊗ 1`:
     `Z̄` commutes with the measured checks, and the `Z`'s it propagates to each check ancilla cancel in pairs. So the
     joint states before the data period satisfy `ρ_− = Z̄ ρ_+ Z̄`, and the proof goes through for mixed states with
     records.
   * *Fix:* add this paragraph. Then the theorem holds for the library's own `randomSignState` setting with `ZZ`
     labels.
3. **"Sharp".** The threshold side is in Lean only for the 2D toric code: `random_sign_power_law_memory`, `α > 1`, with
   small `lam`. So "`2α > D` … is sharp" is established for `D = 2` only. Say "for `D = 2`".
4. **NMB.**
   * Their eq. (14) reads `dλ*_α/dℓ = (D + z − dim[F_α]) λ*_α`. The note writes `(D + z − 2δ)`. NMB give the critical
     condition `D + z = 2δ` in the next sentence. Quote it as printed.
   * The question is quoted correctly: "An important question that remains open is if there is also a "lower critical
     dimension", namely a criterion for the impossibility of proving resilience".
   * "This answers, for this model, the 'lower critical dimension' question" is too strong. NMB ask it for their
     quantum bath with dynamics (`z`). This model has classical commuting couplings with fresh signs, so its averaged
     noise is stochastic and correlated.
   * *Suggested:* "gives the analogue of the lower critical dimension in a simple classical-sign model, where it
     coincides with the upper one".
   * The Ng–Preskill quotes are exact: eq. (36) `D + z < 2δ`, and "If it is not satisfied, then scalable quantum
     computing might still be possible, but our version of the threshold theorem does not guarantee it".

## Novelty

* The note claims no novelty for the argument ("I do not claim it is new"). That is the right stance. The argument is
  the standard one: an unsummable per-qubit flip probability randomizes every cut parity, with a Fourier bound.
* I found nothing that states it for this fresh-sign pair model. The closest are:
  * Fowler–Martinis (arXiv:1401.2466), who simulate power-law pair errors numerically;
  * NMB and Ng–Preskill, who leave the failure side open in the quantum-bath setting.
* My search was not exhaustive. It was a reading of NMB and Ng–Preskill, with no full literature search on correlated
  stochastic noise. Earlier work on spatially correlated Pauli noise, such as Klesse–Frank (PRL 2005) and
  Clemens–Siddiqui–Gea-Banacloche (PRA 2004), should be checked before the result is called new for the averaged
  model.
