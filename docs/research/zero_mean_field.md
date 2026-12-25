# Couplings with zero coherent mean field: the exponent `D/2`

Status: paper only, nothing in Lean. This continues `correlated_noise_exponent.md` §4.1–4.2. It
builds on what the library already has; checked against the branch `claude/tcount-lower-bounds-lean`
after the merge of `claude/eager-pasteur-1slsni`.

## 0. What the library already has (do not duplicate)

* **Worst case, same signs.** `power_law_no_memory` (`FT/Sweep/LongRangeFailure.lean`). For
  `α ≤ 2` in `D = 2`, every `λ > 0` and large `L`, there is pair noise with norms
  `≤ λ (1 + d)^(−α)` that no recovery corrects. Its construction is the fresh-ancilla mean field
  of `correlated_noise_exponent.md` §3.1, with a stronger conclusion. **So
  `FTQCLean/FT/LongRangeMeanField.lean` (commit efa12a70) duplicates it in substance.** It is
  more general only in being abstract and stated for any `D`. I missed the file because it is
  not on `main`; the module can be dropped.
* **Fresh random signs.** `local_decoders.md`, Statement 28 B, and `random_sign_memory` /
  `random_sign_power_law_memory` (`FT/Sweep/RandomSigns.lean`, in Lean). Pair terms
  `ε_{ss'} g_{ss'} P_s P_{s'}`, commuting within a period, with independent uniform signs that are
  new in every period. Averaged over the signs, the noise is exactly stochastic: `P_s P_{s'}` with
  probability `sin² g_{ss'}`. The memory works for every `α > 1 = D/2` and small `λ`. The note
  says: "For `α < D/2` a Fourier argument indicates failure", and "Not in Lean: … the failure for
  `α < 1`".
* **Quasi-static signs.** Statement 29: memory with ideal rounds in between (Prop. 1), and no
  local stochastic bound for `1 < α ≤ 2` (Prop. 2). Open with noisy extraction.
* **Classical Gaussian fields.** `gaussian_memory`: a threshold for every `δ > 0` (correlations
  `r^(−2δ)`).
* **Commuting quantum baths.** `commuting_bath_memory`, and the non-commuting Gaussian bath in
  `noncommuting_bath_proof.md` (paper).
* **Open there.** The uniform physical interaction `λ ∑ d^(−α) Z_a Z_b`
  (`old_open_problems_local.md`, item 1), quasi-static signs with noisy extraction, and the
  failure for `α < D/2`.

## 1. The model and its source

The model is that of Statement 28 B, restricted to the data qubits. Let `n` data qubits sit at
sites of a `D`-dimensional lattice, with distances `d_{ij} ≥ 1` and `d_{ij} ≤ d_max`. In one noise
period (the data-idle period of a round) the data evolve under
`H = ∑_{i<j} ε_{ij} g_{ij} Z_i Z_j`, `g_{ij} = λ d_{ij}^{−α}`, for unit time. The `ε_{ij} = ±1` are
independent and uniform, and new in every period. All other operations are arbitrary and
sign-independent: syndrome extraction, records, decoding, any recovery. The magnitudes are the
natural ones, all couplings present with one decay law, and the signs carry no information.
This is the "no coherent mean field" situation: the field `∑_j ε_{ij} g_{ij} Z_j` on qubit `i` has
mean zero and variance `∑_j g_{ij}²`, finite iff `2α > D`.

The quantities to compare with the sources:

* Ng–Preskill, arXiv:0810.4953v1, eq. (27): `ε² = C max_Loc ∫_{1,Loc} ∫_{2,All} |Δ̄(1,2)|`, and for
  critical baths eq. (36), `D + z < 2δ`. "If it is not satisfied, then scalable quantum computing
  might still be possible, but our version of the threshold theorem does not guarantee it."
* Novais–Mucciolo–Baranger, arXiv:quant-ph/0607155v2, eq. (14), printed as
  `dλ*_α/dℓ = (D + z − dim[F_α]) λ*_α`, with the critical condition `D + z = 2δ` in the next
  sentence, and
  "An important question that remains open is if there is also a "lower critical dimension",
  namely a criterion for the impossibility of proving resilience."

Here the pair-error probability is `π_{ij} = sin² g_{ij} ≈ λ² d^{−2α}`. With `z = 0` and
`2δ = 2α` this is the static analogue of their criterion: the threshold side (`2α > D`) is
`random_sign_power_law_memory`, and the other side is the theorem below.

## 2. Theorem (paper): no memory for `2α < D`

`local_decoders.md` says "a Fourier argument indicates failure"; this is that argument written
out. It is elementary, and close in spirit to standard dephasing arguments; I found no statement
of it for this model, but I do not claim it is new.

**Averaging.** The terms commute and `(Z_iZ_j)² = 1`. So for fixed signs the period is
`∏_{i<j} (cos g_{ij} − i ε_{ij} sin g_{ij} Z_iZ_j)`, and the average over `ε_{ij}` of each factor's
action is `ρ ↦ cos² g ρ + sin² g Z_iZ_j ρ Z_iZ_j` (Statement 28 B). Since the signs of different
periods are independent, the averaged process is the composition of the averaged periods. The
averaged noise period is therefore `ρ ↦ E_N[Z^N ρ Z^N]`. Here `N = ∑_{i<j} X_{ij} (e_i + e_j)` in
`𝔽₂^n`, the `X_{ij}` are independent Bernoulli(`π_{ij}`), and `π_{ij} = sin² g_{ij}`. `N` is
supported on the even-weight space `V`.

**Lemma (Fourier).** Let `π_min = min_{i<j} π_{ij} ≤ 1/2`. Then the total variation distance
between the law of `N` and the uniform law on `V` is at most `½ √η`, where
`η = exp(n e^{−2 n π_min}) − 1`.

*Proof.* The characters of `V` are `x ↦ (−1)^{u·x}`, `u ∈ 𝔽₂^n / ⟨𝟙⟩`. By Parseval on `V` and
Cauchy–Schwarz, `‖μ − ν‖₁ ≤ (∑_{[u] ≠ 0} |E(−1)^{u·N}|²)^{1/2}`. By independence,
`E(−1)^{u·N} = ∏_{i<j : u_i ≠ u_j} (1 − 2π_{ij})`. Hence
`|E(−1)^{u·N}|² ≤ exp(−4 cut(U))`, with `U = supp u`, `cut(U) = ∑_{i∈U, j∉U} π_{ij}` and
`(1−2π)² ≤ e^{−4π}` for `0 ≤ π ≤ 1/2`. Choose the representative with `|U| = k ≤ n/2`. Then
`cut(U) ≥ k (n − k) π_min ≥ k n π_min / 2`, and
`∑_{[u]≠0} |…|² ≤ ∑_{k ≥ 1} C(n,k) e^{−2 k n π_min} ≤ (1 + e^{−2nπ_min})^n − 1 ≤ η`. ∎

**Theorem.** Let the code have an `X`-type logical operator `X̄ = X^x` and a `Z`-type logical
`Z̄ = Z^y` that anticommutes with it, with `y` of even weight (the toric code on an `L × L` torus
with `L` even, `Z̄` along a cycle). Let `ψ_±` be the `±1` eigenstates of `X̄` in the code space, so
`ψ_− = Z̄ ψ_+` up to phase. Suppose the noise period above acts once, after which any
sign-independent channel follows (records, decoder, recovery `R`, later averaged noise periods).
Then the two outputs, averaged over the signs, satisfy `‖ρ_+ − ρ_−‖₁ ≤ 2√η`, and for every
recovery
`max_± TD(R(ρ_±), ψ_±ψ_±†) ≥ (1 − √η)/2`.

*Proof.* The averaged state after the noise period is `E[Z^N ψ_± ψ_±† Z^N]`.
`Z^N ψ_− = Z^{N + y} ψ_+` up to phase, and `N + y` is uniform on `V` when `N` is, because `y ∈ V`.
So each averaged state is within trace norm `2 TV(N, unif_V) ≤ √η` of
`E_{unif_V}[Z^M ψ_+ ψ_+† Z^M]`. Channels do not increase the trace norm. Since
`TD(ψ_+, ψ_−) = 1`, the triangle inequality gives the bound. ∎

**Size.** With `sin x ≥ 2x/π` on `[0, π/2]` and `λ ≤ π/4`,
`π_min ≥ (4/π²) λ² d_max^{−2α}`. If `n ≥ c d_max^D` (data at positive density), then
`n π_min ≥ (4c/π²) λ² d_max^{D−2α}`. So `η ≤ ε'` as soon as
`2 n π_min ≥ log n + log(1/log(1 + ε'))`, i.e. for
`d_max^{D−2α} ≳ (π²/(8cλ²)) (D log d_max + log(1/ε'))`. This holds for all large systems when
`2α < D`, for every `λ ≤ π/4`. For the toric code (`D = 2`, `n = 2L²`, `d_max ≤ L`) with `α < 1`,
`L^{2−2α} ≥ (π²/(16 λ²)) (log(2L²) + log(1/log(1 + ε')))` suffices.

**Quenched form.** `TD(ψ, E_ε ρ_ε) ≤ E_ε TD(ψ, ρ_ε)` (convexity). So the theorem implies that,
for every recovery, one of `ψ_±` has expected trace distance at least `(1 − √η)/2` over the signs.
Hence it is at least `(1 − √η)/4` with probability at least `(1 − √η)/4`.

**The range of `λ`** (referee point 1). The step `(1 − 2π)² ≤ e^{−4π}` needs `π_ij ≤ 1/2` for
every pair, so the argument as written needs `λ ≤ π/4` for the couplings `g = λ d^{−α}`. For larger
`λ`, either keep in the cut only the pairs at distance `≥ d₀(λ)` (this costs a constant), or, as
in the Lean, take the couplings `g = min(λ, 1/2) (1 + d)^{−max(α, 0)}`. These lie in the class
`|g| ≤ λ (1 + d)^{−α}` of the threshold theorem, so the converse holds for every `λ > 0` in the
sense of that class.

**Even weight is necessary** (referee). For odd `L`, a `Z̄` along one cycle has odd weight, and
`Z^𝟙` (all edges) is a logical operator that commutes with every `Z^N`. Its eigenvalue survives the
noise exactly, so one logical bit is kept. The Lean uses `Z̄` along a loop of both windings, which
has weight `2L`. The pair of states `ψ, Z̄ψ` it uses is therefore not protected for any `L`.

**What it shows.** For random-sign (zero mean field) pair couplings with fresh signs, for `D = 2`
the threshold side `2α > D` (`random_sign_power_law_memory`, in Lean only for the 2D toric code) is
sharp. For `2α < D`, no code with an even-weight `Z`-logical, no decoder and no recovery survives
even one noise period on large systems. In a simple classical-sign model, this is the analogue of
the "lower critical dimension" question of Novais–Mucciolo–Baranger; there it coincides with the
upper critical dimension at `2α = D`, away from the marginal case. NMB ask the question for a
quantum bath with dynamics (`z`), which this model does not have.

**Prior work** (checked from the abstracts only). J. P. Clemens, S. Siddiqui and
J. Gea-Banacloche, Phys. Rev. A 69, 062313 (2004), find for concatenated CSS codes a threshold that
depends on the correlation strength and goes to zero for perfect correlation. R. Klesse and
S. Frank, arXiv:quant-ph/0505153, find that spin-boson correlations strongly hamper CSS codes. In
neither abstract did I find a power-law exponent criterion or a converse of this form.

**What it does not show.**

* `2α = D` exactly. The cut bound uses only `π_min ≈ λ² d_max^{−D}`, so `n π_min` stays bounded.
  The per-qubit sum `∑_j π_{ij} ≈ λ² log d_max` diverges, which suggests failure, but large sets
  `U` are not controlled. Open. Tried: for `|U| = k`, `cut(U) ≈ c k λ² log L`, so the union bound
  gives `∑_k L^{k(D − 4cλ²)}`, which diverges for small `λ`; single qubits are dephased only like
  `L^{−2cλ²}`. A proof would need the logical structure, not total dephasing.
* Quasi-static signs (Statement 29). The averaged process is no longer a composition of averaged
  periods. If the noise acts in one period only, the theorem applies unchanged, since only one
  period's signs occur; that is a choice of couplings, not the natural all-period interaction.
* Equal signs (the physical `λ ∑ d^{−α} Z_aZ_b`, `old_open_problems_local.md` item 1). There the
  field has a nonzero coherent part on the code state, and the averaging step fails.
* Quantum baths with non-commuting couplings (Ng–Preskill's setting). Here the couplings commute
  within a period.

## 3. Lean

`FTQCLean/FT/Sweep/RandomSignFailure.lean` (about 850 lines) proves the theorem for the toric code
(`D = 2`) in the model of `random_sign_power_law_memory`:

* `random_sign_no_memory`: for every `lam > 0`, `α` and `L ≥ 2`, the terms `Z_s Z_{s'}` with
  `g = min lam (1/2) (1 + d)^(-max α 0)` (in the class `|g| ≤ lam (1 + d)^(-α)`), and two orthogonal
  code states `ψ`, `Z̄ψ` (`Z̄` a loop of both windings, weight `2L`): after one averaged data
  period the trace distance is at most `η_L`. For every positive trace-preserving recovery, one input
  ends at trace distance at least `(1 - η_L) / 2`.
* `tendsto_eta_zero`: `η_L → 0` for `α < 1`.

In place of Parseval, the proof bounds the trace norm by the sum of the norms of the entries. That
gives `η = 2((1 + q)^m - 1)` instead of `√η`. The statement is about one period applied to a code
state, followed by a recovery. It is not stated for the full circuit of `randomSignState`.

**The full circuit** (referee point 2, not in Lean). In the library's round, extraction, with its
own averaged noise, comes before the data period. Extraction and the averaged `Z`-type channels
commute with conjugation by `Z̄ ⊗ 1`. `Z̄` commutes with the measured checks, and the `Z`'s it
propagates to each check ancilla cancel in pairs. So the joint state of data and records before
the data period satisfies `σ_− = Z̄ σ_+ Z̄`. The entrywise bound works for any mixed state σ, since
`|σ_{ab}| ≤ (σ_aa + σ_bb)/2`. The rest of the circuit is a channel, so the bound carries over to
`randomSignState` with records. In Lean this needs three things:
- the `Z̄`-covariance of the noisy extraction round at the matrix level, from `layer_pauli`,
  `readK_pauli` and `faultyOperator_eq` in `ToricPropagation.lean`;
- the mixed-state form of `traceDistance_periodAverage_le`;
- the channel form of the later rounds (`Preserves`).
My estimate is 400–600 more lines.
