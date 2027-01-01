# DKLP on a finite torus: ML failure as partition functions, Nishimori's inequality, a rigorous threshold bound

Plan, written before the Lean work.

## What the library has

`FTQCLean/Codes/Quantum/Toric/Hamiltonian.lean` already proves (Gottesman 2026 draft, §17.4):

* `Toric.cosetProb_eq_rbimPartition`: under independent phase flips of probability `p`, the probability of
  the class `e + C_Z` equals `½ (p(1−p))^{n/2} · Z_{K_p}(e)`. Here `Z_K(e)` is the random-bond Ising
  partition function on the dual lattice, with couplings `(−1)^{e_q}`, and `K_p = ½ log((1−p)/p)`.
* `Toric.cosetProb_le_cosetProb_iff`: ML class comparison is partition-function comparison.

`FTQCLean/Stabilizer/Decoding/MLDecoding.lean` has the abstract coset decoding theory: `succProb`,
`IsMaxLikelihood`, and `succProb_le_of_isMaxLikelihood` (ML is at least as good as any decoder).
`FTQCLean/Stabilizer/ErrorStructure/Erasure/CSSCleaning.lean` has `CSSCode.xCount_add_zCount_compl`.

## Part (1): the finite-torus identities (budget 600 lines × 1.5)

Let `ℓ₁, ℓ₂` be the two dual winding loops (`Toric.dualLoops`), and `Λ = {0, ℓ₁, ℓ₂, ℓ₁+ℓ₂}`. Each syndrome
fibre is the disjoint union of the four classes `e + λ + C_Z`, λ ∈ Λ.

1. **Failure as domain-wall ratios.** For every decoder `Q` (a correction for each syndrome), and with
   `n = 2L²`:

       P_fail(Q) = E_e [ Σ_{λ≠0} Z_{K_p}(Q_{σe} + λ) / Σ_λ Z_{K_p}(Q_{σe} + λ) ].

   For ML this is `E_e[1 − max_λ Z(e+λ)/Σ_λ Z(e+λ)]`. Equivalently, it is `1 − E_e[1/(1 + Σ_{λ≠0} e^{−ΔF_λ})]`,
   where `ΔF_λ = −log(Z(e*+λ)/Z(e*))` is the domain-wall free energy relative to the ML class `e*`.
2. **Exact domain-wall identity (Nishimori gauge).** For every λ, `E_e[Z_{K_p}(e+λ)/Z_{K_p}(e)] = 1`.
   By Jensen, the mean domain-wall free energy is nonnegative, `E_e[−log(Z(e+λ)/Z(e))] ≥ 0`. Both hold
   exactly at every `L`.
3. **Nishimori's inequality, decoding form.** For `K' ∈ (0, ∞]`, let `D_{K'}` be any decoder that picks
   in each fibre a class maximizing `Z_{K'}`. At `K' = ∞` this is the minimum-energy (minimum-weight
   class) decoder. Then `P_succ(D_{K'}) ≤ P_succ(D_{K_p}) = P_succ(ML)`. In decoding form this is Bayes
   optimality plus the identification `argmax Z_{K_p} = ML` from (1). I will say so in the docstring.
   It is the decoding analogue of Nishimori 1993 (optimal decoding temperature), not of his 1981
   correlation inequality.
4. **Nishimori's correlation inequality, thermodynamic form, finite torus.** For faces `f, g` and any `K`:
   `[⟨σ_f σ_g⟩_K] = [⟨σ_f σ_g⟩_{K_p} ⟨σ_f σ_g⟩_K]`, hence `|[⟨σ_f σ_g⟩_K]| ≤ [|⟨σ_f σ_g⟩_{K_p}|]`.
   Here `[·]` averages over `e` with `errorProb p`. The proof is a gauge transformation `e ↦ e + ∂τ`.
   This is the exact finite-volume statement behind "the ferromagnetic boundary below the Nishimori point
   is vertical or reentrant". The infinite-volume phase-diagram statement is not proved here: it needs a
   definition of order in the limit, and I will not claim it.

Estimate: 1 ≈ 150 lines, 2 ≈ 80, 3 ≈ 80, 4 ≈ 200. Total ≈ 510.

## Part (2): research tail, a rigorous explicit upper bound on the ML threshold

**Claim.** For every `L ≥ 2`, every `1/4 ≤ p ≤ 1/2` and every decoder (ML included), the toric code under
independent phase flips fails with probability at least `1/4`. Hence the ML threshold is at most `1/4`.

Proof, in three finite steps, none needing percolation limit theorems:

* **(a) Degradation monotonicity.** In general (any `V = ι → F2`, any `S ≤ N`), `P_succ^{ML}(p)` is
  nonincreasing on `[0, ½]`. Flip noise of rate `p'` is the sum of independent flips of rates `p` and `r`,
  with `1−2p' = (1−2p)(1−2r)`. A genie that reveals the `r` part cannot hurt, and with that part revealed the
  best achievable is `P_succ^{ML}(p)`.
  Step: `max_c Σ_{e₂} ≤ Σ_{e₂} max_c`.
* **(b) Erasure genie at `p = 1/4`.** Flip noise of rate `1/4` is the uniformly random subset `E`
  (each qubit with probability ½) followed by uniform flips on `E`. Suppose a nontrivial logical `ℓ ∈ N∖S`
  is supported in `E`. Then `e ↦ e + ℓ` pairs the classes of each syndrome with equal conditional weight,
  so the decoder succeeds with conditional probability at most ½. Hence
  `P_fail ≥ ½ · 2^{−n} #{E : E supports a nontrivial logical}`.
* **(c) Self-duality counting.** By cleaning, `xCount E + zCount Eᶜ = 2`: if `E` supports no nontrivial
  logical of the noise type, then `Eᶜ` supports one of the other type. The half-cell translation of the
  torus (the edge relabelling `Toric.Extraction.CircuitDual.physical`) swaps the two types. So
  `E ↦ dual(Eᶜ)` injects the bad sets into the good ones, and `#{E supports a logical} ≥ 2^{n−1}`.

Together: `P_fail ≥ ½ · ½ = ¼` at `p = 1/4`, and by (a) at every `p ∈ [1/4, 1/2]`.

Remarks.
* The bound is "erasure threshold / 2". Bond percolation on the square lattice (`p_c = ½`, Kesten 1980)
  makes the erasure threshold ½. The Lean proof uses only exact self-duality at `L` finite, not Kesten.
* Sharper statements that would need percolation theory are not attempted. One example: `P_fail → ½`
  for `p > 1/4`.
* For comparison: numerics give `p_c ≈ 0.109` (Nishimori point). See the literature check below for the
  best rigorous bounds.

Estimate: (a) ≈ 150 lines, (b) ≈ 150, (c) ≈ 150 (the duality map is the main cost).

## Literature check

Checked by web search. Some sources were seen only through abstracts or quotations (marked †).

* **Rigorous ML-threshold upper bounds.** I found none that states an explicit value for the toric code.
  * Kovalev–Prabhakar–Dumer–Pryadko (PRA 97, 062320 (2018), Thm 3) proves `K_max − K*_max ≥ R ln 2`.
    At `R = 0` the paper says in words that this gives the self-dual point as an upper bound. That
    corresponds to `1 − 2p = √2 − 1`, i.e. `p ≈ 0.293`, but the paper does not state it as a theorem.
  * Horiguchi–Morita (J. Magn. Magn. Mater. 1983)†: no ferromagnetic order on the ±J square lattice for
    `p > 1 − 1/√2 ≈ 0.293`. This concerns order, not decoding.
  * The hashing value 0.11 is not rigorous for zero-rate codes (Kovalev–Pryadko, QIC 15 (2015)).
* **Rigorous lower bound.** DKLP §V: `p(1−p) < 1/(4μ²)`. With the rigorous `μ ≤ 2.679` this gives
  `≈ 0.036`.
* **Nishimori 1981 inequality.** An exact finite-volume gauge identity; Kovalev–Pryadko 2015 use it as
  rigorous. "Vertical or reentrant" is rigorous only as "no order for `p > p_N`".
* **Kitatani 1992 (verticality).** Rests on an unjustified "appropriate condition" (WHP 2003).
* **Numerics.** Reentrant: `p_c(T=0) ≈ 0.103 < p_N ≈ 0.1094` (WHP 2003; Amoruso–Hartmann 2004;
  Thomas–Katzgraber 2011).
* **Nishimori 1993 (JPSJ 62, 2973).** Decoding at `T_p` is optimal; rigorous, by a Bayes/gauge
  argument.
  * For quantum codes, "decoding at `T ≠ T_p` is suboptimal" is stated without proof (KP 2015,
    KPDP 2018).

**Consequence for part (2).** If the argument above holds up in Lean, `p_c ≤ 1/4` is the best explicit
rigorous upper bound on the toric ML threshold among the sources found (previous best: `0.293`, implicit).
The ingredients are elementary: BSC as a degraded BEC, and self-duality. The bound may be folklore; I
claim only "not found in the literature checked".

**Simplification of (a).** ML is not needed. Write noise of rate `p' ≥ 1/4` as `e₁ + e₂` with
`e₁ ~ 1/4`. For each fixed `e₂`, the shifted decoder `Q'_s = Q_{s+σe₂} − e₂` acts on `e₁`. So
`P_succ(Q, p') = Σ_{e₂} P_r(e₂) P_succ(Q', 1/4) ≤ 3/4` by (b) and (c), for every decoder `Q`.

## Not attempted

* The infinite-volume phase boundary below the Nishimori point (vertical or reentrant): no rigorous
  route found. Item 4 is the exact finite-volume input.
* Any ML-threshold upper bound below `1/4`.

## Status (Lean, done)

Part (1): `FTQCLean/Codes/Quantum/Toric/Nishimori.lean` (439 lines).
* `Toric.one_sub_succProb_eq`: failure as domain-wall ratios.
* `Toric.sum_errorProb_mul_rbimPartition_div`, `Toric.sum_errorProb_mul_log_le`: the domain-wall identity
  and the nonnegative mean domain-wall free energy.
* `Toric.isRBIMMax_iff_isMaxLikelihood`, `Toric.succProb_le_of_isRBIMMax`: decoding at the Nishimori
  temperature.
* `Toric.nishimori_corr_eq`, `Toric.abs_nishimori_corr_le`: Nishimori's identity and inequality on the
  finite torus.

Part (2): `FTQCLean/Codes/Quantum/Toric/MLThreshold.lean` (about 360 lines).
* `Toric.succProb_le_three_quarters`, `Toric.one_fourth_le_one_sub_succProb`: for every `L ≥ 2`, every
  `p ∈ [1/4, 3/4]` and every decoder (which may depend on `p` and `L`), `P_fail ≥ 1/4`.
* `Toric.one_fourth_le_wrong_class`: the same bound, stated as the wrong-class partition-function ratio
  of (1)(i).
* General pieces, in `CosetDecoding`:
  * `flipProb_quarter`: flip noise as erasure plus random fill.
  * `two_mul_sum_succ_le`: the erasure genie.
  * `succProb_quarter_le`.
  * `succProb_le_of_quarter`: degradation.
* Toric piece: `Toric.card_supportsLogical`, self-duality counting via cleaning.

## Comparison with the erasure threshold, and why capacity bounds do not apply

* **Erasure route.** The toric code corrects erasures up to the bond-percolation threshold 1/2
  (Stace–Barrett–Doherty, PRL 102, 200501 (2009)). Flip noise of probability `p` is a degraded erasure
  of probability `2p`. Together with Kesten's theorem this gives `p_c ≤ 1/4` asymptotically, by the
  same degradation. The part claimed here, as "not found in the sources checked", is the
  finite-`L`, every-decoder bound `P_fail ≥ 1/4`. It is proved from exact self-duality, with no
  percolation limit theorem.
* **No-cloning / capacity.** These bounds do not apply. The phase-flip channel is degradable, with
  quantum capacity `1 − h(p) > 0` for `p ≠ 1/2`, so it gives no code-independent obstruction. Indeed a
  zero-rate code family can tolerate `p` up to 1/2 against flips of one type: the repetition code does.
  The bound is specific to the toric code, through its 2D self-duality.
