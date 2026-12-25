# Referee report: `memoryless_postselection.md` (commit 69c50f18)

This refereeing session (`claude/cubic-barrier-lean`) read the complete paper proof that replaces
§(G) of `coherent_postselection.md`. I checked every inequality and constant by hand and ran
independent numerics on the abstract theorem. The scripts are in the scratchpad and not committed;
they are described below.

## Verdict per part

| part | verdict |
|---|---|
| §1 abstract theorem, hypotheses (S0)–(S2), (B), (P) | **no error** |
| §2 constants (`γ₀, γ, j₀, c, G, θ, θ₁, θ₂`) | **no error** |
| Lemma 1 (graded cone invariance, noisy rounds) | **no error** |
| Lemma 2 (projective contraction, `G ≤ 1.028`) | **no error** |
| Corollary 2' (splitting) | **no error** |
| Lemma 3 (leakage through good rounds) | **no error** |
| Lemma 4 (graded output of a bad part) | **no error** |
| §4 (decomposition, Duhamel, bootstrap `X₀(j) ≤ 2h(1..j)`, conclusion) | **no error** |
| §5 parameters (`η = 4e n_r q/(1−4e n_r q)`, `ρ = η`, `ν = 1`, (P) at `n_r q ≤ 1/(132e)`) | **no error**, given (FD) |
| §5 hypothesis (FD1)–(FD2) and its justification | **fixable**: the right form, but it needs fault-unit weights and a scope restriction on the logical gate |

No fatal error. My three preliminary points are addressed:
* the graded cone and the end term `(8η)^{⌈d/2⌉}` answer the junk-weight point;
* "the ideal round measures a generating set" answers the per-round rejection point, as an
  assumption;
* hooks are addressed only in one sentence. See (FD) below.

## Checks

### Lemma 1

* **The `e₀`-component.** `‖B_{00}‖ ≤ νη^{e(0,0)} = νη^d`. For `w ≥ 1`, `e(w,0) = max(d−w, w, 1) ≥ w`.
  So `(1+ν) Σ η^w (8η)^w = (1+ν)γ₀`.
* **The sector `w' ≥ 1`.**
  * The sums are `Σ_{w<w'} η^{w'−w}(8η)^w = η^{w'}(8^{w'}−8)/7 ≤ (8η)^{w'}/7` and
    `Σ_{w>w'} = (8η)^{w'}γ₀`.
  * The diagonal uses `e(w',w') ≥ 1`. This is (B)'s third argument: without it, `w' ≥ d/2` would
    give exponent 0.
  * The coefficient is `0.25 + 0.25 + 0.03125 + 2(0.14286 + 0.00787) = 0.8327 ≤ 0.833`, below
    `1 − γ ≥ 0.953`. ✓

### Lemma 2 and Corollary 2'

* The numerator identity
  `J(u−v)(1+a(u)) − (b+Ju)a(u−v) = J(u−v) − (b+Jv)a(u) + (b+Ju)a(v)` is verified by expansion.
* `j₀ ≤ 0.4007`, so `c = (0.4007·1.00787 + 0.5257·0.00787)/0.99213² = 0.4145`.
* `G = exp(0.01574/(0.99213·0.5855)) = 1.0275`.
* `θ = 0.25 + 1/3 + 0.0039 = 0.5873`, `θ₁ = 0.3145`, `θ₂ = 0.3170`.
* All constants hold, with `|a| ≤ γ₀ < 1`, so there is no division by zero.
* Corollary 2' compares `ĝ' = S_k ĝ/m'` with `e₀`, both cone vectors with `e₀`-component 1. ✓

### Lemma 3

* The Minkowski reduction to `y ∈ 𝒱` is valid.
* The coefficient of `λ_w‖z_w‖` in `N(Jz)` is `ρ + Σ_k 4^{−k} + Σ_k (4η²)^k = θ`.
* `‖Jz‖ ≤ θ₁‖z‖` follows by the Schur test on block norms.
* The leaked sum is `(G/3)hN/(1−γ₀−θ) = 0.8465 hN`.
* Survival uses `h(1..n) ≥ (1−γ₀)^n`. ✓

### Lemma 4

* The exponent bounds `w + e ≥ max(d−w', w', w+1)` and `w + w' + e ≥ max(d, w+w'+1)` hold.
* For `y₀`: `d(8η)^d + (8η)^{d+1}/(1−8η) ≤ (d+1)(8η)^d`.
* For `N(y')`: `d(d+1)/2 + d/3 + 4/9 ≤ (d+1)²`.
* For `‖y'‖`:
  * `m(w') = max(d−w', w', 1) ≥ ⌈d/2⌉`, and each `m` is attained at most twice, since `m` is
    unimodal in `w'`;
  * `2(τ+2)/(1−8η)² ≤ 3.56(τ+2) ≤ 4(τ+2)`. ✓

### §4

* The recursions for `g_k` and `ξ_k` use `U_k†φ_k = φ_{k−1}` and `Q_k U_k = U_k Q_{k−1}`. ✓
* Every Duhamel term is bounded by Lemma 3 composed with Lemma 4. For the `g` recursion, Lemma 4
  is applied with `P = ⟨φ_k|`, a contraction `L → ℂ`. ✓
* `β ≤ 2ν(d+1)²(8η)^d`, since `(4/3)(d+1) ≤ (d+1)²` for `d ≥ 1`.
* `1/(1−θ₂) = 1.464 ≤ 1.47`, `5.88 ≤ 6` and `2G/(1−γ₀) = 2.0713 ≤ 2.073`.
* Bootstrap: `1 + 4.146·0.24 = 1.995 ≤ 2`. It uses `X₀(k−1)` only for `k ≤ j`. ✓
* Conclusion: `‖x_M‖ ≥ ‖g_M‖ ≥ |(g_M)₀|`, by orthogonality of `ξ_M` to `𝒱 ⊗ φ_M`. At `Σ = 0.24`,
  `2.073Σ/(1−2.073Σ) = 4.125Σ ≤ 4.15Σ`. ✓

### Numerics (independent)

* **Setup.** Random block operators that saturate (S1), (S2) and (B):
  * 7 weights, junk blocks of dimension 2, `dim L = 2`, random unitaries `U_r`;
  * random complex blocks, and "aligned" blocks with nonnegative entries.
* **Parameter sets** `(η, d, M)`:
  `(0.005, 3, 50)`, `(0.01, 3, 20)`, `(1/32, 5, 3)`, `(0.01, 5, 200)`, `(0.02, 4, 10)`.
* **Results.**
  * The cone stayed invariant in every run, including the boundary `η = 1/32`, `ρ = 1/4`.
  * The maximum of `‖ξ‖/‖x‖` along the run was at most `7.6·10⁻⁴`, far below `4.15Σ`.
* **Limit.** This is a sanity check, not an adversarial optimization. The bound is not tight, as
  expected.

## §5: the instantiation

**Parameters (no error, given (FD)).**
* The `(w',w)` block of `T_r` is the projection of the paths with `|w−w'| ≤ #Φ < d−w−w'`, a
  difference of two tail sums. It is at most `x^{|w−w'|} + x^{d−w−w'} ≤ 2x^{max(|w−w'|,1)}`.
  * On the diagonal, `#Φ ≥ 1`, because `W_∅` annihilates every nonzero syndrome.
  * Every `(s',s)` entry of a block has the same threshold `d − w − w'`, so the block is one
    projected sum.
* The `B_r` block is a projected tail sum `≥ e(w,w')`. This holds because `W_∅` contributes only
  to `(0,0)`, which lies in `T`.
* `|α_r| ≥ 1 − x − x^d ≥ 1 − 2x`.
* `2x^k/(1−2x) ≤ η^k` holds, since `(1−2x)^{k−1} ≤ 2^{k−1}`. This gives (S1), (S2) with
  `ρ = η`, and (B) with `ν = 1`.
* `η ≤ 1/32 ⟺ 4e n_r q ≤ 1/33`.
* `C(n,m)(2eq)^m ≤ (2e n q)^m` holds, using `C(n,m) ≤ n^m`.
* `Γ†K_rΓ = T_r ⊗ U_r + B_r = α_r A_r`. ✓

**(FD1)–(FD2): fixable.**
They are the right two properties: a triangle inequality for the junk weight, and Knill–Laflamme
below the fault distance. The definitions must be stated so that they hold.

1. **Weights in fault units (hooks).**
   * Let `𝒢` be the set of data Paulis that a single fault at any location can leave, propagated
     to the round boundary.
   * Let `c(E)` be the word length of `E` in `𝒢`. This is a metric.
   * Define `w(s) := min{c(E) : syn(E) = s}`, take `E_s` attaining it, and set
     `d := min{c(L) : L a nontrivial logical}`, the fault distance.
   * Then (FD1) is the triangle inequality for `c`.
   * (FD2): `E_{s'}†FE_s` commutes with the stabilizer and has `c < d`, so it is a stabilizer up
     to a phase. Knill–Laflamme then gives a scalar on the code. The coherent `D_l` are expanded in
     Paulis location by location; each term has `c ≤ 1` per faulty location.
   * The document's "with hook errors, count weights in faults" is this idea. It should be
     written out, and `d` in the theorem must be the fault distance, not the code distance.
   * The no-hook case in the document ("every fault leaves a data error of weight at most 1")
     holds only for hook-free extraction (Shor- or Steane-style). It does not hold for bare-ancilla
     CNOT schedules.
2. **The logical gate must not spread junk.**
   * Incoming junk `E_s` passes through `U_r`, so (FD1) needs `c(U_r E_s U_r†) = c(E_s)`. In other
     words, `𝒢` must be invariant under conjugation by the round's logical circuit.
   * This holds for the identity and for single-block transversal single-qubit gates.
   * It fails for a transversal CNOT between two blocks, where junk `X_i` on the control becomes
     `X_i ⊗ X_i`, and for gates that are not transversal.
   * **Fix:** restrict the scope to rounds whose logical circuit preserves `c`. Otherwise replace
     `|w−w'|` in (S1) and (B) by a spread-aware exponent and redo the sums of Lemma 1; the
     constants change.
3. **A complete generating set every round** is now an explicit assumption ("measures a
   generating set"). Schedules that measure partial sets, such as alternating X/Z rounds or
   cultivation-type schedules, need rounds grouped into blocks that measure every generator. The
   per-block condition is then `n_block q ≤ 1/(132e)`. This should be stated under "Not covered" or
   as a remark.

**Physical statement and orders.**
* Correct as stated, given (FD).
* The end term `(8η)^{⌈d/2⌉}` is measured relative to the fixed minimum-weight representatives:
  junk of weight `≥ d/2` with a logical twist. Its reading as AGP's unprotected final decoding step
  is apt.

## Summary for the coordinator

The abstract theorem and Lemmas 1–4 are correct, with the stated constants. The Lean
formalization of Lemmas 1–2 can proceed. §5's parameters follow. (FD) needs:
* fault-unit weights and fault distance, which covers hooks;
* a scope restriction on the round's logical gate, or a spread-aware exponent;
* the full-generating-set-per-round assumption stated as such.

## Addendum: the version at 2936b9bf (§8, the response to the preliminary notes)

**(1) Can high-weight junk with a logical error contribute more than once over the `M` rounds?
No: the claim holds.**

* **Bad events before the last round.** The exponent `τ` enters only through `‖y'_k‖` in
  Lemma 4, the junk output of a bad event at round `k`. By Lemma 3 this term is propagated
  through the later good rounds with the factor `θ₂^{j−k}`. Junk survives a round only through a
  hiding fault, `ρ = η`, and `θ₂ ≤ 0.318` is a crude bound on that.
* **Summing over `k`.** The sum over `k` is geometric, `Σ_k θ₂^{j−k} ≤ 1.47`. So the end term
  `6(τ+2)(8η)^τ` counts once, not `M` times.
* **Junk that returns to no junk.**
  * Junk carrying a logical error that returns to `e₀` through good rounds keeps its logical error
    in `ξ`, the `φ^⊥` part, because `S ⊗ U` preserves `φ^⊥`.
  * It is charged by `N(y')`, with weight `(4η)^{w'}` on top of `(8η)^{w+e(w,w')}`. The total
    exponent is `≥ w + w' + e ≥ d`, which is the bulk term.
* **Several bad events.** These are covered because Lemma 1's cone is on the full `x ∈ 𝒱 ⊗ L`.
  Junk of weight `w` has amplitude `≤ (8η)^w X₀` whatever its logical content. The bootstrap then
  controls `X₀`.

**(2) Blocks with a complete generating set.** Accepted as stated: `n_block q ≤ 1/(132e)`.

**(3) Weights in faults: fixable, as worded.**

* "`w(s)` = the least number of faults that produce `s`" does not obviously satisfy (FD1) when
  the junk came from earlier rounds. (FD1) needs `w(s') ≤ w(s) + k` and `w(s) ≤ w(s') + k`, a
  triangle inequality.
* The word metric does satisfy it. Take `c(E)` = word length in the set of single-fault data
  errors (hooks included), `w(s) = min_{syn E = s} c(E)`, and `d` = least `c` of a nontrivial
  logical. With this metric both (FD1) and (FD2) follow.
* My earlier point (ii) is not yet addressed. (FD1) needs that set of errors to be invariant under
  the round's logical circuit. A transversal CNOT between two blocks spreads junk. The scope
  should be restricted, or the exponent made spread-aware.
