# Postselected detection rounds under memoryless coherent noise: multiplicative control (paper proof)

Status: complete paper proof, 2026-12-25, written for refereeing. Not in Lean. It replaces the
sketch of section (G) of `coherent_postselection.md`. Corrections to that sketch are listed in §7.

**Result in one line.** Take one postselected unit of `M` detection rounds of a code under coherent
noise **without a bath**. The accepted output is wrong, relative to its own norm, by at most
`4.15 (2M(d+1)²(8η)^d + 6(τ+2)(8η)^τ)`, where `τ = ⌈d/2⌉` and `η ≈ 4e n_r q` is a per-round
amplitude. This holds for every `M`. There is no division by the acceptance probability, which
may be exponentially small in `M`. It needs `n_r q ≤ 1/(132e) ≈ 1/360` per round.

Scope: one level (no concatenation), fixed local fault operators (adversarial but fixed in
advance), no bath. Large per-round amplitude is not covered.

**Assumptions of the instantiation** (§5, §9; the referee's fixes, `referee_postselection_G.md`):
* **(A1)** Every round, or block of rounds, measures a complete generating set of the stabilizer.
  Alternating or partial schedules must be grouped into such blocks.
* **(A2)** The round's logical circuit preserves the fault-unit weight. This holds for memory or
  detection rounds and for single-block transversal single-qubit gates. Transversal `CNOT`s
  between blocks and non-transversal gates are out of scope.
* **(A3)** `d` in the statement is the round's fault distance `d_f` of §9 (word length in
  single-fault data errors, hooks included), not the code distance.
  * It is **record-blind**: flags do not raise it. A record-aware version is open.
* Rounds are Clifford circuits.

**Lean.** `FTQCLean.FT.Postselection.MemorylessPostselection.memoryless_bound` proves the
abstract theorem of §1, with the Lean constants below. It is stated in the interaction picture:
the logical unitaries are absorbed into the bad parts, and the ideal logical state is a basis
vector. The instantiation (§5, §9) stays on paper.

**Lean constants.** The constants in this note are the paper's. The checked ones are coarser:
* `γ₀ = 1/127`;
* `G = exp(2/63) ≤ 63/61`;
* `θ₂ = 1/3`;
* leak constant `1`;
* `c₁ = (127/126)(63/61)`;
* bad parts: `2ν(16η)^{max(d−w', w')}` per sector, so that
  * `a = 2ν(d+4)(16η)^d` (the bulk term per round),
  * `b = 2ν(τ+2)(16η)^τ`, with `τ = ⌊(d+1)/2⌋`.

If `D := c₁(Ma + (3/2)b) ≤ 1/4`, the orthogonal component has `ℓ¹`-over-sectors norm at most
`4D` times the no-syndrome norm. The norm is `ℓ¹` over sectors of the `ℓ²` norm in each sector,
which is at least the Hilbert norm.

---

## 1. The abstract theorem

### Setting

* `L` is a finite-dimensional Hilbert space (the logical space).
* `𝒱 = ⊕_{w=0}^{W} 𝒱_w` is a finite-dimensional Hilbert space graded by a *weight* `w`, with
  `𝒱_0 = ℂ e₀` and `‖e₀‖ = 1` (the junk space; `e₀` is "no syndrome").
* For `x ∈ 𝒱 ⊗ L`, `x_w` is its component in `𝒱_w ⊗ L`, and `x₀ ∈ L` its `e₀`-component.
* Round `r = 1, …, M` acts by `A_r = S_r ⊗ U_r + B_r` on `𝒱 ⊗ L`, where:
  * `U_r` is unitary on `L` (the ideal logical action of the round);
  * `S_r` is an operator on `𝒱` with blocks `(S_r)_{w'w} : 𝒱_w → 𝒱_{w'}`;
  * `B_r` is an operator on `𝒱 ⊗ L` with blocks `(B_r)_{w'w}`.
* The physical round is `α_r A_r` with `α_r ∈ ℂ ∖ {0}`. The scalars `α_r` drop out of every ratio
  below.

### Hypotheses (H)

With parameters `η, ρ, ν ≥ 0` and an integer `d ≥ 1`:

* **(S0)** `(S_r)_{00} = 1`.
* **(S1)** `‖(S_r)_{w'w}‖ ≤ η^{|w'−w|}` for `w' ≠ w`.
* **(S2)** `‖(S_r)_{ww}‖ ≤ ρ` for `w ≥ 1`.
* **(B)** `‖(B_r)_{w'w}‖ ≤ ν η^{e(w,w')}`, with `e(w,w') := max(d − w − w', |w − w'|, 1)`.
* **(P)** `η ≤ 1/32`, `ρ ≤ 1/4`, `ν ≤ 1`.

### Theorem

Let `ψ ∈ L` be a unit vector. Set `x_M := A_M ⋯ A_1 (e₀ ⊗ ψ)`, `φ_M := U_M ⋯ U_1 ψ`, and
`Q := 1 − |φ_M⟩⟨φ_M|`. Let `τ := ⌈d/2⌉` and

`Σ := 2 M ν (d+1)² (8η)^d + 6 ν (τ+2) (8η)^τ`.

If `Σ ≤ 0.24`, then

`‖(1 ⊗ Q) x_M‖ ≤ 4.15 Σ ‖x_M‖`.

So the accepted output, normalized, lies within `4.15 Σ` of `{g ⊗ φ_M : g ∈ 𝒱}`: junk tensored
with the correct logical state.

---

## 2. Constants

Under (P), with `8η ≤ 1/4`:

| symbol | definition | value under (P) |
|---|---|---|
| `γ₀` | `8η²/(1 − 8η²)` | `≤ 0.0079` |
| `γ` | `νη^d + (1+ν)γ₀` | `≤ 0.047` |
| `j₀` | `ρ + 1/7 + γ₀` | `≤ 0.401` |
| `c` | `(j₀(1+γ₀) + (1/8 + j₀)γ₀)/(1−γ₀)²` | `≤ 0.415` |
| `G` | `exp(2γ₀/((1−γ₀)(1−c)))` | `≤ 1.028` |
| `θ` | `ρ + 1/3 + 4η²/(1−4η²)` | `≤ 0.588` |
| `θ₁` | `ρ + 2η/(1−η)` | `≤ 0.315` |
| `θ₂` | `θ₁/(1−γ₀)` | `≤ 0.318` |

**Notation.**
* **Graded cone:** `𝒦 := {x : ‖x_w‖ ≤ (8η)^w ‖x₀‖ for all w ≥ 1}`.
* **Graded norm on difference vectors:** `‖z‖_g := max_{w≥1} ‖z_w‖/(8η)^w`.
* **Leakage norm on junk:** `N(z) := Σ_{w≥1} (4η)^w ‖z_w‖`.
* **Good growth:** `h(i..j) := |(S_j ⋯ S_i e₀)₀|`, with `h(∅) = 1`.

For `x ∈ 𝒦`, `‖x‖ ≤ ‖x₀‖ + Σ_w (8η)^w ‖x₀‖ ≤ ‖x₀‖/(1 − 8η) ≤ (4/3)‖x₀‖`.

---

## 3. Lemmas

### Lemma 1: the cone is invariant, for the noisy rounds too

**Claim.** If `x ∈ 𝒦` and `X₀ := ‖x₀‖`, then `A_r x ∈ 𝒦`, and
`(1 − γ) X₀ ≤ ‖(A_r x)₀‖ ≤ (1 + γ) X₀`. With `ν = 0` (the good rounds `S_r ⊗ U_r`) the
same holds with `γ₀` in place of `γ`.

**Proof.**
* **The `e₀`-component.** `(A x)₀ = U x₀ + B_{00} x₀ + Σ_{w≥1} (S_{0w} ⊗ U + B_{0w}) x_w`.
  Since `e(0,0) = d` and `e(w,0) ≥ w`,
  `‖(Ax)₀ − U x₀‖ ≤ νη^d X₀ + (1+ν) Σ_{w≥1} η^w (8η)^w X₀ = γ X₀`.
* **The sector `w' ≥ 1`.**
  `‖(Ax)_{w'}‖ ≤ X₀ [ (1+ν)η^{w'} + (ρ + νη)(8η)^{w'} + (1+ν) Σ_{w≥1, w≠w'} η^{|w−w'|} (8η)^w ]`.
  Use `e(0,w') ≥ w'`, and `e(w',w') = 1` together with `ν η ≥ ν η^{e}` on the diagonal.
* **The three sums.**
  * `η^{w'} ≤ (8η)^{w'}/8`.
  * `Σ_{1≤w<w'} η^{w'−w}(8η)^w = η^{w'} Σ_{w<w'} 8^w ≤ (8η)^{w'}/7`.
  * `Σ_{w>w'} η^{w−w'}(8η)^w = (8η)^{w'} Σ_{k≥1} (8η²)^k = (8η)^{w'} γ₀`.
* **Total.** `‖(Ax)_{w'}‖ ≤ (8η)^{w'} X₀ [(1+ν)/8 + ρ + νη + (1+ν)(1/7 + γ₀)] ≤ 0.833 (8η)^{w'} X₀`.
  This is less than `(1 − γ)(8η)^{w'} X₀ ≥ 0.953 (8η)^{w'} X₀`. ∎

### Lemma 2: growth ratio of two good vectors (projective contraction)

**Claim.** Let `g, g' ∈ 𝒦 ∩ 𝒱` (scalar `e₀`-component) with `g₀ = g'₀ = 1`. Then for every
`i ≤ j`,

`G⁻¹ ≤ |(S_j ⋯ S_i g)₀| / |(S_j ⋯ S_i g')₀| ≤ G`.

**Proof.**
* **Notation.** For one round, write `a(z) := Σ_{w≥1} S_{0w} z_w` (junk to `e₀`), `b := S_{·0}`
  (`e₀` to junk) and `J` for the junk-to-junk block. For a cone vector `(1, u)`, `S(1,u)` has
  `e₀`-component `1 + a(u)`. Its normalized junk is `Φ(u) := (b + Ju)/(1 + a(u))`.
* **Bounds.** For any `z`:
  * `|a(z)| ≤ Σ η^w (8η)^w ‖z‖_g = γ₀ ‖z‖_g`;
  * `‖(Jz)_{w'}‖ ≤ (8η)^{w'} j₀ ‖z‖_g`, by the sums of Lemma 1;
  * `‖(b + Ju)_{w'}‖ ≤ (8η)^{w'}(1/8 + j₀)` for `u` in the cone (`‖u‖_g ≤ 1`).
* **Contraction.** From
  `Φ(u) − Φ(v) = [J(u − v)(1 + a(u)) − (b + Ju) a(u − v)] / ((1 + a(u))(1 + a(v)))`
  we get `‖Φ(u) − Φ(v)‖_g ≤ c ‖u − v‖_g`.
* **Growth ratio.** The `e₀`-growth ratio of one round is `(1 + a(u))/(1 + a(v))`, of modulus at
  most `1 + γ₀‖u − v‖_g/(1 − γ₀)`, and symmetrically at least the inverse. Initially
  `‖u − v‖_g ≤ 2`, and after `k` rounds it is at most `2c^k`. So the product of the ratios is at
  most `exp(Σ_k 2γ₀ c^k/(1−γ₀)) = G`. ∎

**Corollary 2' (splitting).** For `1 ≤ k ≤ M`:
`h(1..M) ≥ (1 − γ₀) h(1..k−1) h(k+1..M) / G`.

*Proof.* Write `S_{k−1} ⋯ S_1 e₀ = m ĝ` with `|m| = h(1..k−1)` and `ĝ ∈ 𝒦`, `ĝ₀ = 1`. By
Lemma 1, `S_k ĝ = m' ĝ'` with `|m'| ≥ 1 − γ₀` and `ĝ' ∈ 𝒦`, `ĝ'₀ = 1`. Lemma 2 compares `ĝ'`
with `e₀` over rounds `k+1..M`. ∎

### Lemma 3: leakage of an arbitrary vector through good rounds

**Claim.** For every `y ∈ 𝒱 ⊗ L` and `0 ≤ k < M`, write `y'` for its junk part. Then

`‖(S_M ⋯ S_{k+1} ⊗ U_M ⋯ U_{k+1}) y‖ ≤ h(k+1..M) [ (4/3)‖y₀‖ + N(y') + θ₂^{M−k} ‖y'‖ ]`.

**Proof.**
* **Reduce to scalar `e₀`-components.** Take an orthonormal basis `f_i` of `L` and write
  `y = Σ_i y^{(i)} ⊗ f_i`. The vectors `U f_i` are orthonormal, so the square of the left side
  is `Σ_i ‖S⋯ y^{(i)}‖²`.
  * The three terms on the right are norms of vectors (`‖y₀‖`, `‖y'‖`) or a sum of
    `λ_w ‖y_w‖`, `λ_w := (4η)^w`.
  * Minkowski gives `(Σ_i N(y'^{(i)})²)^{1/2} ≤ N(y')`.
  * So it suffices to prove the claim for `y ∈ 𝒱`. Write `n := M − k`, renumber the rounds
    `1..n`, and set `h := h(1..n)`.
* **The `e₀` part.** `S_{n..1}(y₀ e₀) = y₀ S_{n..1} e₀`, a vector in `𝒦`, of norm at most
  `(4/3) h |y₀|`.
* **The junk part, one round.** For `z` with `z₀ = 0`: `S(0,z) = a(z) e₀ + (0, Jz)`.
  * `|a(z)| ≤ Σ_w η^w ‖z_w‖ = Σ_w 4^{−w} λ_w ‖z_w‖ ≤ N(z)/4`.
  * `N(Jz) ≤ θ N(z)`. The coefficient of `λ_w ‖z_w‖` is
    `ρ + Σ_{k≥1} 4^{−k} + Σ_{k≥1} (4η²)^k = θ`.
  * `‖Jz‖ ≤ θ₁ ‖z‖`, by the Schur test on the block norms: every row and column sum of
    `‖J_{w'w}‖` is at most `ρ + 2 Σ_k η^k`.
* **The junk part, all rounds.** With `z_0 := y'` and `z_j := J_j z_{j−1}`:
  `S_{n..1}(0, y') = Σ_{j=1}^{n} a_j(z_{j−1}) S_{n..j+1} e₀ + (0, z_n)`.
* **The terms that leak back.** Let `m_j := (S_{j..1} e₀)₀`, so `|m_j| ≥ (1 − γ₀)^j`. By
  Lemma 2, `|(S_{n..j+1} e₀)₀| ≤ G h / |m_j|`. So
  `‖S_{n..j+1} e₀‖ ≤ (4/3) G h (1 − γ₀)^{−j}`. The sum of the leaked terms is at most
  `(4/3) G h Σ_{j≥1} (1/4) θ^{j−1} (1 − γ₀)^{−j} N(y') = (G/3) h N(y') / (1 − γ₀ − θ)`.
  This is at most `0.846 h N(y') ≤ h N(y')`.
* **The junk that survives.** `‖z_n‖ ≤ θ₁^n ‖y'‖ ≤ θ₂^n h ‖y'‖`, since `h ≥ (1 − γ₀)^n`. ∎

### Lemma 4: the output of a bad part, graded

**Claim.** Let `x ∈ 𝒦` with `X₀ = ‖x₀‖`, let `P` be any contraction on `L`, and
`y := (1 ⊗ P) B_r x`. Then

* `‖y₀‖ ≤ ν(d+1)(8η)^d X₀`;
* `N(y') ≤ ν(d+1)²(8η)^d X₀`;
* `‖y'‖ ≤ 4ν(τ+2)(8η)^τ X₀`.

**Proof.** `(1 ⊗ P)` acts on `L` only. So
`‖y_{w'}‖ ≤ Σ_w ν η^{e(w,w')} (8η)^w X₀ ≤ ν X₀ Σ_w (8η)^{w + e(w,w')}`.
* **The exponents.** `w + e(w,w') ≥ max(d − w', w', w + 1)`, and
  `w + w' + e(w,w') ≥ max(d, w + w' + 1)`.
* **`y₀`** (`w' = 0`): `Σ_w (8η)^{max(d, w+1)} ≤ d(8η)^d + (8η)^{d+1}/(1−8η) ≤ (d+1)(8η)^d`.
* **`N(y')`.** Use `(4η)^{w'} ≤ (8η)^{w'}`. There are `s + 1` pairs with `w + w' = s`, so
  `Σ_s (s+1)(8η)^{max(d, s+1)} ≤ (8η)^d [d(d+1)/2 + 0.45(d+1)] ≤ (d+1)²(8η)^d`.
* **`‖y'‖`.** Use `‖y'‖ ≤ Σ_{w'≥1} ‖y_{w'}‖` and set `m(w') := max(d − w', w', 1) ≥ τ`.
  * For fixed `w'`: `Σ_w (8η)^{max(m, w+1)} ≤ (m + 2)(8η)^m`.
  * Each value `m` arises from at most two values of `w'`.
  * So the total is `≤ 2 Σ_{m≥τ} (m+2)(8η)^m ≤ 2(τ+2)(8η)^τ/(1 − 8η)² ≤ 4(τ+2)(8η)^τ`. ∎

---

## 4. Proof of the theorem

* **The decomposition.** Let `x_k := A_k ⋯ A_1 (e₀ ⊗ ψ)` and `φ_k := U_k ⋯ U_1 ψ`. Split along
  the ideal logical state:
  `x_k = g_k ⊗ φ_k + ξ_k`, with `g_k := (1 ⊗ ⟨φ_k|) x_k ∈ 𝒱` and `ξ_k := (1 ⊗ Q_k) x_k`.
* **The recursions.** Because `U_k` maps `φ_{k−1}` to `φ_k` and `φ_{k−1}^⊥` to `φ_k^⊥`:
  * `g_k = S_k g_{k−1} + (1 ⊗ ⟨φ_k|) B_k x_{k−1}`;
  * `ξ_k = (S_k ⊗ U_k) ξ_{k−1} + (1 ⊗ Q_k) B_k x_{k−1}`.
* **Duhamel.** With `g_0 = e₀` and `ξ_0 = 0`, for every `j ≤ M`:
  * `ξ_j = Σ_{k≤j} (S_{j..k+1} ⊗ U_{j..k+1}) y_k`, where `y_k := (1 ⊗ Q_k) B_k x_{k−1}`;
  * `g_j − S_{j..1} e₀ = Σ_{k≤j} S_{j..k+1} y'_k`, where `y'_k := (1 ⊗ ⟨φ_k|) B_k x_{k−1}`.
* **Every term.** By Lemma 1 (induction on `k`) every `x_{k−1}` lies in `𝒦`. Put
  `X₀(k−1) := ‖(x_{k−1})₀‖`. Lemmas 3 and 4 bound each term by
  `h(k+1..j) X₀(k−1) (β + β_τ θ₂^{j−k})`, where `β := ν(8η)^d[(4/3)(d+1) + (d+1)²] ≤
  2ν(d+1)²(8η)^d` and `β_τ := 4ν(τ+2)(8η)^τ`.
* **Bootstrap.** We show `X₀(j) ≤ 2 h(1..j)` for all `j ≤ M`. It holds at `j = 0`. Suppose it
  holds below `j`. By Corollary 2', `h(k+1..j) ≤ G h(1..j)/((1−γ₀) h(1..k−1))`, so
  * `‖ξ_j‖ ≤ (2G/(1−γ₀)) h(1..j) Σ_j` and `‖g_j − S_{j..1}e₀‖ ≤ (2G/(1−γ₀)) h(1..j) Σ_j`,
  * where `Σ_j := Σ_{k≤j} (β + β_τ θ₂^{j−k}) ≤ jβ + 1.47 β_τ ≤ Σ`, and `2G/(1−γ₀) ≤ 2.073`.
  * Hence `X₀(j) ≤ |(g_j)₀| + ‖ξ_j‖ ≤ h(1..j)(1 + 2 · 2.073 Σ) ≤ 2 h(1..j)`, since `Σ ≤ 0.24`.
* **Conclusion.**
  * `‖x_M‖ ≥ |(g_M)₀| ≥ h(1..M) − ‖g_M − S_{M..1}e₀‖ ≥ h(1..M)(1 − 2.073 Σ)`.
  * `‖ξ_M‖ ≤ 2.073 h(1..M) Σ`.
  * So `‖ξ_M‖/‖x_M‖ ≤ 2.073 Σ/(1 − 2.073 Σ) ≤ 4.15 Σ` for `Σ ≤ 0.24`. ∎

**Where the absence of `1/p_acc` comes from.** Both sides carry the same `h(1..M) ∏|α_r|`, the
accepted amplitude of the good junk dynamics. This amplitude may be `e^{−cM}`. The bad terms
are compared with it through Corollary 2' and Lemma 3, *round by round*.

---

## 5. Instantiation: detection rounds of a stabilizer code

### Model

* `n` data qubits carry a stabilizer code with logical space `L`. Fix a representative `E_s`
  for every syndrome `s`. Then `Γ : |s⟩ ⊗ ψ ↦ E_s enc(ψ)` is a unitary from `𝒱 ⊗ L` onto the
  data space, with `𝒱 := ℓ²(syndromes)`.
* **Round `r`** is a circuit of `n_r` locations on the data and fresh ancillas. Location `l`
  applies `V_l = G_l + D_l` with `‖V_l‖ ≤ 1` and `‖D_l‖ ≤ q`, with no bath.
  * The accepted operator is `K_r := ⟨trivial outcomes| ∏_l V_l |fresh ancillas⟩`, the
    measurements deferred.
  * Its fault-path expansion `K_r = Σ_Φ W_Φ` is locally bounded with rate `q`
    (`CoherentPostselection.isLocallyBounded_markovOut` in operator form; the partial inner
    products with the ancilla states are contractions).
* **The ideal round** measures a generating set of the stabilizer and applies a logical
  unitary. Its accepted operator is `Γ (|e₀⟩⟨e₀| ⊗ U_r) Γ†`: it keeps code states and rejects
  every nonzero syndrome.

### Hypothesis (FD), the fault distance of a round, assumed

There are a weight `w(s) ∈ ℕ` with `w(0) = 0` and an integer `d ≥ 1` such that, for all
syndromes `s, s'` and fault paths `Φ`, writing `Π_s` for the projector onto `|s⟩ ⊗ L`:

* **(FD1)** `Π_{s'} Γ† W_Φ Γ Π_s = 0` unless `#Φ ≥ |w(s') − w(s)|`.
* **(FD2)** If `#Φ < d − w(s) − w(s')`, then `Π_{s'} Γ† W_Φ Γ Π_s = t_Φ(s', s) |s'⟩⟨s| ⊗ U_r`
  for a scalar `t_Φ(s', s)`.

**When (FD) holds.** Suppose every fault leaves a data error of weight at most `1` (no hook
errors), take `w(s)` the minimum weight of the coset of `s`, and let `d` be the code distance.
* (FD1): adding a weight-`k` error changes `w` by at most `k`.
* (FD2): it is the Knill–Laflamme condition `P E P ∝ P` for
  `E = E_{s'}† F E_s`, of weight `< d`.
* With hook errors, count weights in faults.

This derivation is standard but not written out formally here.

### The parameters

* **Decomposition.** `T_r` is the sum of the (FD2) blocks; `B_r := Γ† K_r Γ − T_r ⊗ U_r`.
  `α_r := (T_r)_{00}`, `S_r := T_r/α_r` and `B̃_r := B_r/α_r`. Group the syndromes by `w`.
* **Tail bound.** Put `x := 2 e n_r q`. By `norm_sum_card_ge_le`, in operator form, the sum
  over the paths with at least `m` faults has norm at most `C(n_r, m)(2eq)^m ≤ x^m`. This holds
  when `2q n_r ≤ 1`.
* **`α_r`.** `α_r` is the ideal path plus paths with between `1` and `d − 1` faults, so
  `|α_r| ≥ 1 − 2x`.
* **The good blocks.** By (FD1), the `(w', w)` block of `T_r` consists of paths with
  `|w − w'| ≤ #Φ < d − w − w'`; on the diagonal, `w = w' ≥ 1`, it has `#Φ ≥ 1`, since the ideal
  round rejects junk. It is a difference of two tail sums, of norm at most `2 x^{max(|w−w'|,1)}`.
* **The bad blocks.** The `(w', w)` block of `B_r` consists of paths with
  `#Φ ≥ max(d − w − w', |w − w'|, 1)`. It is a tail sum, of norm at most `x^{e(w,w')}`.
* **Normalized.** With `η := 2x/(1 − 2x) = 4e n_r q/(1 − 4e n_r q)`, (S1) holds, and (S2)
  holds with `ρ = η`, because `2x^k/(1−2x) ≤ η^k` for `k ≥ 1`. (B) holds with `ν = 1`.
* **(P)** holds when `4e n_r q ≤ 1/33`, that is `n_r q ≤ 1/(132e) ≈ 0.0028`. This also gives
  `2q n_r ≤ 1`.

### Physical statement

* The accepted output is `v = K_M ⋯ K_1 enc(ψ) = (∏ α_r) Γ x_M`.
* `Γ(𝒱 ⊗ φ_M)` is the set of correct outputs: the ideal logical state with any junk, as an
  ideal decoder sees it.
* So, if `Σ ≤ 0.24`, the normalized accepted output is within `4.15 Σ` of a correct output,
  with `Σ = 2M(d+1)²(8η)^d + 6(τ+2)(8η)^τ` and `8η ≈ 87 n_r q`. This holds for every `M`,
  however small the acceptance probability `|∏α_r|² ‖x_M‖²` is.

### Orders

* **The bulk term** `M(8η)^d`: a logical error needs `d` faults in total, counting the creation
  and removal of junk. This is the order expected for detection with postselection.
* **The end term** `(8η)^τ`, `τ = ⌈d/2⌉`: a fault set in the last rounds can leave weight-`τ`
  junk that carries a logical error. It is not detected before the unit ends, and an ideal
  decoder can then decode it wrongly. This is AGP's unprotected final decoding step (§8,
  "a single fault in the last step can cause the decoder to fail").

---

## 6. What this does and does not show

* **Shown, given (FD):** multiplicative control for one level, for any number of rounds,
  under fixed coherent local faults with no bath.
* **The structural reason** is that junk does not survive: (S2) with `ρ < 1`, plus the graded
  leakage of Lemma 3.
  * A bath with memory violates it: bath states are never detected, so effectively `ρ = 1` on
    the bath. That is the failure shown in CoherentNoThreshold (B2) and in (E).
  * With a bath of finite memory time `τ_m`, the same proof should apply to blocks of `τ_m`
    rounds. Not written out.
* **Not covered:**
  * concatenated (multi-level) units;
  * per-round amplitude above `n_r q ≈ 1/360` (the constants are crude);
  * (FD) as a proved property of concrete circuits.

## 7. Corrections to the sketch (G)

* **An ungraded cone does not suffice.** With one slope bound, the bad part acting on weight-`w`
  junk gives order `q^{d−w+1}`, not `q^d`. The graded cone `‖x_w‖ ≤ (8η)^w‖x₀‖` and the leakage
  norm `N` are needed.
* **The per-round condition is `n_r q ≲ 1/360`** with these constants, not `0.1`.
* **There is an end term `(8η)^{⌈d/2⌉}`**, missing from the sketch.
* **Multiple bad rounds** need no product formula. The split `x = g ⊗ φ + ξ` along the ideal
  logical state makes the Duhamel expansion of `ξ` a single sum, and a bootstrap controls the
  norm of the noisy `e₀`-component.

Sources: Aliferis, Gottesman and Preskill, quant-ph/0703264v2, §§3, 7, 8 (the role of
multiplicative control, Lemma 6; the unprotected final decoding step); Knill and Laflamme,
quant-ph/9604034 (the conditions used in (FD2)).

## 8. Response to the preliminary referee notes on the sketch (G)

* **(1) Junk weight and `β_r`.** This is the reason for the graded cone (§7). No uniform
  `‖B_r‖ ≲ q^d` is claimed.
  * Hypothesis (B) charges a bad block `η^{max(d−w−w', |w−w'|, 1)}`.
  * The cone gives junk of weight `w` the amplitude `(8η)^w` (Lemma 1).
  * The leakage norm `N` charges `(4η)^{w'}` for junk of weight `w'` to return (Lemma 3).
  * Hence the exponents of Lemma 4: `d` for bad paths that end without junk or return to no
    junk (the bulk term `M(8η)^d`). For junk that carries a logical error and survives to the
    end of the unit, the exponent is `max(d − w', w') ≥ ⌈d/2⌉`, which is the end term
    `(8η)^{⌈d/2⌉}`.
  * Both terms are in the statement. The exponent `⌈d/2⌉` enters once, not `M` times.
* **(2) Complete generating sets.** (S2) with `ρ < 1` needs the ideal "round" to reject every
  nonzero syndrome, as §5 assumes ("measures a generating set of the stabilizer").
  * For alternating `X`/`Z` rounds or partial schedules, a "round" in this proof is a *block* of
    physical rounds in which every generator is measured.
  * `n_r` is then the number of locations of the block, and the condition is
    `n_block q ≤ 1/(132e)`.
* **(3) Weights of propagated faults.** Hypothesis (FD) is stated with weights `w(s)` and a
  distance `d` counted in faults: (FD1) says that `k` faults change the junk weight by at most
  `k`, and (FD2) that fewer than `d − w − w'` faults act as a Knill–Laflamme scalar.
  * With hook errors, define `w(s)` as the least number of faults that produce syndrome `s`, and
    `d` as the fault distance of the round. Then (FD1) and (FD2) are the fault-distance
    property, including hooks.
  * The sentence in §5 deriving (FD) from the code distance applies only to rounds without hook
    errors.

## 9. Deriving (FD) for Clifford rounds, hook errors included

This section replaces the informal derivation in §5. The cost is that the **round's fault
distance `d_f`**, defined below, replaces the code distance `d`.

### Setting

* The round is a **Clifford circuit** on the data and fresh ancillas (flag qubits included).
* It measures non-destructively a generating set of the stabilizer `S`, plus any flags. All
  outcomes are postselected on their ideal values.
* It applies no logical gate (`U_r = 1`; memory rounds). For a Clifford logical gate, see the
  last bullet of "Cost".
* Every fault operator `D_l` lies in the span of the Pauli operators on the qubits of `l`
  (`QCoh.mem_span_pmat`). So every fault path `W_Φ` is a linear combination of **Pauli-fault
  circuits** `F`, with one Pauli `P_l` at each `l ∈ Φ` (possibly `1`).

### Pauli-fault circuits

* **Propagation.** Propagate each `P_l` to the end of the round. Its effect is a data Pauli
  `e(l, P_l)`, the *end-propagated data error* (hook errors included), and a flip `m(l, P_l)` of
  the recorded bits (syndrome and flag bits).
* **Additivity.** For a configuration `F`, `e(F) = ∏ e(l, P_l)` and `m(F) = ⊕ m(l, P_l)`, up to
  phase.
* **Action on a junk state.** On `E_s ψ̄` (`ψ̄` a codeword) the ideal round's outcomes are
  deterministic: the syndrome bits read `s`, the flags read `0`. So
  `K_F E_s ψ̄ = (phase) · [m_syn(F) = s and m_flag(F) = 0] · e(F) E_s ψ̄`.
  The output junk is `s' = s ⊕ syn(e(F))`.

### The weight and the fault distance (record-blind)

* `𝓔` is the set of all single-fault end-propagated data errors `e(l, P)`, over all locations
  and Paulis. It includes `1` and the hook errors.
* `w(s)` is the **word length** of `s` in the syndromes `syn(𝓔)`: the least `k` with
  `s = syn(e₁ ⋯ e_k)`, `eᵢ ∈ 𝓔`. Choose `E_s` such a product of `w(s)` elements.
* `d_f` is the least `k` such that a product of `k` elements of `𝓔` is a nontrivial logical
  operator: in the normalizer, not in `S`, up to phase.

### Proof of (FD1) and (FD2) with `d_f` in place of `d`

* **(FD1).** `s' = s ⊕ syn(e(F))`, and `e(F)` is a product of `#Φ` elements of `𝓔`. The word
  length satisfies the triangle inequality, so `|w(s') − w(s)| ≤ #Φ`. The ideal round rejects
  junk, so the diagonal block for `s ≠ 0` needs `#Φ ≥ 1`.
* **(FD2).** The block `s → s'` of `K_F` is
  `(phase)[accepted] · E_{s'} (E_{s'}† e(F) E_s) ψ̄ ↦ |s'⟩ ⊗ L ψ`, where
  `L := E_{s'}† e(F) E_s` has trivial syndrome.
  * `L` is a product of at most `w(s) + w(s') + #Φ` elements of `𝓔`.
  * If `#Φ < d_f − w(s) − w(s')`, `L` is not a nontrivial logical, so `L ∈ S` up to phase. It
    then acts on the code as a scalar.
  * Summing the Pauli-fault circuits with their coefficients gives `t_Φ(s', s) |s'⟩⟨s| ⊗ 1`. ∎

So §5 and the theorem hold for every Clifford round schedule with `d := d_f`. The sector
weights `w` are word lengths in fault units, as point (3) of the referee asked.

### Cost

* **`d_f ≤ d`**, because `𝓔` contains all weight-1 Paulis whenever every data qubit has a
  fault location.
* **`d_f = d`** when every single fault leaves an end-propagated data error of weight at most `1`
  (no hooks). This holds for Shor extraction with verified cat states and transversal coupling,
  and for Steane and Knill extraction with transversal `CNOT`s.
* **Bare single-ancilla schedules.** Hook errors of weight up to about `⌊wt(g)/2⌋` enter `𝓔`, and
  `d_f` can drop below `d`. For distance-3 codes with weight-4 generators measured by one bare
  ancilla, a hook of weight 2 times one more fault can be logical, so `d_f = 2` (the problem
  that flag circuits address).
* **Flag schedules.** The definition above is **record-blind**: it counts a hook as one fault
  even though, alone, it flips a flag and is rejected. So flags do not raise `d_f` here.
  * Recovering `d` needs a record-aware weight: a hook is accepted only together with a second
    fault that cancels its flag.
  * The natural record-aware weight (the least number of faults of an accepted history creating
    `s`) is not symmetric. It gives the creation half of (FD1) but not the removal half.
  * Lemma 3 needs the removal half to charge `η^w` for junk returning to `e₀`.
  * So for flag schedules the theorem holds with the record-blind `d_f`. A version with the
    circuit's record-aware distance is **open**.
* **Clifford logical gates in a round.** The same holds if `w` and `𝓔` are taken after
  conjugation by the gate and `w` is invariant under the syndrome permutation the gate induces.
  Otherwise the sectors must be relabeled between rounds. Not written out.
* **Non-Clifford rounds** are not covered. The Pauli-fault circuits are no longer Pauli-propagated
  products.
