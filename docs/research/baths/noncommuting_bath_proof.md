# The non-commuting Gaussian bath: statement, paper proof, Lean plan

Status: proved in Lean (`finite_bath_memory` and `noncommuting_bath_memory`, with `160` in place of
`96` in condition (Q); see §6). §§0–5 are the paper proof and plan written before that. This document is meant to be checked by a referee who
knows the library only through the Lean names cited. It refines `noncommuting_bath.md`; where
the two differ, this one holds.

## 0. Novelty, against Ng–Preskill and NMB

**Ng–Preskill** (H. K. Ng and J. Preskill, arXiv:0810.4953, PRA 79, 032318 (2009)). The quotes
below are from the arXiv HTML of v1, read through a fetch tool. A referee should check them
against the journal version.

* The noise strength, eq. (27), Sec. III:
  `ε² = C max_Loc ( ∫_{1,Loc} ∫_{2,All} |Δ̄(1,2)| )`, with "C = 2e ≈ (2.34)²" and "we have assumed
  ε² ≤ e". Here `|Δ̄(1,2)| = ∑_{α1,α2} |Δ(α1,x1,t1; α2,x2,t2)|` (eq. 24), and
  `Δ(…) = ⟨Ψ_B^0| φ_{α1}(x1,t1) φ_{α2}(x2,t2) |Ψ_B^0⟩` (eq. 23) is "the bath's two-point
  correlation function".
* The domains: "∫_{1,Loc} indicates that one leg (x1,t1) of the two-point function is integrated
  over a single location in the circuit"; "∫_{2,All} indicates that the other leg (x2,t2) of the
  two-point function is summed over all system qubits and integrated over the entire duration of
  the computation".
* The threshold condition: "The threshold condition ε<ε0, with ε given by eq. (27), now becomes a
  condition on the two-point correlation function of the bath."
* Temperature: "a purified thermal state is a special case of such a squeezed state" (Sec. III).
  (A quote "at either zero or nonzero temperature" in an earlier version of this note was not
  found verbatim by the referee and is withdrawn.) The state
  `|Ψ_B^0⟩` is a Gaussian state, which includes a purified thermal state, so `Δ` is the full
  **thermal** two-point function.
* Codes: concatenated ("A 2-gadget operates on quantum information protected by 𝒞⊳𝒞, where ⊳
  denotes code concatenation", Sec. II.1).
* Scaling: eq. (36), Sec. IV.1, "D+z<2δ", ensures "Convergence in the infrared".

**NMB** (E. Novais, E. R. Mucciolo and H. U. Baranger, arXiv:0710.1624, PRA 78, 012314 (2008)),
from the arXiv HTML of v2.

* Sec. I.1, around eq. (10): "for D+z−δ>0 there is no guarantee that the perturbation series
  converges" and "if D+z−δ<0, higher-order terms in the series should be increasingly less
  important". Eq. (7) defines the exponents: "δ is the scaling dimension of f, z is the so-called
  dynamical exponent".
* The criterion with error correction, eq. (79), "D+z−2δα<0" (verified verbatim by the referee,
  `docs/research/baths/referee_noncommuting_bath.md`).
* Temperature: "|Ψ> is a fixed eigenstate of H0 (which we will usually take to be the ground state
  of the environment)" (Sec. I.1), and the environment is "a free field theory in which thermal
  fluctuations can be effectively suppressed" (Introduction). So the analysis is at zero
  temperature. I found no sentence that states "zero temperature" literally.

**What is new here, precisely.**

1. At `T = 0` the vacuum condition (Q) below is a condition of the same kind as Ng–Preskill's
   `ε²`: a sup over one location of the summed absolute vacuum two-point function. Our
   `⟨f_l, f_m⟩` is twice the two-point function integrated over the two locations, so (Q) follows
   from a Ng–Preskill-type bound. For scale-invariant baths it is `D + z < 2δ`, as in Ng–Preskill
   eq. (36) and NMB. **No gain in the condition at `T = 0`.** The only difference at `T = 0` is
   the scheme: a geometrically local, translation-invariant memory (2D toric code, local decoder
   of `bath_memory`) instead of concatenated codes.
2. At `T > 0` Ng–Preskill need the **full thermal** two-point function summable. Here only the
   vacuum part must be summable. The thermal excess `Re⟨f, (T−1) g⟩` is treated as a classical
   Gaussian field, as in `gaussian_memory`, and may decay as any power `r^{-2δ}`, `δ > 0`, in
   space-time, provided its covariance has the exact scale form of (T) (more generally, the scale
   form plus a summable positive semidefinite remainder, Remark 2). Where the thermal excess is
   not summable, Ng–Preskill's sufficient condition (27) does not apply, while (Q) may hold.
   **This regime is the new one.** I have **not** shown that any particular physical spectral
   density lies in it: for a sub-Ohmic bath `J ∝ ω^s`, `0 < s < 1`, at `T > 0` the thermal
   excess decays like `T τ^{-s}` in time and the vacuum part like `τ^{-1-s}`, but whether the
   thermal excess (space and time together) equals a scale-form covariance plus a summable PSD
   remainder is not checked. This is an open item, not an example.
3. I have not surveyed other results on local memories under quantum (non-Markovian) baths beyond
   these two papers. The novelty claim is relative to Ng–Preskill and NMB only.

## 1. Setting

* **Locations.** A finite set `Λ = Fin T × Slot L` with periods `per : Λ → P`, where `P` (the
  pairs (round, step `< 6`)) is totally ordered by time. The data-idle period 6 has no coupling,
  as in `commuting_bath_dephasing_memory`. Each location `l` has a **coupling point** in the
  circuit: the place right after the system factor of its period, where the library's noisy
  circuit (`noisyMemory`, `layerOp`) puts the Pauli label of `l`.
* **System.** `ψ` is a toric codeword with `‖ψ‖ = 1`. The ideal gates and measurements are those
  of `periodKraus M ℓ` with records `rs`. The correction is `C_rs = onSystem (correction …)`.
* **Bath.** `H` is a complex Hilbert space with vectors `f_l ∈ H`. The Weyl operators satisfy
  `W(f)W(g) = e^{-i Im⟨f,g⟩/2} W(f+g)` and `W(f)* = W(−f)` (`WeylSystem`). The quasi-free state
  satisfies `ω_T(W(f)) = exp(−Re⟨f, T f⟩/4)` (`QuasiFree`).
* **Period operator.** On the system basis state `b`, period `π` acts as
  `e^{−iθ_π(b)} W(F_π(b))` with `F_π(b) = ∑_{per l = π} z_l(b) f_l` and `z_l(b) = ±1`
  (`zsign`), as in `dephasingSym`. Its system factor is
  `U_π^sys = diag_b e^{−iθ_π(b)}`, and its coupling factor is
  `D_π = ∑_b |b⟩⟨b| ⊗ W(F_π(b))`. The two commute, since both are diagonal on the system.
* **Reduced data state.** `ρ_D` is the state of the data qubits after the machine's correction,
  with the bath and the records traced out. This is `commutingBathState` with `ω_T` evaluated
  on the non-commuting products.

Notation:
* `G_{lm} = ⟨f_l, f_m⟩` (vacuum Gram matrix) and `A_{lm} = Im G_{lm} / 2`;
* `C_{lm} = ¼ (Re⟨f_l,(T−1)f_m⟩ + Re⟨f_m,(T−1)f_l⟩)`, the symmetrized `½ Re⟨f_l,(T−1)f_m⟩`
  (thermal excess, in the normalization of `CouplesAsScaleField`);
* on a ket path `z` and a bra path `z'`: `Δ_l = z_l − z'_l` and `Σ_l = z_l + z'_l`.

## 2. Statement

**Theorem (paper).** Let `L ≥ 5000·128^19`, and let `M, ℓ` be the machine of
`commuting_bath_dephasing_memory`. Assume:

* **(T)** `∑_v w_{lv} w_{mv} = C_{lm}` for scale weights `w = scaleWeight K lam δ`, i.e.
  `CouplesAsScaleField` with `T − 1` in place of `T`. (`CouplesAsScaleField` asks
  `∑ w w = Re⟨f_l, T f_m⟩/2`; with the kicks `e^{−iφZ}` of `kickOp`, `WeylClassical.
  reducedState_eq_mean` uses exactly this normalization.) That is, the thermal excess has the
  covariance of the field of `gaussian_memory`, with the constants `lam, δ, θ, …` of that
  theorem. `C ⪰ 0` follows.
* **(Q)** `sup_l ∑_{m ∈ Λ} 96 |⟨f_l, f_m⟩| ≤ q_v²` with `0 ≤ q_v ≤ 1/2`. The sum runs over all
  locations, including `m = l` (the term `‖f_l‖²`) and locations of the same period.
* **(J)** the Ising couplings satisfy `∑_s (|J_ls| + |J_sl|) + 2η ≤ q²`, as in
  `commuting_bath_dephasing_memory`.
* All hypotheses on the constants in `field_kick_memory_scaled`, with the rate condition
  `(1 + P)^{boxRatio³} − 1 ≤ e^{−A}` for `P := (1 + q_v e^{q_v²}) (1 + q)² − 1` in place of `q`.

Then `TD(ψψ*, ρ_D)` satisfies the bound of `commuting_bath_dephasing_memory`:
`(#Λ + 18 (T+1) L²) · exp(−(A/(2β^19)) (L/(5000·128^20))^κ)`.

Nothing is assumed about `Im⟨f_l,f_m⟩` beyond (Q).

## 3. Proof

### Lemma 1 (path formula). For every record `rs`,

    Tr_B[ K_rs (ψψ* ⊗ ω_T) K_rs* ]  =  ∑_{z,z'} a_rs(z) a_rs(z')* · Γ_T(z,z').

Here `a_rs(z)` is the system amplitude of the path. Paths are labelled by the computational basis
states at the coupling points; `a_rs(z)` collects `U^sys`, the ideal gates, the measurement
projectors and `C_rs`, and is a vector on the system. The multiplier is

    Γ_T(z,z') = exp(−¼ ∑_{l,m} Re⟨f_l, T f_m⟩ Δ_l Δ_m) · exp(−i ∑_{per l < per m} A_{ml} Δ_m Σ_l)
                · exp(i ∑_{per l = per m} A_{lm} z'_l z_m).

*Proof.* Insert `∑_b |b⟩⟨b|` at each coupling point. The bath operator of the ket path is
`W(F_n) ⋯ W(F_1)`. By `mul_W`, repeated, it equals
`exp(−i ∑_{j>k} Im⟨F_j, F_k⟩/2) W(∑_k F_k)`; the same holds on the bra path. Then
`ω_T(X'* X)` with `X'* = W(−G_1)⋯W(−G_n)`. By `mul_W` once more and `apply_W` this equals

    exp(−iΦ(z) + iΦ(z') + i Im⟨∑G, ∑F⟩/2) · exp(−¼ Re⟨Δf, T Δf⟩),

with `Δf = ∑_l Δ_l f_l` and `Φ(z) = ∑_{per l < per m} A_{ml} z_m z_l`. Pairs inside one period
contribute nothing to `Φ`, because they sit in one `W`. They do contribute to
`Im⟨∑G,∑F⟩/2 = ∑_{l,m} A_{lm} z'_l z_m`, which runs over all pairs. Split that sum into pairs in
different periods and pairs in the same period. For antisymmetric `A` (with `A_{ll} = 0`) the
part over different periods satisfies

    −Φ(z) + Φ(z') + ∑_{per l ≠ per m} A_{lm} z'_l z_m = −∑_{per l < per m} A_{ml} (z_m − z'_m)(z_l + z'_l).

This is checked numerically for random antisymmetric `A` and random signs. The same-period part
gives the third factor. `Re⟨Δf, TΔf⟩` is expanded by sesquilinearity with real `Δ`. ∎

**Remark 1 (same-period pairs).** The third factor is
`∏_{per l = per m, l < m} exp(i A_{lm} (z'_l z_m − z'_m z_l))`. Its exponent is at most
`2|A_{lm}| = |Im G_{lm}|` per pair, and it is `≠ 0` in general when `z ≠ z'`. It is one more
factor on the pair `{l,m}` in Lemma 3. `noncommuting_bath.md` omitted it; the conclusions there
do not change.

### Lemma 2 (thermal = vacuum ⊙ classical). `Γ_T = Γ_1 · exp(−½ ∑_{l,m} C_{lm} Δ_l Δ_m)`, since
`¼ ∑ Re⟨f_l,(T−1)f_m⟩ Δ_l Δ_m = ½ ∑ C_{lm} Δ_l Δ_m`. The second factor equals
`E_ξ[ e^{−i ∑_l ξ_l Δ_l} ]` for a centered Gaussian vector `ξ` with covariance `C`, namely
`ξ_l = ∑_v w_{lv} x_v` with independent standard Gaussians `x_v` by (T). This is the
normalization of `reducedState_eq_mean`, where the kick on the ket is `e^{−iφ_l z_l}`. Therefore

    ρ_D = E_ξ[ ρ_D^{1,ξ} ],

where `ρ_D^{1,ξ}` is the reduced state with the **vacuum** multiplier `Γ_1` and classical kicks
`e^{−iξ_l Z}` at each coupling point.

*Proof.* The phase factors of `Γ_T` do not depend on `T`. Take the ratio of the Gaussian factors,
then the characteristic function of `ξ`. A kick on the ket contributes `e^{−iξ_l z_l}` and its
conjugate on the bra contributes `e^{+iξ_l z'_l}`. This is `reducedState_eq_mean`
(`WeylClassical.lean`) with the vacuum multiplier carried along. ∎

By convexity of the trace distance, `TD(ψψ*, ρ_D) ≤ E_ξ TD(ψψ*, ρ_D^{1,ξ})`. Fix `ξ` from now on.
The forced set is `F = F(ξ) = {l : |φ_l(ξ)| > η}`, and `A_ξ = Λ ∖ F`.

### Lemma 3 (pair-fault expansion of `Γ_1`). Let `𝓔` be the set of loops `{l}` and unordered
pairs `{l,m}`. Then `Γ_1 = ∏_{e ∈ 𝓔} e^{u_e}`, where:

* `u_{ll} = −¼ ‖f_l‖² Δ_l²`;
* for `l ≠ m`, `u_{lm}` collects `−½ Re G_{lm} Δ_l Δ_m`, the FV term of the pair if the periods
  differ, and the same-period term of Remark 1 if they are equal.

Write `e^{u_e} = 1 + E_e`. Each `E_e` is a function of the at most 4 signs
`z_l, z'_l, z_m, z'_m`. Its expansion in sign monomials `E_e = ∑ ĉ_{a,a'} z^a z'^{a'}`
(`SignExpansion.expand`) has `‖ĉ‖_1 ≤ w_e := 96 |G_e|`, with `G_{ll} = ‖f_l‖²`.

*Proof.* For `l ≠ m`: `|Δ|, |Σ| ≤ 2`. A pair is in different periods (FV term, at most `4|A|`)
or in the same period (Remark 1, at most `2|A|`), so `|u_{lm}| ≤ 2|Re G| + 2|Im G| ≤ 3|G_{lm}|`.
Since `|G| ≤ q_v²/96` by (Q), `|u| ≤ 1/128`. By `SignExpansion.sum_norm_coef_le`,
`‖ĉ‖_1 ≤ ∑_τ |E_e(τ)| ≤ 16 sup|e^u − 1| ≤ 16 · 2|u| ≤ 96 |G|` (16 sign patterns,
`|e^u − 1| ≤ 2|u|` for `|u| ≤ 1`). This avoids orthogonality and Parseval; a sharper bound
with Parseval is `13|G|`. For a loop,
`E_{ll} = (e^{−‖f_l‖²} − 1)(1 − z_l z'_l)/2`, so `‖ĉ‖_1 = 1 − e^{−‖f_l‖²} ≤ ‖f_l‖²`. A numerical
check of the off-diagonal case over 3000 random `G` with `|G| ≤ 1/8` gives
`max ‖ĉ‖_1 / |G| ≈ 2.3`. ∎

The Walsh ℓ¹ norm is submultiplicative, so `‖∏_{e∈S} E_e‖_1 ≤ ∏_{e∈S} w_e`.

### Lemma 4 (two-sided expansion). Let `K_rs = ∑_{Φ ⊆ A_ξ} K_{Φ,rs}` be the ket expansion of the
system-only circuit with the kicks of `ξ` and the Ising phases, without the bath. It is a
`ForcedAmplitudes A_ξ F q` family: `forcedAmplitudes_memory` applied to
`KickPairRound.exists_forcedPeriodNoise` with `E = Unit`.

**Product structure (used in Lemmas 4 and 5).** `forcedAmplitudes_memory` builds `K_Φ` round by
round and period by period (`forced_round`, `ForcedAmplitudes.mul`). Each component is a product of
per-period components, and the component of period `k` with faults `Φ_k` lies in
`faultSpan(listOp …)`. Each generator of that span is `f(basis ω) ⊗ B`, whose system factor
begins on the left with the period's layer operator `layerOp k`. In it, the Pauli label `ω_s` of
slot `s` sits at the coupling point of `s`. Inserting `Z` at that coupling point (immediately
after the period's factor) multiplies the label of `s` by `Z`, which keeps the generator in
`faultSpan(Φ_k ∪ {s})` up to a phase. This is the property to be checked in Lean in Stage 2;
it is stated here as an assumption on the form of the period components, which the Lean
construction of `forcedAmplitudes_memory` must be shown to satisfy. For `a ⊆ Λ`, let `K^{(a)}_{Φ,rs}` be
the same with `Z` inserted at the coupling points of `a`. Then

    ρ_out^{1,ξ} = ∑_{S ⊆ 𝓔} ∑_{Φ,Φ' ⊆ A_ξ} X(S,Φ,Φ'),
    X(S,Φ,Φ') = ∑_rs ∑_{a,a'} ĉ^S_{a,a'} (K^{(a)}_{Φ,rs} ψ)(K^{(a')}_{Φ',rs} ψ)*,

where `ĉ^S` are the Walsh coefficients of `∏_{e∈S} E_e`, supported on `a, a' ⊆ loc S`. Moreover
`K^{(a)}_{Φ,rs} ∈ faultSpan(Φ ∪ a ∪ F)`.

*Proof.* Expand `Γ_1 = ∏(1 + E_e) = ∑_S ∏_{e∈S} E_e` in Lemma 1. A monomial `z^a` multiplies the
ket amplitude by the eigenvalues of `Z` at `a`, which is the circuit with `Z` inserted there. For
fault spans: `faultSpan` is spanned by noisy circuits whose Pauli labels vanish off the set (and an
environment matrix, here `Unit`). Inserting `Z` at the coupling point of `l` replaces the label `ω_l`
by `ω_l · Z`, a Pauli up to a phase. So it stays in the span of the set `∪ {l}`. ∎

### Lemma 5 (the decoupled bath is a contraction). Let `Q₁ ⊆ Λ` and let `f^{Q₁}` be `f` with
`f_l := 0` for `l ∈ Q₁`. Then `∏_{e avoiding Q₁} (1 + E_e) = Γ_1[f^{Q₁}]`, the vacuum multiplier
of the bath with couplings `f^{Q₁}`. For any two ket families `V_rs, V'_rs` that are partial sums
`∑_{Φ ⊇ Q₂} K^{(b)}_{Φ,rs}`, resp. `∑_{Φ' ⊇ Q₃} K^{(b')}_{Φ',rs}`, and any `P` on the data and
records with `‖P‖_op ≤ 1`:

    | ∑_rs ∑_{z,z'} ⟨V'_rs(z') ψ, P V_rs(z) ψ⟩ Γ_1[f^{Q₁}](z,z') |  ≤  q^{|Q₂|} q^{|Q₃|}.

*Proof.* First, `u_e[f^{Q₁}] = 0` exactly when `e` touches `Q₁`, and `u_e[f^{Q₁}] = u_e` otherwise.
This gives the identity.

**Realization.** Let `𝔉` be the symmetric Fock space over `H` with the standard Weyl operators
`W_𝔉(f) = exp(i(a(f) + a*(f))/√2)` and vacuum `Ω`. They satisfy `mul_W` with the same cocycle and
`⟨Ω, W_𝔉(f) Ω⟩ = e^{−‖f‖²/4}`. Dress each period with
`D_π^{Q₁} = ∑_b |b⟩⟨b| ⊗ W_𝔉(F_π^{Q₁}(b))`, placed at the coupling point. This is a unitary on
system ⊗ 𝔉 that commutes with every operator diagonal on the period's slots.

Let `Ṽ_rs` be `V_rs` with every period dressed, applied to `ψ ⊗ Ω`. By Lemma 1 with `T = 1`, the
left side is `|∑_rs ⟨Ṽ'_rs, (P ⊗ 1) Ṽ_rs⟩|`. By Cauchy–Schwarz it is at most
`(∑_rs ‖Ṽ_rs‖²)^{1/2} (∑_rs ‖Ṽ'_rs‖²)^{1/2}`.

In Lemma 4, choose the ket expansion that `forcedAmplitudes_memory` builds from the per-period
families: its components are products of per-period components. The dressed components are
then the components of the family built in the same way from the per-period families multiplied
by the unitary `D_π^{Q₁}`. This is the step `forced_unit_mul` / `amplitudes_unit_mul`, with the
bath as environment; the `Z` insertions are unitary factors of the same kind. That family is
`ForcedAmplitudes` with the same rate `q`, so `∑_rs ‖Ṽ_rs‖² ≤ q^{2|Q₂|}`. (On paper the
environment may be infinite-dimensional. For Lean see Stage 3.)

**Norm used.** For a fixed `P` this is the absolute value of the linear functional `tr((P ⊗ 1) ·)`,
taken on the operator `∑_rs Tr_𝔉 |Ṽ_rs⟩⟨Ṽ'_rs|`. Its sup over `‖P‖ ≤ 1` is the trace norm of that
operator. No complete positivity of the multiplier is used, only that it is realized by vectors.
This is what fails for the pure phase (`noncommuting_bath.md` §2a). ∎

### Lemma 6 (covering). For `Q₁ ⊆ Λ`,
`τ(Q₁) := ∑_{S ⊆ touch(Q₁), loc S ⊇ Q₁} ∏_{e ∈ S} w_e ≤ ∏_{e ∈ touch(Q₁)} (1 + w_e) · q_v^{|Q₁|}
≤ (q_v e^{q_v²})^{|Q₁|}` (`CoverWeights.sum_cover_le`, in Lean).

*Proof.* By induction on `|Q₁|`, for any edge set `T` in place of `touch(Q₁)`. For `Q₁ = ∅` the
sum is `∏_T (1 + w)`. Otherwise pick `a ∈ Q₁`. A covering set `S` contains an edge `e ∋ a`, and
`S ∖ {e} ⊆ T ∖ {e}` covers `Q₁ ∖ ends(e)`, which has at least `|Q₁| − 2` points. So

    τ_T(Q₁) ≤ ∑_{e ∋ a} w_e τ_{T∖e}(Q₁ ∖ ends e) ≤ (∑_{e∋a} w_e) ∏_T (1 + w) q_v^{|Q₁|−2}
            ≤ ∏_T (1 + w) q_v^{|Q₁|},

using `∑_{e ∋ a} w_e ≤ q_v²` and `q_v ≤ 1`. For `|Q₁| = 1` the exponent `|Q₁| − 2` is read as `0`
and `q_v² ≤ q_v`. Finally `∏_{touch(Q₁)} (1 + w) ≤ exp(∑_{x∈Q₁} ∑_m w_{xm}) ≤ e^{q_v² |Q₁|}`. This
replaces the private-endpoint argument of the first version and gives the better rate `q_v`
instead of `2 q_v` per location. ∎

### Lemma 7 (the ⊇Q bound of the two-sided family). Index the terms of Lemma 4 by
`Ψ = (loc S ∪ Φ ∪ Φ') ∩ A_ξ`: `X_Ψ = ∑_{(S,Φ,Φ') ↦ Ψ} X(S,Φ,Φ')`. Then for every `Q ⊆ A_ξ` and every
`‖P‖ ≤ 1`,

    | tr( (P ⊗ 1) ∑_{Ψ ⊇ Q} X_Ψ ) |  ≤  P_eff^{|Q|},    P_eff = (1 + r)(1 + q)² − 1,
    r = q_v e^{q_v²}.

*Proof.* `1[x ∈ U₁ ∪ U₂ ∪ U₃] = ∑_{∅ ≠ J ⊆ {1,2,3}} (−1)^{|J|−1} 1[x ∈ ∩_{j∈J} U_j]`. Take the
product over `x ∈ Q` and expand. Then `∑_{Ψ ⊇ Q}` is a signed sum over maps `σ : Q → {J ≠ ∅}` of

    Y(Q₁,Q₂,Q₃) = ∑_{loc S ⊇ Q₁} ∑_{Φ ⊇ Q₂} ∑_{Φ' ⊇ Q₃} X(S,Φ,Φ'),

with `Q_j = {x : j ∈ σ(x)}`. In `Y`, split `S = S' ⊔ S''` with `S' ⊆ touch(Q₁)`. Covering `Q₁`
depends on `S'` only, so `∑_{S''}` is free and gives `Γ_1[f^{Q₁}]` (Lemma 5). The `S'` sum is a
Walsh polynomial with coefficients `t_{b,b'}`, and `∑|t| ≤ τ(Q₁)` (Lemmas 3 and 6). Each monomial
`(b,b')` is a `Z` insertion, so Lemma 5 applies term by term:
`|tr((P⊗1) Y)| ≤ τ(Q₁) q^{|Q₂|+|Q₃|} ≤ r^{|Q₁|} q^{|Q₂|} q^{|Q₃|}`. Summing over `σ`:
`∏_{x∈Q} ∑_{J≠∅} ∏_{j∈J} r_j = ((1+r)(1+q)² − 1)^{|Q|}`. ∎

### Lemma 8 (good paths, path by path). Suppose `Φ ∪ a ∪ F` does not make the machine fail, that
is `¬PhysicalFails h2 M ℓ (Φ ∪ a ∪ F)`. Then `C_rs K^{(a)}_{Φ,rs} ψ = c · ψ` for a scalar `c` (the
records are classical). This is `good_span`. If `Ψ ∪ F` is good, both sides of every term of
`X_Ψ` are good, since `a, a' ⊆ loc S` and `Φ, Φ' ⊆ Ψ`. So `X_Ψ = ψψ* ⊗ Y_Ψ` with `Y_Ψ` diagonal
on the records. Hence, with `B = ∑_{Ψ bad} X_Ψ` and `tr ρ_out = 1`:

    ρ_D^{1,ξ} − ψψ* = Tr_rec B − tr(B) ψψ*,    so    TD(ψψ*, ρ_D^{1,ξ}) ≤ 2 sup_{‖P‖≤1} |tr((P⊗1) B)|.

`good_span` is used once for each ket and once for each bra, never on a product. Its hypothesis is
the fault-span membership of Lemma 4.

### Lemma 9 (box hierarchy). The indicator of "bad", as a function of `Ψ` (with `F` fixed), is
expanded exactly as in `traceDistance_forced_le`, by `Expands` and `restores_of_no_declaredBad`:
`1_bad(Ψ) = ∑_i a_i 1[S_i ⊆ Ψ]` with `S_i ⊆ A_ξ` and `∑_i |a_i| P_eff^{|S_i|} ≤ ε`, where
`ε = ∑_{∅≠U} 2^{|U|} ∏_{b∈U} weight(…, P_eff, …)`. By Lemma 7,
`|tr((P⊗1) B)| ≤ ∑_i |a_i| P_eff^{|S_i|} ≤ ε`, so `TD ≤ min(1, 2ε)`. This is at most the
`min(1, 3ε)` of `traceDistance_forced_le` with `p = P_eff`.

**Conclusion.** The rest is `field_kick_memory_scaled` unchanged (forced slots inside declared
boxes, probability of high causes, average over `ξ`), with `P_eff` as the rate. ∎

**Remark 2 (thermal excess with a remainder).** If `C = C_s + R`, where `C_s` has the scale form of
(T) and `R ⪰ 0` is real with `sup_l ∑_m 192 |R_{lm}| ≤ q_r²`, move `R` into the quantum part. The
factor `exp(−½ ∑ R_{lm} Δ_l Δ_m)` equals the vacuum factor `exp(−¼ ∑ Re G'_{lm} Δ_l Δ_m)` of the
Gram matrix `G' = 2R`. So the vectors `f_l ⊕ r_l` in `H ⊕ ℝ^Λ`, with `r r^T = 2R`, have the vacuum
Gram matrix `G + 2R` and the same phases. Lemmas 3–7 then apply with `q_v²` replaced by
`q_v² + q_r²`, and the realization of `CoherentRealization` applies to these vectors.

## 4. What a referee should check

1. Lemma 1 with Remark 1: the split of `Im⟨∑G,∑F⟩` into different-period pairs (Feynman–Vernon)
   and same-period pairs, and the absorption of the latter into Lemma 3.
2. Lemma 5: that the per-period product structure of `forcedAmplitudes_memory` allows the
   dressing, i.e. the ⊇Q partial sums factor over periods.
3. Lemma 6 is now proved in Lean (`CoverWeights.sum_cover_le`).
4. Lemma 8: that inserting `Z` at a coupling point stays in `faultSpan`. This needs the coupling
   point to be where `noisyMemory` puts the label of `l`.

Not covered: baths violating (Q); thermal excess not of the scale form; noise in period 6;
coupling other than pure dephasing; non-Gaussian baths. The constant 96 is generous: Parseval
gives 13, the numerics 2.3.

## 5. Lean plan

| stage | content | lines |
|---|---|---|
| 1 | **two-sided `ForcedTrace`**: an abstract two-sided family `X_Ψ` (sums over records of `u v*` with `u, v` in `faultSpan`), functional ⊇Q bounds `|tr((P⊗1)·)| ≤ P^{|Q|}`, total of trace 1 ⇒ `TD ≤ min(1, 2ε)`. Reuses `Expands`, `IsLocalBounded` (with `V = ℂ`, for each `P`), `good_span`, `restores_of_no_declaredBad` | ≤ 900 |
| 2 | Walsh expansion of pair multipliers (Lemma 3), covering lemma (Lemma 6), product-rate lemma (Lemma 7, abstract) | 700 |
| 3 | path formula with the twisted cocycle (Lemma 1), thermal split (Lemma 2), finite realization of the vacuum and the dressing contraction (Lemma 5) | 800 |
| 4 | final theorem and glue | 300 |
| | **total** | **≈ 2700** |

**Stage 3 risk.** The library's environment `E` is `Fintype`. Fock space is not in Mathlib. The
finite realization: the vectors `W(F_k)⋯W(F_1)Ω` over all prefixes of paths span a
finite-dimensional space `E₀`. Each step map `W(F_{k+1}(b))` restricted to the span of the
length-`k` prefixes is an isometry into `E₀`, and extends to a unitary of `E₀`. The reduced state
is unchanged. In Lean this can be done without Fock space by building `E₀` from the Gram matrix
`Γ_1` on prefixes, which is positive semidefinite since it is a Gram matrix in any realization. The
circularity has to be avoided: positivity of that Gram matrix must come from the Weyl relations of
an existing realization. So Stage 3 needs **one** Hilbert-space realization of the Weyl relations
with a vacuum. This is an extra hypothesis if Mathlib has none.

**Go/no-go after Stage 1.**
* **Go** if Stage 1 builds within 900 lines and the box-hierarchy part of `ForcedTrace` is reused
  without change.
* **No-go** if `ForcedTrace` turns out to depend on the ket structure beyond its last step
  (`nsq`, the factor 3). Then the two-sided rewrite costs more than estimated.

## 6. Lean status

The headline theorem is `finite_bath_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/FiniteBathMemory.lean`), with the
standard axioms only. Its state is `periodState`, the library's time-ordered circuit on qubits ⊗
ℂ^d. Each noise period applies the Ising phases and the kick of the field `x` of `gaussian_memory`,
then the controlled unitary `∑_b |b⟩⟨b| ⊗ ρ(t, k, τ(b))` of the bath. The circuit starts from
`ψ ⊗ Ω`, the records and the bath are traced out, and the result is averaged over the field. The
hypothesis on `(ρ, Ω)` is that it reproduces the vacuum correlations of the couplings `f` on the
words of the circuit (`RealizesVacuum`). Such a bath exists for every `f` (`exists_realizesVacuum`,
from `CoherentRealization` and `VacuumRealization`), so the theorem is not vacuous. No abstract
Weyl system appears in it.

The second form, `noncommuting_bath_memory` (`NoncommutingBathMemory.lean`), is stated for any
`WeylSystem` and `QuasiFree` functional with `T = 1 + (T − 1)` and condition (T)
(`ExcessAsScaleField`). It holds for every such system, but the library constructs no Weyl system
with Weyl operators that do not commute. A twisted group algebra would give one; it is not built
here. `QuasiFree` asks for a linear functional only; positivity is not assumed and not used.

Differences from the paper proof above:

* **The constant in (Q) is `160`, not `96`.** Lean does not use the Feynman–Vernon form of
  Lemma 1. It bounds the exponent of the vacuum kernel at each ordered pair directly
  (`pairExp`, `norm_pairExp_le`: at most `5/2 |⟨f_l, f_m⟩|`). Then `|u_e| ≤ 5/2 · gsum e`,
  `|E_e| ≤ 5 · gsum e`, and the 16 sign patterns give `‖ĉ‖₁ ≤ 80 · gsum e`, where `gsum e` sums
  `|⟨f_l, f_m⟩|` over the ordered pairs of ends of `e`. The edges at a location then have total
  weight at most `160 ∑_m |⟨f_l, f_m⟩|`.
* **The rate condition** is `((1 + q_v e^{q_v²}) (1 + q)²)^(boxRatio³) − 1 ≤ e^{−A}`, that is
  `(1 + P)^(boxRatio³) − 1 ≤ e^{−A}`. From it `q, q_v ≤ 1` follow.

Map of the lemmas:

| paper | Lean |
|---|---|
| Lemma 1, Remark 1 | `vacKernel_canon` (`CanonWords.lean`) |
| Lemma 2 | `bathState_eq_mean` (`ThermalSplit.lean`), `ncBathState_eq_mean` |
| Lemma 3 | `vacKernel_edges`, `norm_edgeExp_le` (`PairKernel.lean`), `charBounded_edge` |
| Lemma 4 | `Yterm`, `Yterm_mem` (`TwoSidedBath.lean`), `histPaths_total` |
| Lemma 5 | `traceNorm_corrPairs_le` (`HistoryBound.lean`), `traceNorm_charPairs_le` |
| Lemma 6 | `charBounded_cover` (`CharKernel.lean`, from `CoverWeights.sum_cover_le`) |
| Lemma 7 | `traceNorm_cover_le` (`TwoSidedBath.lean`, from `UnionCover.norm_sum_cover_le`) |
| Lemmas 8–9 | `traceDistance_vacState_le` (`FixedFieldBath.lean`, from `traceDistance_twoSided_le`) |
| conclusion | `field_state_memory_mean` (`BathMean.lean`), `finite_bath_memory`, `noncommuting_bath_memory` |
| finite bath | `vacState_eq_periodState` (`FiniteBathMemory.lean`) |
