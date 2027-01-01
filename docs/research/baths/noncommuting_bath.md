# The non-commuting Gaussian bath: paper analysis

Status: paper analysis. `noncommuting_bath_proof.md` supersedes it where they differ, and the
theorem is now proved in Lean (`finite_bath_memory` and `noncommuting_bath_memory`, §6 there), by a
route that differs in places from this one. This analysis continues `commuting_bath_dephasing_memory`
(`FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/DephasingBathMemory.lean`), which assumes `Im⟨f_l, f_m⟩ = 0` for all pairs of
locations. The question (E. Novais, E. Mucciolo and H. Baranger, arXiv:0710.1624, "NMB") is what
happens when the couplings at different times do not commute.

Conventions are those of `WeylDephasing.lean`:
`W(f) W(g) = e^{-i Im⟨f,g⟩/2} W(f+g)`, `W(f)* = W(-f)`, `ω(W(f)) = exp(-Re⟨f, T f⟩/4)`.
Write `A_{lm} = Im⟨f_l, f_m⟩ / 2` (antisymmetric) and `R_{lm} = Re⟨f_l, T f_m⟩` (symmetric).
Locations `l` are ordered in time by their period; `z_l = ±1` is the `Z` eigenvalue of the slot of
`l` on the ket path, `z_l'` on the bra path, `Δ_l = z_l - z'_l ∈ {0, ±2}`.

## 1. The reduced state: Feynman–Vernon, not a phase on one history

Insert the `Z` projectors at every location (each period operator is diagonal in the `Z` of its
slots, the ideal gates between periods need not be). On a ket path `z` the bath operator is
`W(F_n) ⋯ W(F_1)` with `F_k = ∑_{l ∈ period k} z_l f_l`, times the Ising phases `e^{-iθ_k}` of the
periods (data, as now). By `mul_W`,

    W(F_n) ⋯ W(F_1) = exp(-i ∑_{m later than l} A_{ml} z_m z_l) · W(∑_l z_l f_l),

and the same on the bra path `z'`. Then

    ω( (W(G_n)⋯W(G_1))* W(F_n)⋯W(F_1) )
      = exp(-¼ ∑_{l,m} R_{lm} Δ_l Δ_m) · exp(-i ∑_{m later than l} A_{ml} (z_m - z'_m)(z_l + z'_l)).

(The phase collects `-Φ(z) + Φ(z') + Im⟨∑G, ∑F⟩/2` and simplifies to the form above; the
identity is checked numerically for random antisymmetric `A`.) So:

* The first factor is the classical part: the average over a Gaussian field of covariance `R/2`,
  as in `reducedState_eq_mean`.
* The second factor is the Feynman–Vernon influence phase. It is **not** a deterministic phase on
  the `z`-history. It couples the **difference** `z_m - z'_m` at the later location with the
  **sum** `z_l + z'_l` at the earlier one (the dissipation kernel). Expanded:

      (z_m - z'_m)(z_l + z'_l) = (z_m z_l - z'_m z'_l) + (z_m z'_l - z'_m z_l).

  The first bracket is a coherent cross-time Ising phase `e^{-iA z_m z_l}` on the ket and its
  conjugate on the bra. The second bracket mixes ket and bra: the bath carries the "average" of the
  earlier spin to the later location (back-action). It vanishes when `z = z'`.
* Answer to (1): yes, it is a sum of pair terms between locations in different periods (pairs in
  the same period are in `θ` and in `R`). But as superoperators the pair term is
  `(L_Z − R_Z)_m (L_Z + R_Z)_l` (commutator at the later location, anticommutator at the earlier).
  It is not a ket-level coherent pair term.

## 2. Can the pair machinery treat cross-time pairs?

### 2a. The proposal as stated fails: the pure phase is not a physical process

Average the whole `R` classically (as now) and keep the pure phase `I(z,z') = e^{-i ∑ A (…)(…)}`
for a fixed field value. Then `I` alone is not completely positive. Take two qubits, `l` on qubit 1
earlier, `m` on qubit 2 later, nothing in between. The Schur multiplier of the ket–bra mixed part is

    e^{-iA(z_2 z'_1 − z_1 z'_2)} = cos²A + sin²A z_1z_2z'_1z'_2 + i sinA cosA (z_1 z'_2 − z_2 z'_1),

whose matrix has eigenvalues `±4 sinA cosA` on the span of `z_1, z_2`. So it is not PSD (checked
numerically for `A = 0.3`). Its Walsh ℓ¹ norm is `1 + |sin 2A|` per pair, so the only general bound
on products over the circuit is `exp(c ∑_{pairs}|A|)`: exponential in the volume. A commutator without its vacuum fluctuation is not a physical process. Consequently
the fault-path bound `Amplitudes.bounded` (sums over paths `Φ ⊇ Q`, with the rest of the circuit a
contraction) cannot be proved for the fixed-field process. Summability of `Im` alone is **not**
enough for this proof.

### 2b. The fix: sample only the thermal excess

Split the covariance `T = 1 + (T − 1)`, assuming `T ≥ 1` (true for `coth(βh/2)`) and that the
vacuum (`T = 1`) quasi-free state exists on the Weyl system (true in the Fock representation; an
extra hypothesis for the abstract `WeylSystem`):

* **classical part**: `Re⟨f_l, (T−1) f_m⟩`, real and PSD. This is a Gaussian field `x`, sampled as
  now. It can decay as slowly as any power, via `gaussian_memory` and forced slots (with the
  caveat that it must have the scale structure `CouplesAsScaleField`).
* **quantum part**: the vacuum Gram matrix `G_{lm} = ⟨f_l, f_m⟩` (`Re` and `Im` together). For a
  fixed `x` the process is a genuine physical one: system, ideal gates, unitary kicks `e^{-iφ_l(x) z_l}`
  and a vacuum bath.

Expand the vacuum influence factor pair by pair. For `l ≠ m` the factor is `e^{u_{lm}}` with
`|u_{lm}| ≤ 4|G_{lm}|`. For `l = m` it is the dephasing `e^{-¼ R_ll Δ_l²}`. Write `e^{u} = 1 + E_e`,
where `E_e` is a combination of `Z` insertions on ket or bra at `l, m`, with Walsh ℓ¹ norm
`w_e ≤ 32 |G_e|` (for `|G_e| ≤ 1/8`).

**The ⊇Q sums.** Sum over sets `S` of pair faults whose locations cover `Q`. Covering `Q` depends
only on edges touching `Q`, so

    ∑_{S : loc S ⊇ Q} ∏_{e∈S} E_e ∏_{e∉S} 1 = (∑_{S' ⊆ touch(Q), loc S' ⊇ Q} ∏ E_e) · ∏_{e avoiding Q}(1 + E_e).

The last product is the influence factor of the **same vacuum bath with `f_l := 0` for `l ∈ Q`**,
a physical process. With `Z` insertions on either side it is still a map `ρ ↦ Tr_B[V ρ⊗Ω V'*]`
with `V, V'` unitary (the insertions commute with the diagonal couplings). So it is a trace-norm
contraction. This is the point where 2a failed. The covering sum is bounded as for
`forced_pairs_part`. Choose for each `x ∈ Q` a covering edge. Pairs of `Q` matched to each other
give `∑_y w_{xy} ≤ q²` per pair of points. Edges leaving `Q` give `q²` per point. Unchosen edges
touching `Q` give at most `e^{2|Q|q²}`. Under

    (Q)   sup_l ∑_m 32 |⟨f_l, f_m⟩| ≤ q²        (diagonal term ‖f_l‖² included),

the ⊇Q sum is at most `(q(1+q) e^{O(q²)})^{|Q|}`. This is the same rate convention as
`exists_forcedPeriodNoise` (`∑ g ≤ ρ²` gives rate `ρ`). The classical kicks combine as ket ⊗ bra
products of the present ket-level bounds.

**Decoding.** A term with ket insertions `P` and bra insertions `P'` (with `P ∪ P' ⊆ Φ` and `Φ` not
failing) decodes to `c · ψψ*`. This is because `good_span` is ket-wise: `V_P ψ = ψ ⊗ junk_P`. So
the argument of `ForcedTrace.lean` (expansions over subsets, box weights) should go through with
trace norms in place of `nsq`.

So the answer to (2) is yes, on paper, under (Q) plus the classical condition as now. It does not
work under `sup_l ∑_m |Im⟨f_l,f_m⟩| ≤ q²` alone, for the reason in 2a. For the spectral densities
below, (Q) and Im-summability coincide anyway: the cosine and sine transforms of `J` have the same
power-law tail.

**Where the present Lean framework breaks** (not the mathematics):
1. `Amplitudes`, `faultSpan`, `good_span` and `ForcedTrace` are ket-level (vectors, `nsq`,
   operators on `S ⊗ E` with finite `E`). The ket–bra mixed term needs a two-sided
   (superoperator) version.
2. `ForcedPeriodNoise` is per round, and `forcedAmplitudes_memory` composes rounds. Pairs across
   rounds need a whole-circuit amplitude statement.
3. `SymbolicCircuit` uses the untwisted group algebra. The twisted one (cocycle `e^{-i Im/2}`) is
   needed to reach `W` with `Im ≠ 0`.

## 3. Spectral densities `J(ω) ∝ ω^s e^{-ω/ω_c}` and NMB's criterion

Model: `⟨f_l, f_m⟩ ≈ λ² g(r) C_0(τ)` with spatial `g(r) ~ r^{-α}` on the 2D lattice. Here
`C_0(τ) = ∫ J(ω) e^{-iωτ} dω ∝ (1 + iω_c τ)^{-(s+1)}` (vacuum), integrated over the periods.

* **Quantum part (Q).** `|C_0(τ)| ~ τ^{-(s+1)}`, which is summable over the periods iff `s > 0`
  (the sum behaves like `ζ(s+1)`, diverging as `s → 0`). Spatially, `∑_r g(r)` converges iff
  `α > 2`. So (Q) holds with small `λ` iff `s > 0` and `α > 2`. Then `q² ~ λ²` times a constant
  that depends on `s, τ_0, ω_c`, which I have not computed exactly.
* **Classical part.** At `T > 0` the thermal excess at low frequency is `≈ 2T J(ω)/ω`. Its
  variance per location is finite for `s > 0`, and it decays like `T τ^{-s}` for `0 < s < 1`
  (faster for `s ≥ 1`). This is any power, as allowed by `gaussian_memory`. The scale-structure
  caveat applies.
* **NMB.** For a scale-invariant bath with `|G_0(r,t)| ~ (r^z + t)^{-2δ/z}` in `D` spatial
  dimensions,
  `∑_{r,t} |G_0| ~ ∫ d^D r dt (r^z + t)^{-2δ/z} ~ ∫ d^D r r^{z − 2δ}` converges iff `D + z < 2δ`.
  This is NMB's criterion. **So at zero temperature (Q) is NMB's criterion, nothing more.** The
  gain over an absolute-summability criterion on the full correlation is only at `T > 0`, where
  the thermal (classical) part may decay as any power. For example, a sub-Ohmic bath `0 < s < 1` at
  `T > 0` has full correlation `~ T τ^{-s}`, which is not summable in time. (Q) still holds and
  the classical part is covered. I have not checked whether NMB's own argument is restricted to
  `T = 0`; the comparison is with the summability criterion as stated.

## 4. Verdict and Lean estimate

**Verdict.** The proposal "classical average × deterministic phase" is wrong in two ways. The
phase is ket–bra mixed (Feynman–Vernon). With the whole `Re` part averaged out, the remaining
phase is not a physical process, so the fault-path bounds fail (2a). The corrected route works on
paper:

* average only the thermal excess `T − 1` classically (any power law);
* expand the vacuum part in pair faults under (Q);
* bound the ⊇Q sums with the bath decoupled at `Q`, which is a physical contraction.

At `T = 0` it gives exactly NMB's summability criterion, now with a proof route. At `T > 0` it
goes beyond absolute summability for the thermal part. Not covered: baths that violate (Q) (for
example `s ≤ 0`, or `α ≤ 2` in the vacuum part), general non-Gaussian baths, and coupling other
than pure dephasing.

**Lean estimate** (rough, ±50%), all new modules:

| piece | lines |
|---|---|
| twisted symbolic circuit, reduced state with the influence phase (generalizes `reducedState_eq_mean`) | 300 |
| vacuum/thermal split, existence of the vacuum state as hypothesis | 150 |
| pair expansion of the vacuum influence factor, Walsh ℓ¹ bounds | 300 |
| ⊇Q bound: covering combinatorics, decoupled-bath contraction | 400 |
| two-sided (superoperator) amplitudes over the whole circuit, with classical kicks | 500 |
| two-sided `good_span` and the trace-distance argument of `ForcedTrace` | 700 |
| final theorem and glue (reuse `WeylClassical`, `DephasingPeriods`, box weights) | 250 |
| **total** | **≈ 2600** |

The riskiest parts are the two-sided rewrite of `ForcedTrace` (it uses `nsq` and measurement
records throughout) and the whole-circuit amplitudes. It may be cheaper to prove a general
"two-sided amplitudes ⇒ trace distance" lemma once, from the ket-level one, by Cauchy–Schwarz when
the coefficients factor. I have not checked that they do.
