/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotThreshold
import FTQCLean.FT.SingleShotCircuit

/-!
# A circuit-level threshold for single-shot memories on hypergraph products

This file combines the threshold of `FTQCLean.FT.HGPSingleShotThreshold` with the reduction
of `FTQCLean.FT.SingleShotCircuit` from circuit noise to local stochastic qubit and syndrome
errors.

Every `X`-check of `hgp H H` has weight at most `2r` and every qubit is in at most `r` of them,
when the bit and check degrees of `H` are at most `r`. A bounded-depth extraction circuit with
schedule `τ` of depth `S` therefore turns circuit noise of rate `p` into faults of rate
`extRate (2r) r S p = (extK (2r) S · p) ^ (1 / (r + 1))`. This rate is at most `p_th(r)` once
`p ≤ p_circ(r, S) = p_th(r) ^ (r + 1) / extK (2r) S`, with `extK (2r) S = (2r + 1)(S + 1) + 1`.

`hgp_circuit_memory_threshold` and `hgp_composite_memory_threshold` state the results for one
code `H` with the expansion key at width `W` (`(11 + 10 r) t ≤ W`); the existentials
`exists_hgp_circuit_memory_threshold` and `exists_hgp_composite_memory_threshold` instantiate them
on Gallager codes, with `W = A + 1`.

`exists_hgp_circuit_memory_threshold` states the result: below `p_circ(r, S) > 0`, `T` rounds of
noisy extraction, each decoded by the small-set-flip decoder, followed by a final perfect round
have logical-error probability `≤ (T + 1) · 2 |V| / (e Δ_G) · 2^{-t}` for every
`t ≤ (A + 1) / (11 + 10 r)`. The faults may be anything the adversary chooses on a local
stochastic set of locations. `exists_hgp_composite_memory_threshold` extends this to composite
faults, such as the hook errors of the `X`-check ancillas of a CSS extraction circuit, below
`p_comp(r, S, s, K') = p_th(r) ^ (s (r + 1)) / (K' extK (2r) S)`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 and Section 2.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc

namespace HGPSSF

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition and real powers unfold
through `npowRec`, so checking a strict inequality involving `q ^ 202` can make Lean unfold the
power `202` times. Keep `<` on `ℝ` opaque in this file. -/
attribute [local irreducible] Real.instLT

/-- **The circuit-level threshold** `p_circ(r, S) = p_th(r) ^ (r + 1) / extK (2r) S`. -/
noncomputable def pcirc (r S : ℕ) : ℝ := pth r ^ (r + 1) / extK (r + r) S

theorem pth_le_one {r : ℕ} (hr : 1 ≤ r) : pth r ≤ 1 := by
  have hq1 : thrQ r ≤ 1 := (min_le_left _ _).trans (thrQ₀_le_one hr)
  exact (min_le_right _ _).trans (pow_le_one₀ (thrQ_pos hr).le hq1)

theorem pcirc_pos {r : ℕ} (hr : 1 ≤ r) (S : ℕ) : 0 < pcirc r S := by
  have := pth_pos hr
  unfold pcirc extK
  positivity

/-- Below the circuit-level threshold the induced rate is below `p_th(r)`. -/
theorem extRate_le_pth {r S : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ pcirc r S) :
    extRate (r + r) r S p ≤ pth r ∧ (extK (r + r) S : ℝ) * p ≤ 1 := by
  have hpth := pth_pos hr
  have hK : (0 : ℝ) < extK (r + r) S := by unfold extK; positivity
  have hKp : (extK (r + r) S : ℝ) * p ≤ pth r ^ (r + 1) := by
    unfold pcirc at hp
    rwa [le_div_iff₀ hK, mul_comm] at hp
  refine ⟨?_, hKp.trans (pow_le_one₀ hpth.le (pth_le_one hr))⟩
  unfold extRate
  calc ((extK (r + r) S : ℝ) * p) ^ ((1 : ℝ) / (r + 1))
      ≤ (pth r ^ (r + 1)) ^ ((1 : ℝ) / (r + 1)) :=
        Real.rpow_le_rpow (mul_nonneg hK.le hp0) hKp (by positivity)
    _ = pth r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpth.le]
        have : ((r + 1 : ℕ) : ℝ) * ((1 : ℝ) / (r + 1)) = 1 := by
          push_cast
          field_simp
        rw [this, Real.rpow_one]

-- The location space is a nested sum of products.
set_option synthInstance.maxSize 1024 in
/-- **A circuit-level threshold for the single-shot memory on the hypergraph product of one code**
(Fawzi–Grospellier–Leverrier, Theorem 1 with Section 2, per code). Let `H` have column and row
weights at most `r`, let the small-set-flip decoder of `hgp H H` satisfy the expansion key at
width `W`, and let `hgp H H` have `Z`-distance at least `W`. Take any schedule `τ` of depth `S`
of the `X`-check extraction circuit, any `t ≥ 1` with `(11 + 10 r) t ≤ W`, and any stopped
decoder states `decS`. Let the faulty locations be local stochastic with rate
`p ≤ p_circ(r, S)`, and let them do anything (the kernel `ad`). Then the circuit with
Pauli-frame single-shot decoding and a final perfect round has a logical error with probability
at most `(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem hgp_circuit_memory_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {S t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (τ : κ × ι → Qb κ ι → Fin S)
    (decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ))
    {w : Finset (ExtLoc (Qb κ ι) (κ × ι) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ pcirc r S)
    (ad : Finset (ExtLoc (Qb κ ι) (κ × ι) S T) → (ExtLoc (Qb κ ι) (κ × ι) S T → F2) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if CircLogicalError (hgpHX H H) τ (stab H) decS (restrictTo ω x)
        then w ω * ad ω x else 0) ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hrow : ∀ j, hammingNorm ((hgpHX H H).row j) ≤ r + r := fun j =>
    card_row_hgpHX_le hcn hrn j
  have hcol : ∀ q, hammingNorm ((hgpHX H H).col q) ≤ r := fun q =>
    card_nbr_hgpHX_le hcn hrn q
  obtain ⟨hrate', hKp⟩ := extRate_le_pth hr hp0 hp
  have hLS := isLocalStochastic_circuitFaults (hgpHX H H) τ hrow hcol hw had0 had1 hp0 hKp
  rw [prob_circuit_logicalError_eq]
  exact hgp_memory_threshold hr hkey hdist hcn hrn ht1 ht decS hdecS hLS fun _ => hrate'

-- The location space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 1024 in
/-- **A circuit-level threshold for the single-shot memory on hypergraph products of Gallager
codes** (a step toward Fawzi–Grospellier–Leverrier, Theorem 1 with Section 2). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check degree `r`) has a
hypergraph product with at least `(n - c b)²` logical qubits and both distances greater than
`A`, such that the following holds. Take any schedule `τ` of depth `S` of the `X`-check extraction
circuit, any number `T` of rounds, any `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, and any stopped
decoder states `decS`. Let the faulty locations of the circuit be local stochastic with rate
`p ≤ p_circ(r, S)`, and let them do anything (the kernel `ad`). Then the circuit with Pauli-frame
single-shot decoding and a final perfect round has a logical error with probability at most
`(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_circuit_memory_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ (S t T : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (τ : (Fin c × Fin b) × (Fin b × Fin r) → Qb (Fin c × Fin b) (Fin b × Fin r) → Fin S)
        (decS : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
      ∀ (w : Finset (ExtLoc (Qb (Fin c × Fin b) (Fin b × Fin r))
          ((Fin c × Fin b) × (Fin b × Fin r)) S T) → ℝ) (p : ℝ),
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcirc r S →
      ∀ (ad : Finset (ExtLoc (Qb (Fin c × Fin b) (Fin b × Fin r))
          ((Fin c × Fin b) × (Fin b × Fin r)) S T) →
          (ExtLoc (Qb (Fin c × Fin b) (Fin b × Fin r))
            ((Fin c × Fin b) × (Fin b × Fin r)) S T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if CircLogicalError (hgpHX H H) τ (stab H) decS (restrictTo ω x)
            then w ω * ad ω x else 0) ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist,
    fun S t T ht1 ht τ decS hdecS w p hw hp0 hp ad had0 had1 =>
      hgp_circuit_memory_threshold (by omega) (key40 hUA40 hUB40) hdist
        (fun q => (hcn q).trans_le hc) (fun i => (hrn i).le) ht1 ht τ decS hdecS hw hp0 hp ad
        had0 had1⟩

/-! ### Composite faults (hook errors) -/

/-- **The circuit-level threshold under composite faults**
`p_comp(r, S, s, K') = p_th(r) ^ (s (r + 1)) / (K' extK (2r) S)`. -/
noncomputable def pcomp (r S s K' : ℕ) : ℝ :=
  pth r ^ (s * (r + 1)) / ((K' * extK (r + r) S : ℕ) : ℝ)

theorem pcomp_pos {r : ℕ} (hr : 1 ≤ r) (S s : ℕ) {K' : ℕ} (hK' : 1 ≤ K') : 0 < pcomp r S s K' := by
  have := pth_pos hr
  have hK : 0 < K' * extK (r + r) S := Nat.mul_pos hK' (by unfold extK; positivity)
  unfold pcomp
  positivity

/-- Below the composite threshold the induced rate is below `p_th(r)`. -/
theorem compRate_le_pth {r S s K' : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hK' : 1 ≤ K') {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ pcomp r S s K') :
    compRate K' (r + r) r S s p ≤ pth r ∧ ((K' * extK (r + r) S : ℕ) : ℝ) * p ≤ 1 := by
  have hpth := pth_pos hr
  have hK : (0 : ℝ) < ((K' * extK (r + r) S : ℕ) : ℝ) := by
    have : 0 < K' * extK (r + r) S := Nat.mul_pos hK' (by unfold extK; positivity)
    exact_mod_cast this
  have hKp : ((K' * extK (r + r) S : ℕ) : ℝ) * p ≤ pth r ^ (s * (r + 1)) := by
    unfold pcomp at hp
    rwa [le_div_iff₀ hK, mul_comm] at hp
  refine ⟨?_, hKp.trans (pow_le_one₀ hpth.le (pth_le_one hr))⟩
  unfold compRate
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc (((K' * extK (r + r) S : ℕ) : ℝ) * p) ^ ((1 : ℝ) / (s * (r + 1)))
      ≤ (pth r ^ (s * (r + 1))) ^ ((1 : ℝ) / (s * (r + 1))) :=
        Real.rpow_le_rpow (mul_nonneg hK.le hp0) hKp (by positivity)
    _ = pth r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpth.le]
        have : ((s * (r + 1) : ℕ) : ℝ) * ((1 : ℝ) / (s * (r + 1))) = 1 := by
          push_cast
          field_simp
        rw [this, Real.rpow_one]

-- The location space is a nested sum of products.
set_option synthInstance.maxSize 1024 in
/-- **The circuit-level threshold on the hypergraph product of one code under composite faults**
(per code). Same hypotheses on `H` and conclusion as `hgp_circuit_memory_threshold`, for a
physical circuit with locations `Λ` in which a fault at `λ` flips (as the adversary chooses) only
the elementary locations `eff λ`, with `#(eff λ) ≤ s`, every elementary location in at most `K'`
of them, and rate `p ≤ p_comp(r, S, s, K')`. -/
theorem hgp_composite_memory_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {S t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) {s K' : ℕ} (hs1 : 1 ≤ s)
    (hK1 : 1 ≤ K') (τ : κ × ι → Qb κ ι → Fin S)
    (decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ))
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (eff : Λ → Finset (ExtLoc (Qb κ ι) (κ × ι) S T))
    (hs : ∀ l, #(eff l) ≤ s) (hK : ∀ e, #(univ.filter fun l : Λ => e ∈ eff l) ≤ K')
    {w : Finset Λ → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ pcomp r S s K')
    (ad : Finset Λ → (ExtLoc (Qb κ ι) (κ × ι) S T → F2) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if CircLogicalError (hgpHX H H) τ (stab H) decS
        (restrictTo (ω.biUnion eff) x) then w ω * ad ω x else 0) ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hrow : ∀ j, hammingNorm ((hgpHX H H).row j) ≤ r + r := fun j =>
    card_row_hgpHX_le hcn hrn j
  have hcol : ∀ q, hammingNorm ((hgpHX H H).col q) ≤ r := fun q =>
    card_nbr_hgpHX_le hcn hrn q
  obtain ⟨hrate', hKp⟩ := compRate_le_pth hr hs1 hK1 hp0 hp
  have hLS := isLocalStochastic_compositeFaults (hgpHX H H) τ eff hrow hcol hs1 hs hK hw had0
    had1 hp0 hKp
  rw [prob_composite_logicalError_eq]
  exact hgp_memory_threshold hr hkey hdist hcn hrn ht1 ht decS hdecS hLS fun _ => hrate'

-- The location space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 1024 in
/-- **A circuit-level threshold for the single-shot memory under composite faults** (hook errors
of a CSS extraction circuit). Same code and conclusion as `exists_hgp_circuit_memory_threshold`,
for a physical circuit with locations `Λ` in which a fault at `λ` flips (as the adversary chooses)
only the elementary locations `eff λ`. Here every `eff λ` has at most `s ≥ 1` elements and every
elementary location lies in at most `K' ≥ 1` of them. The physical fault path is local
stochastic with rate `p ≤ p_comp(r, S, s, K') > 0`. -/
theorem exists_hgp_composite_memory_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ (S t T s K' : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 → 1 ≤ s → 1 ≤ K' →
      ∀ (τ : (Fin c × Fin b) × (Fin b × Fin r) → Qb (Fin c × Fin b) (Fin b × Fin r) → Fin S)
        (decS : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
        (eff : Λ → Finset (ExtLoc (Qb (Fin c × Fin b) (Fin b × Fin r))
          ((Fin c × Fin b) × (Fin b × Fin r)) S T)),
        (∀ l, #(eff l) ≤ s) → (∀ e, #(univ.filter fun l : Λ => e ∈ eff l) ≤ K') →
      ∀ (w : Finset Λ → ℝ) (p : ℝ),
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcomp r S s K' →
      ∀ (ad : Finset Λ → (ExtLoc (Qb (Fin c × Fin b) (Fin b × Fin r))
            ((Fin c × Fin b) × (Fin b × Fin r)) S T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if CircLogicalError (hgpHX H H) τ (stab H) decS
            (restrictTo (ω.biUnion eff) x) then w ω * ad ω x else 0) ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist,
    fun S t T s K' ht1 ht hs1 hK1 τ decS hdecS Λ _ _ eff hs hK w p hw hp0 hp ad had0 had1 =>
      hgp_composite_memory_threshold (by omega) (key40 hUA40 hUB40) hdist
        (fun q => (hcn q).trans_le hc) (fun i => (hrn i).le) ht1 ht hs1 hK1 τ decS hdecS Λ eff
        hs hK hw hp0 hp ad had0 had1⟩

end HGPSSF
