/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.SingleShot.MeasuredSyndrome
import FTQCLean.Stabilizer.Expander.QuantumTanner.SingleShot.MemoryZ

/-!
# Single-shot decoding of phase flips from measured syndrome bits, and of Pauli errors

The phase-flip counterpart of
`FTQCLean.Stabilizer.Expander.QuantumTanner.SingleShot.MeasuredSyndrome`. The `X`-checks (rows of
`QuantumTanner.hX`) have one bit per vertex of type `00` or `11` and basis vector of `C_A ⊗ C_B`.
The phase-flip decoder reads the views at these vertices modulo
`(C_A ⊗ C_B)^⊥ = C_A^⊥ ⊗ F + F ⊗ C_B^⊥`. Flipping measured bits again adds local noise of weight at
most `|A| |B|` per flipped bit.

The Pauli memory then runs on one fault path with locations
`Sq A B ⊕ (ZRow ⊕ XRow)`: qubits (bit flips, phase flips or both), the measured bits of the
`Z`-checks and those of the `X`-checks. With `2 e (5 |G| Δ²) p ≤ k + 1`, the fault paths with more
than `k` faults in some round have probability at most `T · 2^{-(k+1)}`.

## Main results

* `QuantumTanner.hX_mulVec_apply`, `QuantumTanner.measSynX_hX_add`: the `X`-checks.
* `QuantumTanner.singleShot_memory_Z_measured_of_faults`.
* `QuantumTanner.singleShot_pauli_memory_measured_stochastic`: the Pauli memory with faults on
  qubits and on the measured bits of both types of checks.
-/

open Finset LinearCode Matrix

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

variable (CA CB) in
/-- The checked local code `C_A ⊗ C_B` of the `X`-checks. -/
noncomputable abbrev xLoc : LinearCode F2 (A × B) := productCode CA CB

variable (CA CB) in
/-- The measured bits of the `X`-checks. -/
abbrev XRow := (Bool × G) × Fin (Module.finrank F2 (xLoc CA CB))

/-- **The measured bits of the `X`-checks are the pairings of the local views** at the vertices
of types `00` and `11` with the basis of `C_A ⊗ C_B`. -/
theorem hX_mulVec_apply (e : Sq A B → F2) (v : Bool × G)
    (i : Fin (Module.finrank F2 (xLoc CA CB))) :
    (hX CA CB *ᵥ e) (v, i) = pairing (xLoc CA CB) (ckVw (false, false) e v) i := by
  rw [pairing_apply]
  change (hX CA CB).row (v, i) ⬝ᵥ e = _
  rw [chkMat_row]
  rcases v with ⟨_ | _, h⟩
  · exact place_dotProduct isChart_00 h _ e
  · exact place_dotProduct isChart_11 h _ e

variable (CA CB) in
/-- The phase-flip decoder's reading of measured bits. -/
noncomputable def measSynX (σ : XRow CA CB → F2) (v : Bool × G) : LocSyn CA.dual CB.dual :=
  Submodule.Quotient.mk (lift (xLoc CA CB) fun i => σ (v, i))

variable (CA CB) in
/-- The syndrome noise of flipped measured bits of the `X`-checks. -/
noncomputable def liftNoiseX (ζ : XRow CA CB → F2) (v : Bool × G) : A × B → F2 :=
  lift (xLoc CA CB) fun i => ζ (v, i)

/-- **Noisy measured bits of the `X`-checks give noisy phase-flip syndromes.** -/
theorem measSynX_hX_add (e : Sq A B → F2) (ζ : XRow CA CB → F2) :
    measSynX CA CB (hX CA CB *ᵥ e + ζ) =
      noisySynU CA.dual CB.dual (false, false) e (liftNoiseX CA CB ζ) := by
  funext v
  have h : (fun i => (hX CA CB *ᵥ e + ζ) (v, i)) =
      pairing (xLoc CA CB) (ckVw (false, false) e v) + fun i => ζ (v, i) :=
    funext fun i => congrArg (· + ζ (v, i)) (hX_mulVec_apply e v i)
  rw [measSynX, noisySynU, Submodule.Quotient.eq, dualTensor_eq_dual_productCode, dual_dual,
    dual_dual, h]
  exact lift_pairing_add_sub_mem_dual _ _ _

omit [Group G] [DecidableEq G] in
/-- The syndrome noise of flipped measured bits of the `X`-checks has weight at most `|A| |B|` per
flipped bit. -/
theorem noiseWt_liftNoiseX_le (ζ : XRow CA CB → F2) :
    noiseWt (liftNoiseX CA CB ζ) ≤ A.card * B.card * hammingNorm ζ :=
  noiseWt_lift_le (xLoc CA CB) ζ

/-- **A phase-flip single-shot memory read from measured bits.** -/
theorem singleShot_memory_Z_measured_of_faults {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (T : ℕ) (x : ℕ → Sq A B → F2) (ζ : ℕ → XRow CA CB → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA.dual CB.dual)
    (hreach : ∀ t < T, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
      (false, false) (measSynX CA CB (hX CA CB *ᵥ x t + ζ t))) ε ρ)
      (Lines.zero CA.dual CB.dual) (Lf t))
    (hfinal : ∀ t < T, ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
      (measSynX CA CB (hX CA CB *ᵥ x t + ζ t))) ε ρ (Lf t) L')
    (hx : ∀ t < T, x (t + 1) = x t + outputU CA.dual CB.dual (false, false)
      (measSynX CA CB (hX CA CB *ᵥ x t + ζ t)) (Lf t) + f t)
    {b k : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hfault : ∀ t < T, (hammingNorm (f t) : ℝ) + Δ ^ 2 * hammingNorm (ζ t) ≤ k)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dZ)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dZ)
    (LF : Lines CA.dual CB.dual)
    (hreachF : Relation.ReflTransGen (Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (x T)))
      ε ρ) (Lines.zero CA.dual CB.dual) LF)
    (hfinalF : ∀ L', ¬ Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (x T)))
      ε ρ LF L') :
    x T + outputU CA.dual CB.dual (false, false)
      (locSynU CA.dual CB.dual (false, false) (x T)) LF ∈ (code CA CB).C_Z := by
  simp only [measSynX_hX_add] at hreach hfinal hx
  refine singleShot_memory_Z_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB
    hlA hlB hspA hspB hαL hαδ hbig hdist T x (fun t => liftNoiseX CA CB (ζ t)) f Lf hreach
    hfinal hx hx0 (fun t ht => ?_) hbk hn1 hn2 hX hb1 hb2 hbX LF hreachF hfinalF
  have h1 := noiseWt_liftNoiseX_le (CA := CA) (CB := CB) (ζ t)
  rw [hA, hB] at h1
  have h2 : (noiseWt (liftNoiseX CA CB (ζ t)) : ℝ) ≤ Δ ^ 2 * hammingNorm (ζ t) := by
    rw [sq]; exact_mod_cast h1
  linarith [hfault t ht]

/-! ### The Pauli memory on one fault path -/

variable (CA CB) in
/-- The locations of a round of the Pauli memory: a qubit, a measured bit of a `Z`-check or a
measured bit of an `X`-check. -/
abbrev RoundLocP := Sq A B ⊕ (ZRow CA CB ⊕ XRow CA CB)

omit [Group G] [DecidableEq G] in
/-- A round of the Pauli memory has at most `5 |G| Δ²` locations. -/
theorem card_roundLocP_le (hA : A.card = Δ) (hB : B.card = Δ) :
    Fintype.card (RoundLocP CA CB) ≤ 5 * Fintype.card G * Δ ^ 2 := by
  have hP := finrank_loc_le (zLoc CA CB) hA hB
  have hP' := finrank_loc_le (xLoc CA CB) hA hB
  simp only [RoundLocP, ZRow, XRow, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, hA,
    hB, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (Fintype.card G)]

/-- **The Pauli memory read from measured bits, under local stochastic noise.** Faults on the
qubits and on the measured bits of both types of checks, over `T` rounds, are drawn from one local
stochastic distribution of rate `p` with `2 e (5 |G| Δ²) p ≤ k + 1`. The fault paths with more than
`k` faults in some round have probability at most `T · 2^{-(k+1)}`. On every other fault path,
for all bit-flip and phase-flip errors on the faulty qubits, all flips of the faulty measured bits
and all decoder runs, the final noiseless round leaves no logical error in either sector. -/
theorem singleShot_pauli_memory_measured_stochastic {ε α δ L lamA lamB : ℝ} {d : ℕ}
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA CB ρ) (hpe' : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hdA' : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB' : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdistX : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    (hdistZ : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dX → z ∈ (code CA CB).C_Z)
    {T : ℕ} [DecidableEq (RoundLocP CA CB)] {w : Finset (Fin T × RoundLocP CA CB) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {b : ℝ}
    (hp : 2 * Real.exp 1 * (5 * Fintype.card G * Δ ^ 2 : ℕ) * p ≤ k + 1)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) ≤ b)
    (hn1 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * δ * Fintype.card G)
    (hXd : 2 * b + Δ ^ 2 * k + 2 * (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) < dX)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dX) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLocP CA CB), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
      ∀ (xX xZ : ℕ → Sq A B → F2) (ζZ : ℕ → ZRow CA CB → F2) (ζX : ℕ → XRow CA CB → F2)
        (fX fZ : ℕ → Sq A B → F2) (LX : ℕ → Lines CA CB) (LZ : ℕ → Lines CA.dual CB.dual)
        (LFX : Lines CA CB) (LFZ : Lines CA.dual CB.dual),
      (∀ (t : Fin T) q, fX t q ≠ 0 ∨ fZ t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) r, ζZ t r ≠ 0 → (t, Sum.inr (Sum.inl r)) ∈ Φ) →
      (∀ (t : Fin T) r, ζX t r ≠ 0 → (t, Sum.inr (Sum.inr r)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen
        (Step CA CB (mismatch CA CB (measSyn CA CB (hZ CA CB *ᵥ xX t + ζZ t))) ε ρ)
        (Lines.zero CA CB) (LX t)) →
      (∀ t < T, ∀ L',
        ¬ Step CA CB (mismatch CA CB (measSyn CA CB (hZ CA CB *ᵥ xX t + ζZ t))) ε ρ (LX t) L') →
      (∀ t < T, xX (t + 1) =
        xX t + output CA CB (measSyn CA CB (hZ CA CB *ᵥ xX t + ζZ t)) (LX t) + fX t) →
      (∀ t < T, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
        (false, false) (measSynX CA CB (hX CA CB *ᵥ xZ t + ζX t))) ε ρ)
        (Lines.zero CA.dual CB.dual) (LZ t)) →
      (∀ t < T, ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ xZ t + ζX t))) ε ρ (LZ t) L') →
      (∀ t < T, xZ (t + 1) = xZ t + outputU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ xZ t + ζX t)) (LZ t) + fZ t) →
      (hammingNorm (xX 0) : ℝ) ≤ b → (hammingNorm (xZ 0) : ℝ) ≤ b →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB (xX T))) ε ρ)
        (Lines.zero CA CB) LFX →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB (xX T))) ε ρ LFX L') →
      Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (xZ T)))
        ε ρ) (Lines.zero CA.dual CB.dual) LFZ →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (xZ T)))
        ε ρ LFZ L') →
      xX T + output CA CB (locSyn CA CB (xX T)) LFX ∈ (code CA CB).C_X ∧
      xZ T + outputU CA.dual CB.dual (false, false)
        (locSynU CA.dual CB.dual (false, false) (xZ T)) LFZ ∈ (code CA CB).C_Z := by
  refine ⟨sum_bad_le_half_pow hw hp0 (card_roundLocP_le hA hB) k hp,
    fun Φ hΦ xX xZ ζZ ζX fX fZ LX LZ LFX LFZ hf hζZ hζX hrX hfX hxX hrZ hfZ hxZ hX0 hZ0 hrFX hfFX
      hrFZ hfFZ => ⟨?_, ?_⟩⟩
  · exact singleShot_memory_measured_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL
      hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig hdistX T xX ζZ fX LX hrX hfX hxX hX0
      (fun t ht => add_sq_mul_le hΔ ((hammingNorm_add_le_of_disjoint Φ ⟨t, ht⟩ Sum.inl
        (fun r => Sum.inr (Sum.inl r)) Sum.inl_injective
        (Sum.inr_injective.comp Sum.inl_injective) (fun _ _ => Sum.inl_ne_inr) (fX t) (ζZ t)
        (fun q hq => hf ⟨t, ht⟩ q (Or.inl hq)) (hζZ ⟨t, ht⟩)).trans (hΦ ⟨t, ht⟩)))
      hbk hn1 hn2 hXd hb1 hb2 hbX LFX hrFX hfFX
  · exact singleShot_memory_Z_measured_of_faults hε hε1 hρ hα hδ hpe' hA hB hΔ hδd hdA' hdB' hL
      hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig hdistZ T xZ ζX fZ LZ hrZ hfZ hxZ hZ0
      (fun t ht => add_sq_mul_le hΔ ((hammingNorm_add_le_of_disjoint Φ ⟨t, ht⟩ Sum.inl
        (fun r => Sum.inr (Sum.inr r)) Sum.inl_injective
        (Sum.inr_injective.comp Sum.inr_injective) (fun _ _ => Sum.inl_ne_inr) (fZ t) (ζX t)
        (fun q hq => hf ⟨t, ht⟩ q (Or.inr hq)) (hζX ⟨t, ht⟩)).trans (hΦ ⟨t, ht⟩)))
      hbk hn1 hn2 hXd hb1 hb2 hbX LFZ hrFZ hfFZ

end QuantumTanner
