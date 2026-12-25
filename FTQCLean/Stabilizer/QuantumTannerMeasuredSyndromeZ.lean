/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerMeasuredSyndrome
import FTQCLean.Stabilizer.QuantumTannerSingleShotMemoryZ

/-!
# Single-shot decoding of phase flips from measured syndrome bits, and of Pauli errors

The phase-flip counterpart of `FTQCLean.Stabilizer.QuantumTannerMeasuredSyndrome`. The `X`-checks
(rows of `QuantumTanner.hX`) have one bit per vertex of type `00` or `11` and basis vector of
`C_A ⊗ C_B`. The phase-flip decoder reads the views at these vertices modulo
`(C_A ⊗ C_B)^⊥ = C_A^⊥ ⊗ F + F ⊗ C_B^⊥`. Flipping measured bits again adds local noise of weight
at most `|A| |B|` per flipped bit.

The Pauli memory then runs on one fault path with locations
`Sq A B ⊕ (ZRow ⊕ XRow)`: qubits (bit flips, phase flips or both), the measured bits of the
`Z`-checks and those of the `X`-checks. With `2 e (5 |G| Δ²) p ≤ k + 1`, the fault paths with more
than `k` faults in some round have probability at most `T · 2^{-(k+1)}`.

## Main results

* `QuantumTanner.hX_mulVec_apply`, `QuantumTanner.measSynX_hX_add`: the `X`-checks.
* `QuantumTanner.singleShot_memory_Z_measured_of_faults`.
* `QuantumTanner.hammingNorm_add_le_of_disjoint`: weights of errors on disjoint location sets.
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
  simp only [measSynX, noisySynU, liftNoiseX]
  rw [Submodule.Quotient.eq]
  have hfun : (fun i => (hX CA CB *ᵥ e + ζ) (v, i)) =
      pairing (xLoc CA CB) (ckVw (false, false) e v) + fun i => ζ (v, i) := by
    funext i
    simp only [Pi.add_apply, hX_mulVec_apply]
  rw [hfun, lift_add]
  have : lift (xLoc CA CB) (pairing (xLoc CA CB) (ckVw (false, false) e v)) +
      lift (xLoc CA CB) (fun i => ζ (v, i)) -
      (ckVw (false, false) e v + lift (xLoc CA CB) fun i => ζ (v, i)) =
      ckVw (false, false) e v +
        lift (xLoc CA CB) (pairing (xLoc CA CB) (ckVw (false, false) e v)) := by
    rw [sub_eq_iff_eq_add]
    rw [show ckVw (false, false) e v +
          lift (xLoc CA CB) (pairing (xLoc CA CB) (ckVw (false, false) e v)) +
        (ckVw (false, false) e v + lift (xLoc CA CB) fun i => ζ (v, i)) =
        lift (xLoc CA CB) (pairing (xLoc CA CB) (ckVw (false, false) e v)) +
        lift (xLoc CA CB) (fun i => ζ (v, i)) +
          (ckVw (false, false) e v + ckVw (false, false) e v) by abel,
      F2.vec_add_self, add_zero]
  rw [this, dualTensor_eq_dual_productCode, dual_dual, dual_dual]
  exact add_lift_pairing_mem_dual _ _

omit [Group G] [DecidableEq G] in
/-- The syndrome noise of flipped measured bits of the `X`-checks has weight at most `|A| |B|` per
flipped bit. -/
theorem noiseWt_liftNoiseX_le (ζ : XRow CA CB → F2) :
    noiseWt (liftNoiseX CA CB ζ) ≤ A.card * B.card * hammingNorm ζ := by
  rw [noiseWt, ← sum_hammingNorm_curry, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have := hammingNorm_lift_le (xLoc CA CB) fun i => ζ (v, i)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at this
  exact this.trans (le_of_eq (Nat.mul_comm _ _))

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

/-- Errors supported on two disjoint sets of locations of round `t` have total weight at most the
number of faults of that round. -/
theorem hammingNorm_add_le_of_disjoint {Loc X Y : Type*} [Fintype X] [Fintype Y]
    {T : ℕ} (Φ : Finset (Fin T × Loc)) (t : Fin T) (i : X → Loc)
    (j : Y → Loc) (hi : Function.Injective i) (hj : Function.Injective j)
    (hij : ∀ x y, i x ≠ j y) (f : X → F2) (g : Y → F2)
    (hf : ∀ x, f x ≠ 0 → (t, i x) ∈ Φ) (hg : ∀ y, g y ≠ 0 → (t, j y) ∈ Φ) :
    hammingNorm f + hammingNorm g ≤ #(Φ.filter (·.1 = t)) := by
  classical
  set S1 : Finset X := {x | f x ≠ 0}
  set S2 : Finset Y := {y | g y ≠ 0}
  let e1 : X ↪ Fin T × Loc := ⟨fun x => (t, i x), fun a b h => hi (by simpa using h)⟩
  let e2 : Y ↪ Fin T × Loc := ⟨fun y => (t, j y), fun a b h => hj (by simpa using h)⟩
  have hsub : S1.map e1 ∪ S2.map e2 ⊆ Φ.filter (·.1 = t) := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨hf x (Finset.mem_filter.1 hx).2, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨hg y (Finset.mem_filter.1 hy).2, rfl⟩
  have hdisj : Disjoint (S1.map e1) (S2.map e2) := by
    refine Finset.disjoint_left.2 fun z hz1 hz2 => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hz1
    obtain ⟨y, -, h⟩ := Finset.mem_map.1 hz2
    have h' : ((t, j y) : Fin T × Loc) = (t, i x) := h
    exact hij x y (Prod.ext_iff.1 h').2.symm
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at this
  exact this

variable (CA CB) in
/-- The locations of a round of the Pauli memory: a qubit, a measured bit of a `Z`-check or a
measured bit of an `X`-check. -/
abbrev RoundLocP := Sq A B ⊕ (ZRow CA CB ⊕ XRow CA CB)

omit [Group G] [DecidableEq G] in
/-- A round of the Pauli memory has at most `5 |G| Δ²` locations. -/
theorem card_roundLocP_le (hA : A.card = Δ) (hB : B.card = Δ) :
    Fintype.card (RoundLocP CA CB) ≤ 5 * Fintype.card G * Δ ^ 2 := by
  have hP : Module.finrank F2 (zLoc CA CB) ≤ Δ ^ 2 := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, hA, hB, sq]
  have hP' : Module.finrank F2 (xLoc CA CB) ≤ Δ ^ 2 := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, hA, hB, sq]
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
  have hΔ1 : (1 : ℝ) ≤ Δ ^ 2 := by
    have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    nlinarith
  refine ⟨?_, fun Φ hΦ xX xZ ζZ ζX fX fZ LX LZ LFX LFZ hf hζZ hζX hrX hfX hxX hrZ hfZ hxZ hX0
    hZ0 hrFX hfFX hrFZ hfFZ => ⟨?_, ?_⟩⟩
  · refine (sum_bad_le hw k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hc : ((Fintype.card (RoundLocP CA CB)).choose (k + 1) : ℝ) ≤
        ((5 * Fintype.card G * Δ ^ 2).choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (k + 1) (card_roundLocP_le hA hB)
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hp0 _)).trans ?_
    exact choose_mul_pow_le_half_pow _ _ (Nat.succ_pos k) hp0 (by push_cast at hp ⊢; linarith)
  · refine singleShot_memory_measured_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL
      hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig hdistX T xX ζZ fX LX hrX hfX hxX hX0
      (fun t ht => ?_) hbk hn1 hn2 hXd hb1 hb2 hbX LFX hrFX hfFX
    have h := hammingNorm_add_le_of_disjoint Φ ⟨t, ht⟩ (Sum.inl : Sq A B → RoundLocP CA CB)
      (fun r => Sum.inr (Sum.inl r)) Sum.inl_injective
      (fun a b h => by simpa using h) (fun _ _ h => by simp at h) (fX t) (ζZ t)
      (fun q hq => hf ⟨t, ht⟩ q (Or.inl hq)) (fun r hr => hζZ ⟨t, ht⟩ r hr)
    have h' : (hammingNorm (fX t) : ℝ) + hammingNorm (ζZ t) ≤ k := by
      exact_mod_cast h.trans (hΦ ⟨t, ht⟩)
    have hf0 : (0 : ℝ) ≤ hammingNorm (fX t) := Nat.cast_nonneg _
    nlinarith
  · refine singleShot_memory_Z_measured_of_faults hε hε1 hρ hα hδ hpe' hA hB hΔ hδd hdA' hdB' hL
      hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig hdistZ T xZ ζX fZ LZ hrZ hfZ hxZ hZ0
      (fun t ht => ?_) hbk hn1 hn2 hXd hb1 hb2 hbX LFZ hrFZ hfFZ
    have h := hammingNorm_add_le_of_disjoint Φ ⟨t, ht⟩ (Sum.inl : Sq A B → RoundLocP CA CB)
      (fun r => Sum.inr (Sum.inr r)) Sum.inl_injective
      (fun a b h => by simpa using h) (fun _ _ h => by simp at h) (fZ t) (ζX t)
      (fun q hq => hf ⟨t, ht⟩ q (Or.inr hq)) (fun r hr => hζX ⟨t, ht⟩ r hr)
    have h' : (hammingNorm (fZ t) : ℝ) + hammingNorm (ζX t) ≤ k := by
      exact_mod_cast h.trans (hΦ ⟨t, ht⟩)
    have hf0 : (0 : ℝ) ≤ hammingNorm (fZ t) := Nat.cast_nonneg _
    nlinarith

end QuantumTanner
