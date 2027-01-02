/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Amplitude
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoise
import FTQCLean.FT.Decoding.UnionFind.LocationNoise

/-!
# Local bounds on fault paths: the variants and the canonical predicates

The canonical predicates on weights of fault paths are `IsLocalStochastic w p` (probabilities,
Gottesman, Definition 14.1) and `IsLocallyBounded W p` (norms of signed or operator-valued
weights, Gottesman, eqs. (15.41)–(15.42)), both with a rate per location. Two variants state the
same kind of bound differently:

* `SignedNoise.IsLocalBounded W C p` bounds the superset sums by `C * p ^ #S`: a constant rate and a
  prefactor;
* `IsLocationStochastic loc w p` (Yoshida–Lake–Yamasaki) is a distribution of sets of *labelled*
  faults, at most one at each location, with the locations of a set `S` all faulty with
  probability at most `p ^ #S`.

This file relates each to the canonical predicate. The direction from `IsLocalStochastic` to
`IsLocationStochastic` is `IsLocalStochastic.isLocationStochastic` in
`FTQCLean.FT.Decoding.UnionFind.LocationNoise`; the reverse direction is here.

## Main statements

* `SignedNoise.isLocalBounded_one_iff`: with prefactor `1`, `IsLocalBounded W 1 p` is
  `IsLocallyBounded W` with the constant rate `p`.
* `SignedNoise.isLocalBounded_iff_smul`: with a positive prefactor `C`, `IsLocalBounded W C p` is
  `IsLocallyBounded (C⁻¹ • W)` with the constant rate `p`.
* `IsLocallyBounded.isLocalBounded`: rates at most `p` give `IsLocalBounded W 1 p`.
* `IsLocationStochastic.isLocalStochastic_locSet`: the set of faulty locations of a location
  stochastic distribution is local stochastic with the constant rate `p`.
-/

open Finset

section Amplitude

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {V : Type*} [NormedAddCommGroup V]

/-- **`IsLocalBounded` with prefactor `1` is `IsLocallyBounded` with a constant rate.** -/
theorem SignedNoise.isLocalBounded_one_iff (W : Finset Loc → V) (p : ℝ) :
    SignedNoise.IsLocalBounded W 1 p ↔ IsLocallyBounded W (fun _ => p) := by
  simp only [SignedNoise.IsLocalBounded, IsLocallyBounded, one_mul, prod_const]

/-- **`IsLocalBounded` with a positive prefactor `C`** is `IsLocallyBounded` of the weight divided
by `C`, with a constant rate. -/
theorem SignedNoise.isLocalBounded_iff_smul [NormedSpace ℝ V] (W : Finset Loc → V) {C : ℝ}
    (hC : 0 < C) (p : ℝ) :
    SignedNoise.IsLocalBounded W C p ↔ IsLocallyBounded (C⁻¹ • W) (fun _ => p) := by
  simp only [SignedNoise.IsLocalBounded, IsLocallyBounded, prod_const, Pi.smul_apply,
    ← smul_sum, norm_smul, norm_inv, Real.norm_of_nonneg hC.le]
  refine forall_congr' fun S => ?_
  rw [inv_mul_le_iff₀ hC]

/-- A locally bounded weight whose rates are at most `p` satisfies `IsLocalBounded` with
prefactor `1` and rate `p`. -/
theorem IsLocallyBounded.isLocalBounded {W : Finset Loc → V} {q : Loc → ℝ} {p : ℝ}
    (h : IsLocallyBounded W q) (hq0 : ∀ l, 0 ≤ q l) (hq : ∀ l, q l ≤ p) :
    SignedNoise.IsLocalBounded W 1 p := by
  intro S
  rw [one_mul, ← prod_const]
  exact (h S).trans (prod_le_prod₀ (fun l _ => hq0 l) fun l _ => hq l)

end Amplitude

section Location

variable {ι Loc : Type*} [Fintype ι] [Fintype Loc] [DecidableEq Loc]

/-- **The faulty locations of a location stochastic distribution are local stochastic noise**
with the constant rate `p` (the reverse of `IsLocalStochastic.isLocationStochastic`). The
weight on sets of locations is the distribution of the set `loc '' Φ` of faulty locations. -/
theorem IsLocationStochastic.isLocalStochastic_locSet {loc : ι → Loc} {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocationStochastic loc w p) (hp : 0 ≤ p) :
    IsLocalStochastic (_root_.pushWeight (fun μ => some (loc μ)) w) (fun _ => p) := by
  have h1 := h.pushWeight hp (fun μ => some (loc μ)) (fun l => {l})
    (fun μ e he => by simp only [Option.some.injEq] at he; simp [he]) (N := 1)
    (fun _ => by simp)
  simpa using h1

end Location
