/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedMuller.Distance
import FTQCLean.Stabilizer.CSS

/-!
# Quantum Reed-Muller codes

This file constructs the general CSS quantum Reed-Muller code family `QRM(r₁, r₂, m)` from the
classical binary Reed-Muller codes `R(r, m)`, together with the punctured quantum Reed-Muller
family and the `[[15, 1, 3]]` punctured quantum Reed-Muller code `QRM15` supporting a transversal
non-Clifford `T` gate.

For `r₁ + r₂ < m`, we have `R(r₁, m) ≤ R(m - r₂ - 1, m) = R(r₂, m)⊥`, so `C_X = R(r₁, m)` and
`C_Z = R(r₂, m)` define a CSS code on `2 ^ m` qubits of stabilizer rank
`∑_{j ≤ r₁} C(m, j) + ∑_{j ≤ r₂} C(m, j)`, `X`-distance at least `2 ^ (r₂ + 1)` and `Z`-distance
at least `2 ^ (r₁ + 1)` (with exact equality whenever `r₁ + r₂ + 1 < m`). Notable members include
the self-dual doubly-even `[[16, 6, 4]]` hypercube code (`r₁ = r₂ = 1, m = 4`) and the `[[8, 3, 2]]`
3D cube code (`r₁ = 0, r₂ = 1, m = 3`).

Puncturing at the origin `0 : Fin m → ZMod 2` and removing the all-ones constant vector yields
even-weight punctured Reed-Muller codes whose duals are full punctured Reed-Muller codes. For
`m = 4, r₁ = 1, r₂ = 2`, this produces the `[[15, 1, 3]]` quantum Reed-Muller code `QRM15` with
`X`-distance `7`, `Z`-distance `3`, and triorthogonal / weight-divisibility properties
(`8 ∣ wt(x)`, `4 ∣ wt(x * y)`, `2 ∣ wt(x * y * z)`, and `wt(1 + x) ≡ 7 (mod 8)` for `x, y, z ∈ C_X`)
which imply that transversal `T^{⊗ 15}` preserves the code space and implements logical `T†`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 5.1 and Chapter 13; S. Bravyi and A. Kitaev (2005); D. Bluvstein et al. (2024,
2025).

## Main definitions

* `quantumReedMuller r₁ r₂ m h`: the CSS code `QRM(r₁, r₂, m)` with `C_X = R(r₁, m)` and
  `C_Z = R(r₂, m)` on `Fin m → ZMod 2`.
* `quantumReedMuller_1_1_4`: the `[[16, 6, 4]]` hypercube CSS code.
* `quantumReedMuller_0_1_3`: the `[[8, 3, 2]]` 3D cube CSS code.
* `puncturedMonomial`, `puncturedReedMuller`, `puncturedReedMullerEven`: punctured Reed-Muller
  codes on nonzero points `{x : Fin m → ZMod 2 // x ≠ 0}`.
* `puncturedQuantumReedMuller r₁ r₂ m h`: the punctured CSS quantum Reed-Muller family.
* `QRM15`: the `[[15, 1, 3]]` punctured quantum Reed-Muller code.

## Main statements

* `rank_quantumReedMuller`, `numLogical_quantumReedMuller_add`: rank and encoded-qubit count of
  `quantumReedMuller`.
* `xDistance_quantumReedMuller_ge`, `zDistance_quantumReedMuller_ge`,
  `distance_quantumReedMuller_ge`: distance lower bounds for `quantumReedMuller`.
* `xDistance_quantumReedMuller`, `zDistance_quantumReedMuller`, `distance_quantumReedMuller`:
  exact distances of `quantumReedMuller` when `r₁ + r₂ + 1 < m`.
* `numLogical_quantumReedMuller_1_1_4`, `distance_quantumReedMuller_1_1_4`,
  `isSelfDual_quantumReedMuller_1_1_4`, `isDoublyEven_quantumReedMuller_1_1_4`: parameters and
  properties of the `[[16, 6, 4]]` code.
* `QRM15.card`, `QRM15.rank_eq`, `QRM15.numLogical_eq`, `QRM15.xDistance_eq`,
  `QRM15.zDistance_eq`, `QRM15.distance_eq`: exact `[[15, 1, 3]]` parameters of `QRM15`.
* `QRM15.eight_dvd_hammingNorm_C_X`, `QRM15.four_dvd_hammingNorm_mul_C_X`,
  `QRM15.two_dvd_hammingNorm_triple_C_X`, `QRM15.hammingNorm_one_add_mod_eight`: triorthogonality
  and weight-divisibility properties of `QRM15`.
* `QRM15.diagonal_pow_hammingNorm_mulVec_cosetState_zero`,
  `QRM15.diagonal_pow_hammingNorm_mulVec_cosetState_one`,
  `QRM15.diagonal_pow_hammingNorm_mem_codeSpace`: transversal `T` action on the `QRM15` code space.
-/

open Finset Function Module Matrix

/-! ### Helper lemmas for Reed-Muller monomials -/

/-- A Reed-Muller monomial of degree strictly greater than `r` does not lie in `R(r, m)`. -/
theorem reedMullerMonomial_notMem_reedMuller {r m : ℕ} {S : Finset (Fin m)} (hS : r < #S) :
    reedMullerMonomial S ∉ reedMuller r m := by
  classical
  intro hmem
  have hspan : reedMuller r m = Submodule.span (ZMod 2)
      (Set.range (reedMullerMonomial ∘ (Subtype.val : {T : Finset (Fin m) // #T ≤ r} → _))) := by
    rw [reedMuller, Set.range_comp, Subtype.range_coe_subtype]
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  let g : Finset (Fin m) → ZMod 2 :=
    fun T => (if hT : #T ≤ r then c ⟨T, hT⟩ else 0) - if T = S then 1 else 0
  have hsum : ∑ T : Finset (Fin m), g T • reedMullerMonomial T = 0 := by
    simp only [g, sub_smul, sum_sub_distrib, ite_smul, zero_smul, one_smul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    have h1 : (∑ T : Finset (Fin m),
        (if hT : #T ≤ r then c ⟨T, hT⟩ else 0) • reedMullerMonomial T) =
        ∑ T : {T : Finset (Fin m) // #T ≤ r}, c T • reedMullerMonomial T.val := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin m) => #T ≤ r) univ)]
      · refine Finset.sum_bij (fun T hT => ⟨T, (mem_filter.1 hT).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ hEq => Subtype.mk.inj hEq)
          (fun T _ => ⟨T.val, mem_filter.2 ⟨mem_univ _, T.property⟩, rfl⟩)
          (fun T hT => by simp [(mem_filter.1 hT).2])
      · intro T _ hT
        have hnot : ¬ #T ≤ r := by simpa using hT
        simp [hnot]
    rw [h1]
    simpa [Function.comp_apply] using sub_eq_zero.2 hc
  have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_reedMullerMonomial m) g hsum S
  have hnot : ¬ #S ≤ r := not_le.2 hS
  simp only [g, dite_eq_right hnot, ↓reduceIte, zero_sub, neg_eq_zero, one_ne_zero] at h0

/-- Every codeword of `R(1, m)` with `m ≥ 1` has Hamming weight divisible by `2 ^ (m - 1)`. -/
theorem two_pow_sub_one_dvd_hammingNorm_reedMuller_one {m : ℕ} (hm : 1 ≤ m)
    {x : (Fin m → ZMod 2) → ZMod 2} (hx : x ∈ reedMuller 1 m) :
    2 ^ (m - 1) ∣ hammingNorm x := by
  by_cases h0 : x = 0
  · simp [h0]
  · by_cases h1 : x = 1
    · subst h1
      have hw := hammingNorm_reedMullerMonomial (∅ : Finset (Fin m))
      simp only [reedMullerMonomial_empty, card_empty, pow_zero, mul_one] at hw
      rw [hw]
      exact pow_dvd_pow 2 (by omega)
    · have hw := two_mul_hammingNorm_of_mem_reedMuller_one hx h0 h1
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpow] at hw
      have hEq : hammingNorm x = 2 ^ (m - 1) := Nat.eq_of_mul_eq_mul_left two_pos hw
      rw [hEq]

/-! ### General Quantum Reed-Muller CSS codes -/

/-- The quantum Reed-Muller CSS code `QRM(r₁, r₂, m)` on `2 ^ m` qubits for `r₁ + r₂ < m`, with
`X`-stabilizers `R(r₁, m)` and `Z`-stabilizers `R(r₂, m)`. Since `r₁ ≤ m - r₂ - 1`,
`R(r₁, m) ≤ R(m - r₂ - 1, m) = R(r₂, m)⊥` (Gottesman, Section 5.1 / Chapter 13). -/
def quantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) : CSSCode (Fin m → ZMod 2) where
  C_X := reedMuller r₁ m
  C_Z := reedMuller r₂ m
  orth := by
    obtain ⟨s, hs⟩ : ∃ s, m = r₂ + s + 1 := ⟨m - r₂ - 1, by omega⟩
    rw [hs, dual_reedMuller]
    exact reedMuller_mono (by omega) _

@[simp] theorem quantumReedMuller_C_X (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (quantumReedMuller r₁ r₂ m h).C_X = reedMuller r₁ m :=
  rfl

@[simp] theorem quantumReedMuller_C_Z (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (quantumReedMuller r₁ r₂ m h).C_Z = reedMuller r₂ m :=
  rfl

/-- The dual of `C_Z` in `QRM(r₁, r₂, m)` is `R(m - r₂ - 1, m)`. -/
theorem dual_C_Z_quantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (quantumReedMuller r₁ r₂ m h).C_Z.dual = reedMuller (m - r₂ - 1) m := by
  obtain ⟨s, rfl⟩ : ∃ s, m = r₂ + s + 1 := ⟨m - r₂ - 1, by omega⟩
  rw [quantumReedMuller_C_Z, dual_reedMuller]
  congr 1
  omega

/-- The dual of `C_X` in `QRM(r₁, r₂, m)` is `R(m - r₁ - 1, m)`. -/
theorem dual_C_X_quantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (quantumReedMuller r₁ r₂ m h).C_X.dual = reedMuller (m - r₁ - 1) m := by
  obtain ⟨s, rfl⟩ : ∃ s, m = r₁ + s + 1 := ⟨m - r₁ - 1, by omega⟩
  rw [quantumReedMuller_C_X, dual_reedMuller]
  congr 1
  omega

/-- Swapping `X` and `Z` stabilizers in `QRM(r₁, r₂, m)` yields `QRM(r₂, r₁, m)`. -/
theorem dual_quantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (quantumReedMuller r₁ r₂ m h).dual = quantumReedMuller r₂ r₁ m (by omega) :=
  rfl

/-- `QRM(r, r, m)` is a self-dual CSS code whenever `2 * r < m`. -/
theorem isSelfDual_quantumReedMuller (r m : ℕ) (h : r + r < m) :
    (quantumReedMuller r r m h).IsSelfDual :=
  rfl

/-- `QRM(1, r₂, m)` is doubly even whenever `m ≥ 3`. -/
theorem isDoublyEven_quantumReedMuller_one (r₂ m : ℕ) (h : 1 + r₂ < m) (hm : 3 ≤ m) :
    (quantumReedMuller 1 r₂ m h).IsDoublyEven := by
  intro x hx
  have hpow : (4 : ℕ) ∣ 2 ^ (m - 1) := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_dvd_pow 2 (by omega)
  exact hpow.trans (two_pow_sub_one_dvd_hammingNorm_reedMuller_one (by omega) hx)

/-- The stabilizer rank of `QRM(r₁, r₂, m)` is `∑_{j ≤ r₁} C(m, j) + ∑_{j ≤ r₂} C(m, j)`. -/
theorem rank_quantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (quantumReedMuller r₁ r₂ m h).toStabCode.rank =
      (∑ j ∈ range (r₁ + 1), m.choose j) + ∑ j ∈ range (r₂ + 1), m.choose j := by
  rw [CSSCode.rank_toStabCode, quantumReedMuller_C_X, quantumReedMuller_C_Z, finrank_reedMuller,
    finrank_reedMuller]

/-- The number of encoded qubits `k` of `QRM(r₁, r₂, m)` satisfies
`k + ∑_{j ≤ r₁} C(m, j) + ∑_{j ≤ r₂} C(m, j) = 2 ^ m`. -/
theorem numLogical_quantumReedMuller_add (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (quantumReedMuller r₁ r₂ m h).toStabCode.numLogical +
        (∑ j ∈ range (r₁ + 1), m.choose j) + (∑ j ∈ range (r₂ + 1), m.choose j) =
      2 ^ m := by
  have h1 := (quantumReedMuller r₁ r₂ m h).numLogical_toStabCode_add
  rw [quantumReedMuller_C_X, quantumReedMuller_C_Z, finrank_reedMuller, finrank_reedMuller] at h1
  simpa using h1

/-- The `X`-distance of `QRM(r₁, r₂, m)` is at least `2 ^ (r₂ + 1)`. -/
theorem xDistance_quantumReedMuller_ge (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    ((2 ^ (r₂ + 1) : ℕ) : ℕ∞) ≤ (quantumReedMuller r₁ r₂ m h).xDistance := by
  have h1 := (quantumReedMuller r₁ r₂ m h).minDist_dual_le_xDistance
  rw [dual_C_Z_quantumReedMuller] at h1
  have h2 := pow_le_minDist_reedMuller m (m - r₂ - 1)
  have hexp : m - (m - r₂ - 1) = r₂ + 1 := by omega
  rw [hexp] at h2
  exact h2.trans h1

/-- The `Z`-distance of `QRM(r₁, r₂, m)` is at least `2 ^ (r₁ + 1)`. -/
theorem zDistance_quantumReedMuller_ge (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    ((2 ^ (r₁ + 1) : ℕ) : ℕ∞) ≤ (quantumReedMuller r₁ r₂ m h).zDistance := by
  rw [← CSSCode.xDistance_dual, dual_quantumReedMuller]
  exact xDistance_quantumReedMuller_ge r₂ r₁ m (by omega)

/-- The stabilizer distance of `QRM(r₁, r₂, m)` is at least `min (2 ^ (r₁ + 1)) (2 ^ (r₂ + 1))`. -/
theorem distance_quantumReedMuller_ge (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    ((min (2 ^ (r₁ + 1)) (2 ^ (r₂ + 1)) : ℕ) : ℕ∞) ≤
      (quantumReedMuller r₁ r₂ m h).toStabCode.distance := by
  rw [CSSCode.distance_toStabCode, (Nat.mono_cast : Monotone (Nat.cast : ℕ → ℕ∞)).map_min, min_comm]
  exact min_le_min (xDistance_quantumReedMuller_ge r₁ r₂ m h)
    (zDistance_quantumReedMuller_ge r₁ r₂ m h)

/-- When `r₁ + r₂ + 1 < m`, the `X`-distance of `QRM(r₁, r₂, m)` is exactly `2 ^ (r₂ + 1)`. -/
theorem xDistance_quantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ + 1 < m) :
    (quantumReedMuller r₁ r₂ m (by omega)).xDistance = ((2 ^ (r₂ + 1) : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (xDistance_quantumReedMuller_ge r₁ r₂ m (by omega))
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
    (n := m - r₂ - 1) (by simp; omega)
  have hmem : reedMullerMonomial S ∈ (quantumReedMuller r₁ r₂ m (by omega)).C_Z.dual := by
    rw [dual_C_Z_quantumReedMuller]
    exact reedMullerMonomial_mem_reedMuller hS.le
  have hnot : reedMullerMonomial S ∉ (quantumReedMuller r₁ r₂ m (by omega)).C_X := by
    rw [quantumReedMuller_C_X]
    exact reedMullerMonomial_notMem_reedMuller (by omega)
  have hw := hammingNorm_reedMullerMonomial S
  have hpow : 2 ^ m = 2 ^ (r₂ + 1) * 2 ^ #S := by
    rw [← pow_add, hS]
    congr 1
    omega
  have hw' : hammingNorm (reedMullerMonomial S) = 2 ^ (r₂ + 1) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos two_pos #S) (hw.trans hpow)
  have hle : (quantumReedMuller r₁ r₂ m (by omega)).xDistance ≤
      (hammingNorm (reedMullerMonomial S) : ℕ∞) :=
    iInf_le (fun x : {x : (Fin m → ZMod 2) → F2 //
      x ∈ (quantumReedMuller r₁ r₂ m (by omega)).C_Z.dual ∧
      x ∉ (quantumReedMuller r₁ r₂ m (by omega)).C_X} => (hammingNorm x.val : ℕ∞))
      ⟨reedMullerMonomial S, hmem, hnot⟩
  simpa [hw'] using hle

/-- When `r₁ + r₂ + 1 < m`, the `Z`-distance of `QRM(r₁, r₂, m)` is exactly `2 ^ (r₁ + 1)`. -/
theorem zDistance_quantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ + 1 < m) :
    (quantumReedMuller r₁ r₂ m (by omega)).zDistance = ((2 ^ (r₁ + 1) : ℕ) : ℕ∞) := by
  rw [← CSSCode.xDistance_dual, dual_quantumReedMuller]
  exact xDistance_quantumReedMuller r₂ r₁ m (by omega)

/-- When `r₁ + r₂ + 1 < m`, the distance of `QRM(r₁, r₂, m)` is exactly
`min (2 ^ (r₁ + 1)) (2 ^ (r₂ + 1))`. -/
theorem distance_quantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ + 1 < m) :
    (quantumReedMuller r₁ r₂ m (by omega)).toStabCode.distance =
      ((min (2 ^ (r₁ + 1)) (2 ^ (r₂ + 1)) : ℕ) : ℕ∞) := by
  rw [CSSCode.distance_toStabCode, xDistance_quantumReedMuller r₁ r₂ m h,
    zDistance_quantumReedMuller r₁ r₂ m h,
    (Nat.mono_cast : Monotone (Nat.cast : ℕ → ℕ∞)).map_min, min_comm]

/-! #### Notable instances: the `[[16, 6, 4]]` hypercube code and `[[8, 3, 2]]` 3D cube code -/

/-- The `[[16, 6, 4]]` self-dual doubly-even quantum Reed-Muller hypercube code `QRM(1, 1, 4)`
(used in neutral-atom fault-tolerant demonstrations, e.g. Bluvstein et al. 2025). -/
abbrev quantumReedMuller_1_1_4 : CSSCode (Fin 4 → ZMod 2) :=
  quantumReedMuller 1 1 4 (by omega)

/-- The `[[16, 6, 4]]` hypercube code lives on `16` physical qubits. -/
theorem card_quantumReedMuller_1_1_4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by
  simp

/-- The `[[16, 6, 4]]` hypercube code has stabilizer rank `10`. -/
theorem rank_quantumReedMuller_1_1_4 : quantumReedMuller_1_1_4.toStabCode.rank = 10 := by
  rw [rank_quantumReedMuller]
  decide

/-- The `[[16, 6, 4]]` hypercube code encodes `6` logical qubits. -/
theorem numLogical_quantumReedMuller_1_1_4 :
    quantumReedMuller_1_1_4.toStabCode.numLogical = 6 := by
  have h := numLogical_quantumReedMuller_add 1 1 4 (by omega)
  have hs : ∑ j ∈ range 2, Nat.choose 4 j = 5 := by decide
  dsimp only [quantumReedMuller_1_1_4]
  rw [hs] at h
  omega

/-- The `[[16, 6, 4]]` hypercube code is a self-dual CSS code. -/
theorem isSelfDual_quantumReedMuller_1_1_4 : quantumReedMuller_1_1_4.IsSelfDual :=
  isSelfDual_quantumReedMuller 1 4 (by omega)

/-- The `[[16, 6, 4]]` hypercube code is doubly even. -/
theorem isDoublyEven_quantumReedMuller_1_1_4 : quantumReedMuller_1_1_4.IsDoublyEven :=
  isDoublyEven_quantumReedMuller_one 1 4 (by omega) (by omega)

/-- The `[[16, 6, 4]]` hypercube code has `X`-distance `4`. -/
theorem xDistance_quantumReedMuller_1_1_4 : quantumReedMuller_1_1_4.xDistance = 4 := by
  simpa using xDistance_quantumReedMuller 1 1 4 (by omega)

/-- The `[[16, 6, 4]]` hypercube code has `Z`-distance `4`. -/
theorem zDistance_quantumReedMuller_1_1_4 : quantumReedMuller_1_1_4.zDistance = 4 := by
  simpa using zDistance_quantumReedMuller 1 1 4 (by omega)

/-- The `[[16, 6, 4]]` hypercube code has exact stabilizer distance `4`. -/
theorem distance_quantumReedMuller_1_1_4 :
    quantumReedMuller_1_1_4.toStabCode.distance = 4 := by
  simpa using distance_quantumReedMuller 1 1 4 (by omega)

/-- The `[[8, 3, 2]]` 3D cube quantum Reed-Muller code `QRM(0, 1, 3)`. -/
abbrev quantumReedMuller_0_1_3 : CSSCode (Fin 3 → ZMod 2) :=
  quantumReedMuller 0 1 3 (by omega)

/-- The `[[8, 3, 2]]` code lives on `8` physical qubits. -/
theorem card_quantumReedMuller_0_1_3 : Fintype.card (Fin 3 → ZMod 2) = 8 := by
  simp

/-- The `[[8, 3, 2]]` code has stabilizer rank `5`. -/
theorem rank_quantumReedMuller_0_1_3 : quantumReedMuller_0_1_3.toStabCode.rank = 5 := by
  rw [rank_quantumReedMuller]
  decide

/-- The `[[8, 3, 2]]` code encodes `3` logical qubits. -/
theorem numLogical_quantumReedMuller_0_1_3 :
    quantumReedMuller_0_1_3.toStabCode.numLogical = 3 := by
  have h := numLogical_quantumReedMuller_add 0 1 3 (by omega)
  have h0 : ∑ j ∈ range 1, Nat.choose 3 j = 1 := by decide
  have h1 : ∑ j ∈ range 2, Nat.choose 3 j = 4 := by decide
  dsimp only [quantumReedMuller_0_1_3]
  rw [h0, h1] at h
  omega

/-- The `[[8, 3, 2]]` code has `X`-distance `4`. -/
theorem xDistance_quantumReedMuller_0_1_3 : quantumReedMuller_0_1_3.xDistance = 4 := by
  simpa using xDistance_quantumReedMuller 0 1 3 (by omega)

/-- The `[[8, 3, 2]]` code has `Z`-distance `2`. -/
theorem zDistance_quantumReedMuller_0_1_3 : quantumReedMuller_0_1_3.zDistance = 2 := by
  simpa using zDistance_quantumReedMuller 0 1 3 (by omega)

/-- The `[[8, 3, 2]]` code has exact stabilizer distance `2`. -/
theorem distance_quantumReedMuller_0_1_3 :
    quantumReedMuller_0_1_3.toStabCode.distance = 2 := by
  simpa using distance_quantumReedMuller 0 1 3 (by omega)

/-! ### Punctured Reed-Muller codes and weight divisibility -/

/-- The number of nonzero vectors in `Fin m → ZMod 2` is `2 ^ m - 1`. -/
theorem card_ne_zero_fin_fun (m : ℕ) :
    Fintype.card {x : Fin m → ZMod 2 // x ≠ 0} + 1 = 2 ^ m := by
  have h := (isHammingMatrix_binaryHammingMatrix (Fin m)).card
  simpa using h

/-- A Reed-Muller monomial restricted to the nonzero points `{x : Fin m → ZMod 2 // x ≠ 0}`. -/
def puncturedMonomial {m : ℕ} (S : Finset (Fin m)) :
    {x : Fin m → ZMod 2 // x ≠ 0} → ZMod 2 :=
  fun x => reedMullerMonomial S x.val

@[simp] theorem puncturedMonomial_apply {m : ℕ} (S : Finset (Fin m))
    (x : {x : Fin m → ZMod 2 // x ≠ 0}) :
    puncturedMonomial S x = ∏ i ∈ S, x.val i :=
  rfl

@[simp] theorem puncturedMonomial_empty {m : ℕ} :
    puncturedMonomial (∅ : Finset (Fin m)) = 1 := by
  ext x
  simp

@[simp] theorem puncturedMonomial_singleton {m : ℕ} (i : Fin m) :
    puncturedMonomial {i} = fun x : {x : Fin m → ZMod 2 // x ≠ 0} => x.val i := by
  ext x
  simp

/-- The sum of all Reed-Muller monomials is the indicator function of `0 : Fin m → ZMod 2`. -/
theorem sum_reedMullerMonomial_eq_indicator_zero {m : ℕ} (x : Fin m → ZMod 2) :
    (∑ S : Finset (Fin m), reedMullerMonomial S x) = if x = 0 then 1 else 0 := by
  have hprod : ∏ i : Fin m, (1 + x i) = ∑ S : Finset (Fin m), reedMullerMonomial S x := by
    have haux : ∀ T : Finset (Fin m),
        ∏ i ∈ T, (1 + x i) = ∑ S ∈ T.powerset, ∏ i ∈ S, x i := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [prod_insert ha, ih, add_mul, one_mul, mul_sum, powerset_insert, sum_union]
        · congr 1
          rw [sum_image]
          · refine sum_congr rfl fun S hS => ?_
            have haS : a ∉ S := fun h => ha (mem_powerset.1 hS h)
            rw [prod_insert haS]
          · intro S₁ hS₁ S₂ hS₂ hEq
            have ha₁ : a ∉ S₁ := fun h => ha (mem_powerset.1 hS₁ h)
            have ha₂ : a ∉ S₂ := fun h => ha (mem_powerset.1 hS₂ h)
            simpa [erase_insert ha₁, erase_insert ha₂] using congrArg (fun U => U.erase a) hEq
        · rw [disjoint_left]
          intro U hU hU'
          obtain ⟨S, -, rfl⟩ := mem_image.1 hU'
          exact ha (mem_powerset.1 hU (mem_insert_self a S))
    simpa [reedMullerMonomial_apply, powerset_univ] using haux univ
  rw [← hprod]
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [ite_eq_right hx]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hj1 : x j = 1 := (ZMod.two_ne_zero_iff_eq_one (x j)).1 hj
    refine Finset.prod_eq_zero (mem_univ j) ?_
    rw [hj1]
    decide

/-- Punctured Reed-Muller monomials of degree strictly less than `m` are linearly independent. -/
theorem linearIndependent_puncturedMonomial_lt (m : ℕ) :
    LinearIndependent (ZMod 2)
      (fun S : {S : Finset (Fin m) // #S < m} => puncturedMonomial S.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let g' : Finset (Fin m) → ZMod 2 := fun T => if hT : #T < m then g ⟨T, hT⟩ else 0
  let f : (Fin m → ZMod 2) → ZMod 2 := ∑ T : Finset (Fin m), g' T • reedMullerMonomial T
  have hf_eq : ∀ x : Fin m → ZMod 2,
      f x = ∑ S : {S : Finset (Fin m) // #S < m}, g S • reedMullerMonomial S.val x := by
    intro x
    simp only [f, Finset.sum_apply, Pi.smul_apply]
    rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin m) => #T < m) univ)]
    · refine Finset.sum_bij (fun T hT => ⟨T, (mem_filter.1 hT).2⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ hEq => Subtype.mk.inj hEq)
        (fun T _ => ⟨T.val, mem_filter.2 ⟨mem_univ _, T.property⟩, rfl⟩)
        (fun T hT => by simp [g', (mem_filter.1 hT).2])
    · intro T _ hT
      have hnot : ¬ #T < m := by simpa using hT
      simp [g', hnot]
  have hf_zero : ∀ x : Fin m → ZMod 2, x ≠ 0 → f x = 0 := by
    intro x hx
    rw [hf_eq x]
    have hgx := congrFun hg ⟨x, hx⟩
    simpa [Finset.sum_apply, puncturedMonomial] using hgx
  have hcomb : ∑ T : Finset (Fin m), (g' T - f 0) • reedMullerMonomial T = 0 := by
    ext x
    have hfx : ∑ T : Finset (Fin m), g' T * reedMullerMonomial T x = f x := by
      simp [f]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, sub_smul, Pi.sub_apply,
      sum_sub_distrib, smul_eq_mul, ← mul_sum, sum_reedMullerMonomial_eq_indicator_zero, hfx]
    by_cases hx : x = 0
    · subst hx
      simp
    · simp [hf_zero x hx, hx]
  have hli := Fintype.linearIndependent_iff.1 (linearIndependent_reedMullerMonomial m)
    (fun T => g' T - f 0) hcomb
  have huniv : g' univ = 0 := by
    simp only [g', card_univ, Fintype.card_fin, lt_self_iff_false, ↓reduceDIte]
  have hf0 : f 0 = 0 := by
    have hu := hli univ
    rw [huniv, zero_sub, neg_eq_zero] at hu
    exact hu
  intro S
  have hS := hli S.val
  rw [hf0, sub_zero] at hS
  simpa [g', S.property] using hS

/-- Two punctured monomials whose union is nonempty and has size strictly less than `m` are
orthogonal. -/
theorem dotProduct_puncturedMonomial {m : ℕ} {S T : Finset (Fin m)}
    (hne : (S ∪ T).Nonempty) (h : #(S ∪ T) < m) :
    puncturedMonomial S ⬝ᵥ puncturedMonomial T = 0 := by
  classical
  have h0 : reedMullerMonomial (S ∪ T) 0 = 0 := by
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero hi rfl
  have hmul : ∀ x : Fin m → ZMod 2,
      reedMullerMonomial S x * reedMullerMonomial T x = reedMullerMonomial (S ∪ T) x :=
    fun x => congrFun (reedMullerMonomial_mul S T) x
  have hsum : (∑ x : {x : Fin m → ZMod 2 // x ≠ 0}, reedMullerMonomial (S ∪ T) x.val) =
      ∑ x : Fin m → ZMod 2, reedMullerMonomial (S ∪ T) x := by
    rw [← Finset.sum_subtype (univ.filter fun x : Fin m → ZMod 2 => x ≠ 0) (fun _ => by simp)]
    rw [filter_ne', sum_erase_eq_sub (mem_univ 0), h0, sub_zero]
  change ∑ x : {x : Fin m → ZMod 2 // x ≠ 0},
    reedMullerMonomial S x.val * reedMullerMonomial T x.val = 0
  simp only [hmul]
  rw [hsum]
  have hd := dotProduct_reedMullerMonomial h
  rw [dotProduct] at hd
  simp only [hmul] at hd
  exact hd

/-- The punctured Reed-Muller code `R*(r, m)`: the restriction of `R(r, m)` to the nonzero
points `{x : Fin m → ZMod 2 // x ≠ 0}`. -/
def puncturedReedMuller (r m : ℕ) : LinearCode (ZMod 2) {x : Fin m → ZMod 2 // x ≠ 0} :=
  LinearCode.restrict Subtype.val (reedMuller r m)

/-- The punctured Reed-Muller code without the constant all-ones word: the span of punctured
monomials of degree `1 ≤ #S ≤ r`. -/
def puncturedReedMullerEven (r m : ℕ) : LinearCode (ZMod 2) {x : Fin m → ZMod 2 // x ≠ 0} :=
  Submodule.span (ZMod 2) (puncturedMonomial '' {S : Finset (Fin m) | 1 ≤ #S ∧ #S ≤ r})

/-- `puncturedReedMuller r m` is spanned by the punctured monomials of degree at most `r`. -/
theorem puncturedReedMuller_eq_span (r m : ℕ) :
    puncturedReedMuller r m =
      Submodule.span (ZMod 2) (puncturedMonomial '' {S : Finset (Fin m) | #S ≤ r}) := by
  rw [puncturedReedMuller, LinearCode.restrict, reedMuller, Submodule.map_span, ← Set.image_comp]
  rfl

theorem puncturedMonomial_mem_puncturedReedMuller {r m : ℕ} {S : Finset (Fin m)} (hS : #S ≤ r) :
    puncturedMonomial S ∈ puncturedReedMuller r m := by
  rw [puncturedReedMuller_eq_span]
  exact Submodule.subset_span ⟨S, hS, rfl⟩

theorem puncturedMonomial_mem_puncturedReedMullerEven {r m : ℕ} {S : Finset (Fin m)}
    (h1 : 1 ≤ #S) (hS : #S ≤ r) :
    puncturedMonomial S ∈ puncturedReedMullerEven r m :=
  Submodule.subset_span ⟨S, ⟨h1, hS⟩, rfl⟩

theorem puncturedReedMullerEven_le_puncturedReedMuller (r m : ℕ) :
    puncturedReedMullerEven r m ≤ puncturedReedMuller r m := by
  rw [puncturedReedMuller_eq_span, puncturedReedMullerEven]
  exact Submodule.span_mono (Set.image_mono fun _ hS => hS.2)

theorem puncturedReedMuller_mono {r r' : ℕ} (h : r ≤ r') (m : ℕ) :
    puncturedReedMuller r m ≤ puncturedReedMuller r' m := by
  rw [puncturedReedMuller_eq_span, puncturedReedMuller_eq_span]
  exact Submodule.span_mono (Set.image_mono fun _ hS => hS.trans h)

theorem one_mem_puncturedReedMuller (r m : ℕ) :
    (1 : {x : Fin m → ZMod 2 // x ≠ 0} → ZMod 2) ∈ puncturedReedMuller r m := by
  rw [← puncturedMonomial_empty]
  exact puncturedMonomial_mem_puncturedReedMuller (by simp)

/-- For `r < m`, the dimension of `puncturedReedMuller r m` is `∑_{j ≤ r} C(m, j)`. -/
theorem finrank_puncturedReedMuller {r m : ℕ} (h : r < m) :
    finrank (ZMod 2) (puncturedReedMuller r m) = ∑ j ∈ range (r + 1), m.choose j := by
  classical
  let emb : {S : Finset (Fin m) // #S ≤ r} → {S : Finset (Fin m) // #S < m} :=
    fun S => ⟨S.val, S.property.trans_lt h⟩
  have hemb : Function.Injective emb := fun S₁ S₂ hEq =>
    Subtype.ext (Subtype.mk.inj hEq)
  have hli : LinearIndependent (ZMod 2)
      (fun S : {S : Finset (Fin m) // #S ≤ r} => puncturedMonomial S.val) :=
    (linearIndependent_puncturedMonomial_lt m).comp emb hemb
  have hspan : puncturedReedMuller r m = Submodule.span (ZMod 2)
      (Set.range (fun S : {S : Finset (Fin m) // #S ≤ r} => puncturedMonomial S.val)) := by
    rw [puncturedReedMuller_eq_span, ← Subtype.range_coe_subtype (p := fun S : Finset (Fin m) =>
      #S ≤ r), ← Set.range_comp]
    rfl
  rw [hspan, finrank_span_eq_card hli, Fintype.card_subtype, card_finset_card_le]

/-- For `r < m`, the dimension of `puncturedReedMullerEven r m` satisfies
`dim (puncturedReedMullerEven r m) + 1 = ∑_{j ≤ r} C(m, j)`. -/
theorem finrank_puncturedReedMullerEven_add_one {r m : ℕ} (h : r < m) :
    finrank (ZMod 2) (puncturedReedMullerEven r m) + 1 = ∑ j ∈ range (r + 1), m.choose j := by
  classical
  let emb : {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ r} → {S : Finset (Fin m) // #S < m} :=
    fun S => ⟨S.val, S.property.2.trans_lt h⟩
  have hemb : Function.Injective emb := fun S₁ S₂ hEq =>
    Subtype.ext (Subtype.mk.inj hEq)
  have hli : LinearIndependent (ZMod 2)
      (fun S : {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ r} => puncturedMonomial S.val) :=
    (linearIndependent_puncturedMonomial_lt m).comp emb hemb
  have hspan : puncturedReedMullerEven r m = Submodule.span (ZMod 2)
      (Set.range (fun S : {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ r} =>
        puncturedMonomial S.val)) := by
    rw [puncturedReedMullerEven, ← Subtype.range_coe_subtype
      (p := fun S : Finset (Fin m) => 1 ≤ #S ∧ #S ≤ r), ← Set.range_comp]
    rfl
  rw [hspan, finrank_span_eq_card hli, Fintype.card_subtype]
  have hfilt : ({S : Finset (Fin m) | 1 ≤ #S ∧ #S ≤ r} : Finset (Finset (Fin m))) =
      ({S : Finset (Fin m) | #S ≤ r} : Finset (Finset (Fin m))).erase ∅ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq]
    constructor
    · rintro ⟨h1, hr⟩
      exact ⟨(Finset.card_pos.1 (by omega)).ne_empty, hr⟩
    · rintro ⟨hne, hr⟩
      exact ⟨Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hne), hr⟩
  have hempty : (∅ : Finset (Fin m)) ∈ ({S : Finset (Fin m) | #S ≤ r} : Finset _) := by
    simp
  rw [hfilt, card_erase_of_mem hempty, Nat.sub_add_cancel (card_pos.2 ⟨∅, hempty⟩),
    card_finset_card_le]

/-- `puncturedReedMuller r m` is spanned by `1` together with `puncturedReedMullerEven r m`. -/
theorem puncturedReedMuller_eq_span_insert_one (r m : ℕ) :
    puncturedReedMuller r m =
      Submodule.span (ZMod 2)
        (insert (1 : {x : Fin m → ZMod 2 // x ≠ 0} → ZMod 2)
          (puncturedReedMullerEven r m : Set _)) := by
  refine le_antisymm ?_ ?_
  · rw [puncturedReedMuller_eq_span, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    by_cases h0 : #S = 0
    · rw [card_eq_zero.1 h0, puncturedMonomial_empty]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _
        (puncturedMonomial_mem_puncturedReedMullerEven (Nat.pos_of_ne_zero h0) hS))
  · rw [Submodule.span_le, Set.insert_subset_iff]
    exact ⟨one_mem_puncturedReedMuller r m, puncturedReedMullerEven_le_puncturedReedMuller r m⟩

/-- For `r < m`, the all-ones vector does not lie in `puncturedReedMullerEven r m`. -/
theorem one_notMem_puncturedReedMullerEven {r m : ℕ} (h : r < m) :
    (1 : {x : Fin m → ZMod 2 // x ≠ 0} → ZMod 2) ∉ puncturedReedMullerEven r m := by
  intro hmem
  have heq : puncturedReedMuller r m = puncturedReedMullerEven r m := by
    rw [puncturedReedMuller_eq_span_insert_one, Set.insert_eq_of_mem hmem, Submodule.span_eq]
  have h1 := finrank_puncturedReedMuller h
  have h2 := finrank_puncturedReedMullerEven_add_one h
  rw [heq] at h1
  omega

/-- Every word of `puncturedReedMuller r m` lies either in `puncturedReedMullerEven r m` or in
its translate `1 + puncturedReedMullerEven r m`. -/
theorem mem_puncturedReedMuller_iff_mem_even_or_one_add {r m : ℕ}
    {u : {x : Fin m → ZMod 2 // x ≠ 0} → ZMod 2} :
    u ∈ puncturedReedMuller r m ↔
      u ∈ puncturedReedMullerEven r m ∨ ∃ x ∈ puncturedReedMullerEven r m, u = 1 + x := by
  rw [puncturedReedMuller_eq_span_insert_one, Submodule.mem_span_insert, Submodule.span_eq]
  constructor
  · rintro ⟨a, x, hx, rfl⟩
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · left; simpa using hx
    · right; exact ⟨x, hx, by simp⟩
  · rintro (hu | ⟨x, hx, rfl⟩)
    · exact ⟨0, u, hu, by simp⟩
    · exact ⟨1, x, hx, by simp⟩

/-- The punctured first-order Reed-Muller code without constants is the dual of the binary
Hamming code (the simplex code). -/
theorem puncturedReedMullerEven_one_eq_dual_binaryHammingCode (m : ℕ) :
    puncturedReedMullerEven 1 m = (binaryHammingCode (Fin m)).dual := by
  rw [binaryHammingCode, LinearCode.dual_ofCheck, LinearCode.ofGenerator, puncturedReedMullerEven]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
    obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm h2 h1)
    exact ⟨i, (puncturedMonomial_singleton i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨{i}, by simp, puncturedMonomial_singleton i⟩

/-- Duality of punctured Reed-Muller codes: for `m = r + s + 1`, the dual of
`puncturedReedMullerEven r m` is `puncturedReedMuller s m`. -/
theorem dual_puncturedReedMullerEven (r s : ℕ) :
    (puncturedReedMullerEven r (r + s + 1)).dual = puncturedReedMuller s (r + s + 1) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [puncturedReedMuller_eq_span, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    rw [SetLike.mem_coe, LinearCode.mem_dual]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨T, ⟨hT1, hTr⟩, rfl⟩ := hx
      have hne : (T ∪ S).Nonempty :=
        (card_pos.1 (by omega : 0 < #T)).mono subset_union_left
      refine dotProduct_puncturedMonomial hne ((card_union_le T S).trans_lt ?_)
      simp only [Set.mem_ofPred_eq] at hS
      omega
    | zero => exact zero_dotProduct _
    | add x x' _ _ hx hx' => rw [add_dotProduct, hx, hx', add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  · have hd := LinearCode.finrank_dual_add_finrank (puncturedReedMullerEven r (r + s + 1))
    have hcard := card_ne_zero_fin_fun (r + s + 1)
    have h1 := finrank_puncturedReedMullerEven_add_one (r := r) (m := r + s + 1) (by omega)
    have h2 := finrank_puncturedReedMuller (r := s) (m := r + s + 1) (by omega)
    have hsum := sum_choose_add_sum_choose r s
    omega

/-- Complementing a binary vector replaces its Hamming weight `w` by `n - w`. -/
theorem hammingNorm_one_add_add_hammingNorm {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingNorm (1 + x) + hammingNorm x = Fintype.card ι := by
  classical
  have h : ({i : ι | (1 + x) i ≠ 0} : Finset ι) = ({i : ι | ¬ x i ≠ 0} : Finset ι) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.one_apply]
    generalize x i = a
    revert a
    decide
  rw [hammingNorm, hammingNorm, h, add_comm]
  exact card_filter_add_card_filter_not _

/-- Weight divisibility for products of `k ≥ 1` codewords in the dual binary Hamming code
(punctured first-order Reed-Muller code without constants): the entrywise product of any `k`
codewords has Hamming weight divisible by `2 ^ (m - k)`. -/
theorem pow_dvd_hammingNorm_prod_of_mem_dual_binaryHammingCode {m k : ℕ} (hk : 1 ≤ k)
    (f : Fin k → {x : Fin m → ZMod 2 // x ≠ 0} → ZMod 2)
    (hf : ∀ i, f i ∈ (binaryHammingCode (Fin m)).dual) :
    2 ^ (m - k) ∣ hammingNorm (fun q => ∏ i : Fin k, f i q) := by
  classical
  have hex : ∀ i : Fin k, ∃ c : Fin m → ZMod 2, c ᵥ* binaryHammingMatrix (Fin m) = f i := by
    intro i
    have hi := hf i
    rw [binaryHammingCode, LinearCode.dual_ofCheck, LinearCode.mem_ofGenerator] at hi
    exact hi
  let A : Matrix (Fin k) (Fin m) (ZMod 2) := fun i => Classical.choose (hex i)
  have hA : ∀ (i : Fin k) (q : {x : Fin m → ZMod 2 // x ≠ 0}), f i q = A i ⬝ᵥ q.val := by
    intro i q
    have hci := congrFun (Classical.choose_spec (hex i)) q
    simpa [A, Matrix.vecMul] using hci.symm
  have h0ne : A *ᵥ (0 : Fin m → ZMod 2) ≠ 1 := by
    intro h0
    have hentry := congrFun h0 ⟨0, hk⟩
    simp only [Matrix.mulVec_zero, Pi.zero_apply, Pi.one_apply] at hentry
    exact zero_ne_one hentry
  have hcard : hammingNorm (fun q => ∏ i : Fin k, f i q) =
      #{v : Fin m → ZMod 2 | A *ᵥ v = 1} := by
    rw [hammingNorm]
    refine card_bij (fun q _ => q.val) ?_ ?_ ?_
    · intro q hq
      simp only [mem_filter, mem_univ, true_and, hA, prod_ne_zero_iff,
        ZMod.two_ne_zero_iff_eq_one] at hq ⊢
      ext i
      exact hq i trivial
    · intro q₁ _ q₂ _ hEq
      exact Subtype.ext hEq
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      have hv0 : v ≠ 0 := fun h => h0ne (h ▸ hv)
      refine ⟨⟨v, hv0⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, hA, prod_ne_zero_iff,
        ZMod.two_ne_zero_iff_eq_one]
      intro i _
      exact congrFun hv i
  rw [hcard]
  by_cases hempty : ({v : Fin m → ZMod 2 | A *ᵥ v = 1} : Finset (Fin m → ZMod 2)).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hempty
    simp only [mem_filter, mem_univ, true_and] at hv₀
    set K := LinearMap.ker A.mulVecLin
    have hbij : #{v : Fin m → ZMod 2 | A *ᵥ v = 1} = #{w : Fin m → ZMod 2 | w ∈ K} := by
      refine card_equiv (Equiv.subRight v₀) fun v => ?_
      simp only [mem_filter, mem_univ, true_and, K, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Equiv.subRight_apply, Matrix.mulVec_sub, hv₀, sub_eq_zero]
    have hKcard : #{w : Fin m → ZMod 2 | w ∈ K} = 2 ^ finrank (ZMod 2) K := by
      have h1 : Nat.card K = #{w : Fin m → ZMod 2 | w ∈ K} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← h1, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
    have hrank := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
    change finrank (ZMod 2) (LinearMap.range A.mulVecLin) + finrank (ZMod 2) K = m at hrank
    have hrange : finrank (ZMod 2) (LinearMap.range A.mulVecLin) ≤ k := by
      calc finrank (ZMod 2) (LinearMap.range A.mulVecLin)
          ≤ finrank (ZMod 2) (Fin k → ZMod 2) := Submodule.finrank_le _
        _ = k := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [hbij, hKcard]
    exact pow_dvd_pow 2 (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hempty, card_empty]
    exact dvd_zero _

/-- The punctured quantum Reed-Muller CSS code family on `2 ^ m - 1` qubits, with
`C_X = puncturedReedMullerEven r₁ m` and `C_Z = puncturedReedMullerEven r₂ m`, for `r₁ + r₂ < m`. -/
def puncturedQuantumReedMuller (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    CSSCode {x : Fin m → ZMod 2 // x ≠ 0} where
  C_X := puncturedReedMullerEven r₁ m
  C_Z := puncturedReedMullerEven r₂ m
  orth := by
    obtain ⟨s, hs⟩ : ∃ s, m = r₂ + s + 1 := ⟨m - r₂ - 1, by omega⟩
    rw [hs, dual_puncturedReedMullerEven]
    exact (puncturedReedMullerEven_le_puncturedReedMuller r₁ _).trans
      (puncturedReedMuller_mono (by omega) _)

@[simp] theorem puncturedQuantumReedMuller_C_X (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (puncturedQuantumReedMuller r₁ r₂ m h).C_X = puncturedReedMullerEven r₁ m :=
  rfl

@[simp] theorem puncturedQuantumReedMuller_C_Z (r₁ r₂ m : ℕ) (h : r₁ + r₂ < m) :
    (puncturedQuantumReedMuller r₁ r₂ m h).C_Z = puncturedReedMullerEven r₂ m :=
  rfl

/-! ### The punctured `[[15, 1, 3]]` Quantum Reed-Muller code -/

/-- The `[[15, 1, 3]]` punctured quantum Reed-Muller code, indexed by the 15 nonzero vectors of
`Fin 4 → ZMod 2`. Its `X`-stabilizers form the `[15, 4, 8]` simplex code (dual of the `[15, 11, 3]`
binary Hamming code) and its `Z`-stabilizers form the `[15, 10, 4]` even punctured second-order
Reed-Muller code (Gottesman, Chapter 13; Bravyi–Kitaev 2005). -/
def QRM15 : CSSCode {x : Fin 4 → ZMod 2 // x ≠ 0} :=
  puncturedQuantumReedMuller 1 2 4 (by omega)

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CSSCode ι}

/-- If `C_Z^⊥` is the union of `C_X` and `1 + C_X`, the code space is spanned by `|0̄⟩` and
`|1̄⟩`. -/
theorem span_cosetState_zero_one
    (h : ∀ u, u ∈ C.C_Z.dual ↔ u ∈ C.C_X ∨ ∃ x ∈ C.C_X, u = 1 + x) :
    Submodule.span ℂ ({C.cosetState 0, C.cosetState 1} : Set _) = C.toStabCode.codeSpace := by
  rw [← span_cosetState_eq_codeSpace]
  congr 1
  ext ψ
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, h]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl (Submodule.zero_mem _), rfl⟩
    · exact ⟨1, Or.inr ⟨0, Submodule.zero_mem _, (add_zero 1).symm⟩, rfl⟩
  · rintro ⟨u, hu | ⟨x, hx, rfl⟩, rfl⟩
    · exact Or.inl (cosetState_eq_of_sub_mem (by rwa [sub_zero]))
    · exact Or.inr (cosetState_eq_of_sub_mem (by rwa [add_sub_cancel_left]))

/-- A matrix that fixes `|0̄⟩` and multiplies `|1̄⟩` by a scalar preserves the code space spanned by
them. -/
theorem mulVec_mem_codeSpace_of_zero_one
    (h : Submodule.span ℂ ({C.cosetState 0, C.cosetState 1} : Set _) = C.toStabCode.codeSpace)
    {U : Matrix (ι → F2) (ι → F2) ℂ} {c : ℂ} (h0 : U *ᵥ C.cosetState 0 = C.cosetState 0)
    (h1 : U *ᵥ C.cosetState 1 = c • C.cosetState 1) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) : U *ᵥ ψ ∈ C.toStabCode.codeSpace := by
  rw [← h] at hψ ⊢
  refine Submodule.span_le (p := (Submodule.span ℂ _).comap U.mulVecLin) |>.2 ?_ hψ
  rintro _ (rfl | rfl)
  · simpa [h0] using Submodule.subset_span (Set.mem_insert _ _)
  · simpa [h1] using Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

end CSSCode

namespace QRM15

/-- `QRM15` has `15` physical qubits. -/
theorem card : Fintype.card {x : Fin 4 → ZMod 2 // x ≠ 0} = 15 := by
  have h := card_ne_zero_fin_fun 4
  omega

/-- The `X`-stabilizer code of `QRM15` is the dual of the `[15, 11, 3]` binary Hamming code. -/
theorem C_X_eq_dual_binaryHammingCode :
    QRM15.C_X = (binaryHammingCode (Fin 4)).dual :=
  puncturedReedMullerEven_one_eq_dual_binaryHammingCode 4

/-- The dual of `QRM15.C_X` is the `[15, 11, 3]` binary Hamming code. -/
theorem dual_C_X_eq_binaryHammingCode :
    QRM15.C_X.dual = binaryHammingCode (Fin 4) := by
  rw [C_X_eq_dual_binaryHammingCode, LinearCode.dual_dual]

/-- The dual of `QRM15.C_Z` is the punctured first-order Reed-Muller code `R*(1, 4)`. -/
theorem dual_C_Z_eq_puncturedReedMuller_one :
    QRM15.C_Z.dual = puncturedReedMuller 1 4 :=
  dual_puncturedReedMullerEven 2 1

/-- The dual of `QRM15.C_X` is the punctured second-order Reed-Muller code `R*(2, 4)`. -/
theorem dual_C_X_eq_puncturedReedMuller_two :
    QRM15.C_X.dual = puncturedReedMuller 2 4 :=
  dual_puncturedReedMullerEven 1 2

/-- `QRM15.C_X` has dimension `4`. -/
theorem finrank_C_X : finrank F2 QRM15.C_X = 4 := by
  have h := finrank_puncturedReedMullerEven_add_one (r := 1) (m := 4) (by omega)
  have hs : ∑ j ∈ range 2, Nat.choose 4 j = 5 := by decide
  rw [hs] at h
  change finrank (ZMod 2) (puncturedReedMullerEven 1 4) = 4
  omega

/-- `QRM15.C_Z` has dimension `10`. -/
theorem finrank_C_Z : finrank F2 QRM15.C_Z = 10 := by
  have h := finrank_puncturedReedMullerEven_add_one (r := 2) (m := 4) (by omega)
  have hs : ∑ j ∈ range 3, Nat.choose 4 j = 11 := by decide
  rw [hs] at h
  change finrank (ZMod 2) (puncturedReedMullerEven 2 4) = 10
  omega

/-- `QRM15` has stabilizer rank `14`. -/
theorem rank_eq : QRM15.toStabCode.rank = 14 := by
  rw [CSSCode.rank_toStabCode, finrank_C_X, finrank_C_Z]

/-- `QRM15` encodes `1` logical qubit. -/
theorem numLogical_eq : QRM15.toStabCode.numLogical = 1 := by
  have h := QRM15.numLogical_toStabCode_add
  rw [finrank_C_X, finrank_C_Z, card] at h
  omega

/-! #### Triorthogonality and weight-divisibility properties -/

/-- Every `X`-stabilizer vector of `QRM15` has Hamming weight divisible by `8`. -/
theorem eight_dvd_hammingNorm_C_X : ∀ x ∈ QRM15.C_X, 8 ∣ hammingNorm x := by
  intro x hx
  rw [C_X_eq_dual_binaryHammingCode] at hx
  have h := pow_dvd_hammingNorm_prod_of_mem_dual_binaryHammingCode (m := 4) (k := 1) le_rfl
    (fun _ => x) (fun _ => hx)
  simpa using h

/-- Every nonzero `X`-stabilizer vector of `QRM15` has exact Hamming weight `8`. -/
theorem hammingNorm_eq_eight_of_mem_C_X {x : {v : Fin 4 → ZMod 2 // v ≠ 0} → F2}
    (hx : x ∈ QRM15.C_X) (hx0 : x ≠ 0) : hammingNorm x = 8 := by
  obtain ⟨c, hc⟩ := eight_dvd_hammingNorm_C_X x hx
  have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.2 hx0
  have hle : hammingNorm x ≤ 15 := hammingNorm_le_card_fintype.trans_eq card
  omega

/-- The pairwise entrywise product of any two `X`-stabilizer vectors of `QRM15` has Hamming
weight divisible by `4`. -/
theorem four_dvd_hammingNorm_mul_C_X :
    ∀ x ∈ QRM15.C_X, ∀ y ∈ QRM15.C_X, 4 ∣ hammingNorm (fun i => x i * y i) := by
  intro x hx y hy
  rw [C_X_eq_dual_binaryHammingCode] at hx hy
  let f : Fin 2 → {v : Fin 4 → ZMod 2 // v ≠ 0} → ZMod 2 := fun
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
  have hf : ∀ i, f i ∈ (binaryHammingCode (Fin 4)).dual := fun
    | ⟨0, _⟩ => hx
    | ⟨1, _⟩ => hy
  have h := pow_dvd_hammingNorm_prod_of_mem_dual_binaryHammingCode (m := 4) (k := 2) (by omega) f hf
  have hprod : (fun q => ∏ i : Fin 2, f i q) = fun q => x q * y q := by
    funext q
    rw [Fin.prod_univ_two]
  rw [hprod] at h
  exact h

/-- The triple entrywise product of any three `X`-stabilizer vectors of `QRM15` has Hamming
weight divisible by `2` (triorthogonality). -/
theorem two_dvd_hammingNorm_triple_C_X :
    ∀ x ∈ QRM15.C_X, ∀ y ∈ QRM15.C_X, ∀ z ∈ QRM15.C_X,
      2 ∣ hammingNorm (fun i => x i * y i * z i) := by
  intro x hx y hy z hz
  rw [C_X_eq_dual_binaryHammingCode] at hx hy hz
  let f : Fin 3 → {v : Fin 4 → ZMod 2 // v ≠ 0} → ZMod 2 := fun
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => z
  have hf : ∀ i, f i ∈ (binaryHammingCode (Fin 4)).dual := fun
    | ⟨0, _⟩ => hx
    | ⟨1, _⟩ => hy
    | ⟨2, _⟩ => hz
  have h := pow_dvd_hammingNorm_prod_of_mem_dual_binaryHammingCode (m := 4) (k := 3) (by omega) f hf
  have hprod : (fun q => ∏ i : Fin 3, f i q) = fun q => x q * y q * z q := by
    funext q
    rw [Fin.prod_univ_three]
  rw [hprod] at h
  exact h

/-- Every `X`-stabilizer vector of `QRM15` has Hamming weight `0 (mod 8)`. -/
theorem hammingNorm_mod_eight : ∀ x ∈ QRM15.C_X, hammingNorm x % 8 = 0 :=
  fun x hx => Nat.mod_eq_zero_of_dvd (eight_dvd_hammingNorm_C_X x hx)

/-- Every word in the logical-`1` coset `1 + QRM15.C_X` has Hamming weight `7 (mod 8)` (in fact,
weight `15` for `x = 0` and weight `7` for `x ≠ 0`). -/
theorem hammingNorm_one_add_mod_eight : ∀ x ∈ QRM15.C_X, hammingNorm (1 + x) % 8 = 7 := by
  intro x hx
  obtain ⟨c, hc⟩ := eight_dvd_hammingNorm_C_X x hx
  have hsum := hammingNorm_one_add_add_hammingNorm x
  rw [card] at hsum
  omega

/-- `QRM15` is doubly even. -/
theorem isDoublyEven : QRM15.IsDoublyEven :=
  fun x hx => dvd_trans (by norm_num : (4 : ℕ) ∣ 8) (eight_dvd_hammingNorm_C_X x hx)

/-! #### Exact `X`-distance, `Z`-distance, and stabilizer distance -/

/-- Every `Z`-stabilizer vector of `QRM15` has even Hamming weight. -/
theorem two_dvd_hammingNorm_C_Z : ∀ z ∈ QRM15.C_Z, 2 ∣ hammingNorm z := by
  intro z hz
  have h1 : (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → ZMod 2) ∈ QRM15.C_Z.dual := by
    rw [dual_C_Z_eq_puncturedReedMuller_one]
    exact one_mem_puncturedReedMuller 1 4
  have hdot : z ⬝ᵥ 1 = 0 := LinearCode.mem_dual.1 h1 z hz
  have hsum : ∑ i, z i = 0 := by simpa [dotProduct] using hdot
  rw [sum_zmod_two_eq_hammingNorm] at hsum
  exact (ZMod.natCast_eq_zero_iff _ _).1 hsum

/-- `QRM15` has exact `X`-distance `7`. -/
theorem xDistance_eq : QRM15.xDistance = 7 := by
  refine le_antisymm ?_ ?_
  · let x₀ : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 := puncturedMonomial {0}
    have hx₀ : x₀ ∈ QRM15.C_X :=
      puncturedMonomial_mem_puncturedReedMullerEven (by simp) (by simp)
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hv : (Pi.single 0 1 : Fin 4 → ZMod 2) ≠ 0 := by simp
      have hval := congrFun h0 ⟨Pi.single 0 1, hv⟩
      simp [x₀] at hval
    have hmem : 1 + x₀ ∈ QRM15.C_Z.dual := by
      rw [dual_C_Z_eq_puncturedReedMuller_one]
      exact mem_puncturedReedMuller_iff_mem_even_or_one_add.2 (Or.inr ⟨x₀, hx₀, rfl⟩)
    have hnot : 1 + x₀ ∉ QRM15.C_X := by
      intro h
      have h1 : (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) ∈ QRM15.C_X := by
        have heq : (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) = (1 + x₀) - x₀ := by abel
        rw [heq]
        exact QRM15.C_X.sub_mem h hx₀
      exact one_notMem_puncturedReedMullerEven (r := 1) (m := 4) (by omega) h1
    have hw8 : hammingNorm x₀ = 8 := hammingNorm_eq_eight_of_mem_C_X hx₀ hx₀_ne
    have hw7 : hammingNorm (1 + x₀) = 7 := by
      have hsum := hammingNorm_one_add_add_hammingNorm x₀
      rw [card, hw8] at hsum
      omega
    have hle : QRM15.xDistance ≤ (hammingNorm (1 + x₀) : ℕ∞) :=
      iInf_le (fun u : {u : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 //
        u ∈ QRM15.C_Z.dual ∧ u ∉ QRM15.C_X} => (hammingNorm u.val : ℕ∞))
        ⟨1 + x₀, hmem, hnot⟩
    simpa [hw7] using hle
  · rw [show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
    intro u hu hlt
    rw [dual_C_Z_eq_puncturedReedMuller_one,
      mem_puncturedReedMuller_iff_mem_even_or_one_add] at hu
    rcases hu with hu | ⟨x, hx, rfl⟩
    · exact hu
    · exfalso
      have hmod := hammingNorm_one_add_mod_eight x hx
      omega

/-- `QRM15` has exact `Z`-distance `3`. -/
theorem zDistance_eq : QRM15.zDistance = 3 := by
  have hparams : (binaryHammingCode (Fin 4)).HasParams 15 11 3 :=
    binaryHammingCode_hasParams (κ := Fin 4) (by simp) (by decide) (by simp)
  refine le_antisymm ?_ ?_
  · have hne : binaryHammingCode (Fin 4) ≠ ⊥ := by
      intro hbot
      have hfr := hparams.finrank_eq
      rw [hbot, finrank_bot] at hfr
      omega
    obtain ⟨z, hz, -, hzw⟩ := LinearCode.exists_hammingNorm_eq_minDist _ hne
    rw [hparams.minDist_eq] at hzw
    have hzw3 : hammingNorm z = 3 := Nat.cast_injective hzw.symm
    have hz_mem : z ∈ QRM15.C_X.dual := by rwa [dual_C_X_eq_binaryHammingCode]
    have hz_not : z ∉ QRM15.C_Z := by
      intro hzC
      have h2 := two_dvd_hammingNorm_C_Z z hzC
      rw [hzw3] at h2
      omega
    have hle : QRM15.zDistance ≤ (hammingNorm z : ℕ∞) :=
      iInf_le (fun w : {w : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 //
        w ∈ QRM15.C_X.dual ∧ w ∉ QRM15.C_Z} => (hammingNorm w.val : ℕ∞))
        ⟨z, hz_mem, hz_not⟩
    simpa [hzw3] using hle
  · have h1 := QRM15.minDist_dual_le_zDistance
    rw [dual_C_X_eq_binaryHammingCode, hparams.minDist_eq] at h1
    exact h1

/-- `QRM15` has exact stabilizer distance `3`. -/
theorem distance_eq : QRM15.toStabCode.distance = 3 := by
  rw [CSSCode.distance_toStabCode, xDistance_eq, zDistance_eq]
  decide

/-! #### Transversal `T` action on the Hilbert-space code space -/

/-- `0` lies in `QRM15.C_Z.dual`, defining the logical `|0̄⟩` coset state. -/
theorem zero_mem_dual_C_Z : (0 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) ∈ QRM15.C_Z.dual :=
  QRM15.C_Z.dual.zero_mem

/-- `1` lies in `QRM15.C_Z.dual`, defining the logical `|1̄⟩` coset state. -/
theorem one_mem_dual_C_Z : (1 : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) ∈ QRM15.C_Z.dual := by
  rw [dual_C_Z_eq_puncturedReedMuller_one]
  exact one_mem_puncturedReedMuller 1 4

/-- The code space of `QRM15` is spanned by the two coset states `|0̄⟩ = QRM15.cosetState 0` and
`|1̄⟩ = QRM15.cosetState 1`. -/
theorem span_cosetState_zero_one_eq_codeSpace :
    Submodule.span ℂ ({QRM15.cosetState 0, QRM15.cosetState 1} : Set _) =
      QRM15.toStabCode.codeSpace := by
  refine CSSCode.span_cosetState_zero_one fun u => ?_
  rw [dual_C_Z_eq_puncturedReedMuller_one, mem_puncturedReedMuller_iff_mem_even_or_one_add]
  rfl

/-- For any 8th root of unity `ζ` (`ζ ^ 8 = 1`), the transversal diagonal gate
`diag(1, ζ)^{⊗ 15}` fixes the logical `|0̄⟩` coset state of `QRM15`. -/
theorem diagonal_pow_hammingNorm_mulVec_cosetState_zero {ζ : ℂ} (hζ : ζ ^ 8 = 1) :
    Matrix.diagonal (fun y : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 => ζ ^ hammingNorm y) *ᵥ
      QRM15.cosetState 0 = QRM15.cosetState 0 := by
  classical
  ext y
  simp only [Matrix.mulVec_diagonal, CSSCode.cosetState, sub_zero]
  split_ifs with hy
  · obtain ⟨c, hc⟩ := eight_dvd_hammingNorm_C_X y hy
    rw [hc, pow_mul, hζ, one_pow, mul_one]
  · rw [mul_zero]

/-- For any 8th root of unity `ζ` (`ζ ^ 8 = 1`), the transversal diagonal gate
`diag(1, ζ)^{⊗ 15}` multiplies the logical `|1̄⟩` coset state of `QRM15` by `ζ ^ 7`
(i.e. `e^{-iπ/4}` for `ζ = e^{iπ/4}`, implementing logical `T†`). -/
theorem diagonal_pow_hammingNorm_mulVec_cosetState_one {ζ : ℂ} (hζ : ζ ^ 8 = 1) :
    Matrix.diagonal (fun y : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 => ζ ^ hammingNorm y) *ᵥ
      QRM15.cosetState 1 = ζ ^ 7 • QRM15.cosetState 1 := by
  classical
  ext y
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, CSSCode.cosetState]
  split_ifs with hy
  · have hy1 : y = 1 + (y - 1) := by abel
    have hmod : hammingNorm y % 8 = 7 := by
      rw [hy1]
      exact hammingNorm_one_add_mod_eight (y - 1) hy
    have hdiv : hammingNorm y = 8 * (hammingNorm y / 8) + 7 := by
      have h := Nat.div_add_mod (hammingNorm y) 8
      omega
    rw [hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]
  · simp

/-- For any 8th root of unity `ζ` (`ζ ^ 8 = 1`), the transversal diagonal gate
`diag(1, ζ)^{⊗ 15}` preserves the code space of `QRM15`. -/
theorem diagonal_pow_hammingNorm_mem_codeSpace {ζ : ℂ} (hζ : ζ ^ 8 = 1)
    {ψ : ({x : Fin 4 → ZMod 2 // x ≠ 0} → F2) → ℂ} (hψ : ψ ∈ QRM15.toStabCode.codeSpace) :
    Matrix.diagonal (fun y : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 => ζ ^ hammingNorm y) *ᵥ ψ ∈
      QRM15.toStabCode.codeSpace := by
  exact CSSCode.mulVec_mem_codeSpace_of_zero_one span_cosetState_zero_one_eq_codeSpace
    (diagonal_pow_hammingNorm_mulVec_cosetState_zero hζ)
    (diagonal_pow_hammingNorm_mulVec_cosetState_one hζ) hψ

end QRM15
