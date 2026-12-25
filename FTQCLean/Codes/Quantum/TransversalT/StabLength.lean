/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.StabDiagonal
import FTQCLean.Codes.Quantum.TransversalT.Residual
import FTQCLean.Stabilizer.Distance

/-!
# Length bounds for stabilizer codes with transversal `T`, CSS or not

Let `S` be any stabilizer code on `n` qubits (not necessarily CSS) whose code space is mapped to
itself by `T^{⊗n}`, with `(T^{⊗n})^4` not a scalar on it (so `T` acts as a non-Clifford gate),
distance at least `d`, and suppose `|0…0⟩` is fixed by every Z-type stabilizer (all Z-type
stabilizers have sign `+1`; this holds for CSS codes in the usual convention).

* `isLevelCode_xParts`: the X-parts of the stabilizers (`xParts S`) and an odd-weight bit string
  fixed by the Z-type stabilizers satisfy the hypotheses of the residual bound at level 3
  (`Level.IsLevelCode`): weights `0 (mod 8)`, coset weights constant `(mod 8)`, and every
  `u ⊥ xParts S` pairing to 1 with `x` has weight at least `d` (because `Z(u)` is then a logical
  operator of `S`).
* `fifteen_le_card_of_stab`: distance 3 gives `n ≥ 15`.
* `four_mul_le_card_of_stab`: distance `d ≥ 2` gives `n + 1 ≥ 4 (d + 1)`.

These extend `Level.two_pow_succ_le` and `Level.two_pow_mul_le` from CSS codes to all stabilizer
codes with positive Z-type stabilizers. `fifteen_le_card_of_stab` recovers, under the sign
hypothesis, the theorem of Koutsioumpas, Banfield and Kay (arXiv:2210.14066) that the smallest
distance-3 code with a transversal non-Clifford gate has 15 qubits; their result needs no sign
hypothesis.

## Signed Z stabilizers (not formalised)

Without `ZFixed S 0` the `Z`-fixed strings form a coset `v + zParts^⊥`. Conjugating by `X(v)`
gives a code with `|0…0⟩` fixed, on which `T^{⊗n}` becomes `T` off `v` and `T†` on `v`; the
weights become the signed weights `σ(a) = |a \ v| - |a ∩ v|`, and the criterion gives
`σ(a) ≡ 0 (mod 8)` for the X-parts. The first step of `Level.two_pow_succ_le` still holds with
signed weights (the correction term `Σ_y (-1)^{y_i} |y ∧ v| = -(|D|/2) #{j ∈ v : col j = col i}`
keeps the classes even), so the X-parts have dimension at least 4. The Plotkin step, the residual
bound and the linear programs fail: `σ(a) ≡ 0 (mod 8)` allows nonzero X-parts of weight 2. So `v`
enters exactly through the weights of the X-parts. Not covered: Z-type stabilizers with sign `-1` on
`|0…0⟩` (then the condition becomes a pattern of `T` and `T†`), and the linear-programming bounds
(33, 49, ...), which use the X distance of a CSS code; the X-parts of a non-CSS code need not
carry it.
-/

open Finset Matrix Pauli

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The X-parts of the stabilizers, a binary linear code. -/
def xParts (S : StabCode ι) : LinearCode (ZMod 2) ι := S.hat.map Symp.x

omit [DecidableEq ι] in
theorem mem_xParts {S : StabCode ι} {a : ι → ZMod 2} : a ∈ xParts S ↔ ∃ P ∈ S, P.x = a := by
  simp only [xParts, Submodule.mem_map, StabCode.mem_hat]
  constructor
  · rintro ⟨v, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨P, hP, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, rfl⟩

omit [DecidableEq ι] in
theorem hammingNorm_eq_weight_mk (u : ι → ZMod 2) :
    hammingNorm u = Symp.weight (Symp.mk 0 u) := by
  rw [Symp.weight, Symp.support_mk, hammingNorm]
  simp

/-- Code vectors are supported on `Z`-fixed bit strings. -/
theorem zFixed_of_mem_codeSpace {S : StabCode ι} {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    {s : ι → F2} (hs : ψ s ≠ 0) : ZFixed S s := by
  classical
  rw [← S.codeSpace.projMatrix_mulVec_of_mem hψ, ← StabCode.projector_eq_projMatrix] at hs
  obtain ⟨t, ht⟩ : ∃ t, S.projector s t ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by simp [Matrix.mulVec, dotProduct, h])
  have hH : S.projector t s ≠ 0 := by
    have e := congrFun (congrFun (S.projector_eq_projMatrix ▸
      S.codeSpace.projMatrix_isHermitian).eq t) s
    rw [Matrix.conjTranspose_apply] at e
    rw [← e]
    exact star_ne_zero.2 ht
  exact ((projector_ne_zero_iff S t s).1 hH).2

/-- If `(T^{⊗n})^4` is not a scalar on the code space, some `Z`-fixed bit string has odd
weight. -/
theorem exists_zFixed_odd {S : StabCode ι}
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ S.codeSpace, ((Clifford.transversalT ι) ^ 4) *ᵥ ψ = c • ψ) :
    ∃ s, ZFixed S s ∧ hammingNorm s % 2 = 1 := by
  by_contra hall
  push Not at hall
  apply hNC
  refine ⟨tPhase ι ^ 4, fun ψ hψ => funext fun s => ?_⟩
  rw [transversalT_pow_four_mulVec, Pi.smul_apply, smul_eq_mul]
  by_cases hs : ψ s = 0
  · rw [hs, mul_zero, mul_zero]
  · have h := hall s (zFixed_of_mem_codeSpace hψ hs)
    rw [exp_pow_four_of_even (Nat.even_iff.2 (by omega)), mul_one]

/-- **The CSS shadow of a stabilizer code with transversal `T`.** If `T^{⊗n}` preserves the code
space, `(T^{⊗n})^4` is not a scalar there, `|0…0⟩` is fixed by the Z-type stabilizers and the
distance is at least `d ≥ 2`, then the X-parts of the stabilizers and an odd-weight `Z`-fixed
string `x` satisfy `Level.IsLevelCode` at level 3. -/
theorem isLevelCode_xParts {S : StabCode ι}
    (hT : ∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ S.codeSpace, ((Clifford.transversalT ι) ^ 4) *ᵥ ψ = c • ψ)
    (h0 : ZFixed S 0) {d : ℕ} (hd : S.DistGE d) :
    ∃ x, Level.IsLevelCode (xParts S) x 3 d := by
  obtain ⟨x, hx, hodd⟩ := exists_zFixed_odd hNC
  have hcrit := (transversalT_mem_codeSpace_iff S).1 hT
  refine ⟨x, fun a ha => ?_, fun a ha => ?_, Nat.odd_iff.2 hodd, fun u hu hxu => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_xParts.1 ha
    have := hcrit P hP 0 h0
    simp only [zero_add, hammingNorm_zero, Nat.zero_mod] at this
    exact_mod_cast Nat.dvd_of_mod_eq_zero this
  · obtain ⟨P, hP, rfl⟩ := mem_xParts.1 ha
    have := hcrit P hP x hx
    have h8 := (Nat.modEq_iff_dvd.1 this.symm)
    push_cast at h8 ⊢
    exact h8
  · by_contra hlt
    push Not at hlt
    have hv : Symp.mk 0 u ∈ Symp.dual S.hat := by
      rw [Symp.mem_dual]
      intro v hv
      obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hv
      have := LinearCode.mem_dual.1 hu P.x (mem_xParts.2 ⟨P, hP, rfl⟩)
      simp [Symp.form, this]
    have hmem := (StabCode.distGE_iff_symp.1 hd) _ hv (by rwa [← hammingNorm_eq_weight_mk])
    obtain ⟨Q, hQ, hQs⟩ := StabCode.mem_hat.1 hmem
    have hQx : Q.x = 0 := by rw [← GenPauli.x_toSymp, hQs]; rfl
    have hQz : Q.z = u := by rw [← GenPauli.z_toSymp, hQs]; rfl
    have e0 := h0 Q hQ hQx
    have e1 := hx Q hQ hQx
    rw [toMatrix_apply] at e0 e1
    simp only [hQx, add_zero, ↓reduceIte, hQz, dotProduct_zero] at e0 e1
    rw [ZMod.val_zero, pow_zero, mul_one] at e0
    rw [e0, one_mul, dotProduct_comm] at e1
    apply hxu
    rcases LinearCode.zmod2_cases (x ⬝ᵥ u) with h | h
    · exact h
    · rw [h, show ZMod.val (1 : ZMod 2) = 1 from rfl] at e1
      norm_num at e1

/-- **A stabilizer code (CSS or not) with transversal non-Clifford `T` and distance 3 has at
least 15 qubits**, provided `|0…0⟩` is fixed by its Z-type stabilizers. -/
theorem fifteen_le_card_of_stab {S : StabCode ι}
    (hT : ∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ S.codeSpace, ((Clifford.transversalT ι) ^ 4) *ᵥ ψ = c • ψ)
    (h0 : ZFixed S 0) (hd : S.DistGE 3) : 15 ≤ Fintype.card ι := by
  obtain ⟨x, h⟩ := isLevelCode_xParts hT hNC h0 hd
  have := Level.two_pow_succ_le (l := 3) (D := xParts S) (x := x)
    (fun y hy => by exact_mod_cast h.weight_D y hy) h.odd h.zDist
  norm_num at this
  omega

/-- **Length bound for every distance, stabilizer codes**: under the same hypotheses with
distance `d ≥ 2`, `n + 1 ≥ 4 (d + 1)`. -/
theorem four_mul_le_card_of_stab {S : StabCode ι}
    (hT : ∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ S.codeSpace, ((Clifford.transversalT ι) ^ 4) *ᵥ ψ = c • ψ)
    (h0 : ZFixed S 0) {d : ℕ} (hd2 : 2 ≤ d) (hd : S.DistGE d) :
    4 * (d + 1) ≤ Fintype.card ι + 1 := by
  obtain ⟨x, h⟩ := isLevelCode_xParts hT hNC h0 hd
  have := Level.two_pow_mul_le 2 h hd2
  norm_num at this
  exact this

end TransversalT
