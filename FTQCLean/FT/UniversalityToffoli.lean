/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UniversalityGeneral
import FTQCLean.Clifford.HierarchyLevels
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Universality of Clifford + Toffoli (Theorem 6.9 for a genuinely three-qubit gate)

Gottesman's Theorem 6.9 says that the Clifford group plus any gate outside it generates a dense
subgroup, and the text after it names the two popular choices of extra gate: the `π/8` gate and
the Toffoli gate. `FTQCLean.FT.Universality` proves density for Clifford + `T`, and
`FTQCLean.FT.UniversalityGeneral` for Clifford plus any single-qubit gate. This file proves it
for Clifford + `CCZ`, equivalently Clifford + Toffoli (`Tof = H_t CCZ H_t`), on every register
with at least three qubits: the Toffoli gate is the extra gate of the universal set
`⟨C_n, Tof⟩` of Section 13.2.2.

The difficulty is that no exact product of Clifford gates and `CCZ`s is visibly a single-qubit
non-Clifford gate (a numerical search over short words finds none, and none whose Pauli
expansion has two terms), so a limiting argument is needed. It runs inside a three-dimensional
real subspace of the three-qubit space.

1. **Embedding.** `emb e` sends a three-qubit operator to the operator acting on the qubits
   `e 0, e 1, e 2` of the register `ι` and as the identity elsewhere. It is a continuous ring
   homomorphism compatible with single-qubit gates (`emb_onSite`) and diagonal gates.

2. **A real frame.** In the three-qubit space take the orthonormal vectors
   `b₀ = |0⟩|−−⟩`, `b₁ = |1⟩|−−⟩`, `b₂ = (2/√3)(|111⟩ - ½ b₁)`. A real `3 × 3` matrix `R` acts by
   `Op R = 1 - Π + ∑ R_ij |b_i⟩⟨b_j|` (`Π` the projector onto the frame), multiplicatively
   (`Op_mul`). Composing with the adjoint representation `SU(2) → SO(3)` (`so3`) gives a
   continuous homomorphism `Ψ : SU(2) → U(8)` (`psi`).

3. **Reflections.** In the frame, `|111⟩ = B f`, `|−−−⟩ = B h` and `|+−−⟩ = B h'` with
   `f = (0, ½, √3/2)`, `h = (1/√2, -1/√2, 0)`, `h' = (1/√2, 1/√2, 0)`, and the reflection
   `1 - 2|Bv⟩⟨Bv|` is `Op (1 - 2vvᵀ)`. Since `CCZ = 1 - 2|111⟩⟨111|`, the elements
   `(H⊗H⊗H) CCZ (H⊗H⊗H) CCZ` and the same product with the first factor conjugated by
   `R_{π/2} ⊗ 1 ⊗ 1` are `Ψ q₁` and `Ψ q₂` for `q_i = R_{h_i}(π) R_f(π)` (`psi_q₁`, `psi_q₂`).

4. **Two irrational rotations.** `q₁`, `q₂` are rotations by angles `α` with `2 cos α = ±1/√2`,
   so `α / π` is irrational (`(1/√2)² = 1/2` is not an algebraic integer); hence the closed
   subgroup `{U | Ψ U ∈ closure G}` contains the full one-parameter subgroups around their
   axes, whose inner product is `1/7`, and is all of `SU(2)` (`eq_top_of_q₁_q₂_mem`, via
   `Universality.su2_eq_top_of_two_axes`).

5. **A single-qubit gate.** `Ψ` of a rotation about the third frame axis is the rotation
   `R_y(φ)` on qubit `e 0` controlled by qubits `e 1, e 2` being in `|−−⟩`; the product of its
   four conjugates by `S² = R_{π/2}` on qubits `e 1`, `e 2` is the single-qubit gate `R_y(φ)`
   on qubit `e 0` (`prod_four_eq`, `psi_rotAxisSU_ez`). For `φ = π/8` it is not Clifford, so
   `Universality.dense_unitary_of_clifford_le_of_onSite` applies to the closure of `G`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9 and the paragraph after it, and Section 13.2.2 (the gate sets
`⟨C_n, R_{π/8}⟩` and `⟨C_n, Tof⟩`).

## Main definitions

* `UniversalityToffoli.emb`: three-qubit operators acting on three qubits of a register.
* `UniversalityToffoli.frameOp`: the action `Op` of real `3 × 3` matrices through the frame.
* `UniversalityToffoli.so3`, `UniversalityToffoli.psi`: the homomorphisms
  `SU(2) → SO(3) → U(8)`.

## Main statements

* `UniversalityToffoli.irrational_of_two_cos_sq`, `UniversalityToffoli.rotAxisSU_mem_of_irrational`:
  irrational rotations generate their circle in a closed subgroup.
* `UniversalityToffoli.eq_top_of_q₁_q₂_mem`: the closed subgroup argument of step 4.
* `UniversalityToffoli.onSite_rotAxis_ey_notMem_clifford`: `R_y(π/8)` is not Clifford.
* `UniversalityToffoli.dense_of_clifford_le_of_ccz`: **Clifford + `CCZ` is dense in
  `U(2^n)`** for every register with three distinct qubits.
* `UniversalityToffoli.dense_of_clifford_le_of_tof`: **Clifford + Toffoli is dense**.
* `UniversalityToffoli.dense_closure_gateSet_insert_tof`: the explicit gate set
  `{H, S, CNOT, phases, Tof}` is universal.
-/

open Matrix Universality
open scoped Matrix

namespace UniversalityToffoli

/-- Basis states of three qubits. -/
abbrev V3 := Fin 3 → F2

/-! ### Embedding three-qubit operators into a register -/

section Embedding

variable {ι : Type*} (e : Fin 3 → ι)

/-- Two basis states of the register agree outside the qubits `e 0, e 1, e 2`. -/
def Agree (s' s : ι → F2) : Prop := ∀ i, (∀ k, e k ≠ i) → s' i = s i

variable {e}

theorem agree_trans {s₁ s₂ s₃ : ι → F2} (h₁ : Agree e s₁ s₂) (h₂ : Agree e s₂ s₃) :
    Agree e s₁ s₃ := fun i hi => (h₁ i hi).trans (h₂ i hi)

theorem agree_symm {s₁ s₂ : ι → F2} (h : Agree e s₁ s₂) : Agree e s₂ s₁ :=
  fun i hi => (h i hi).symm

theorem agree_and_comp_iff {s' s : ι → F2} :
    (Agree e s' s ∧ s' ∘ e = s ∘ e) ↔ s' = s := by
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      exact congrFun h2 k
    · exact h1 i fun k hk => h ⟨k, hk⟩
  · rintro rfl
    exact ⟨fun _ _ => rfl, rfl⟩

section Glue

variable [DecidableEq ι]

/-- Glue the values `x` on the qubits `e k` into the basis state `s'`. -/
noncomputable def glue (s' : ι → F2) (x : V3) : ι → F2 := fun i =>
  if h : ∃ k, e k = i then x h.choose else s' i

theorem glue_comp (he : Function.Injective e) (s' : ι → F2) (x : V3) :
    glue (e := e) s' x ∘ e = x := by
  funext k
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  simp only [Function.comp_apply, glue, dite_eq_left h]
  exact congrArg x (he h.choose_spec)

theorem agree_glue (s' : ι → F2) (x : V3) : Agree e s' (glue (e := e) s' x) := by
  intro i hi
  have h : ¬ ∃ k, e k = i := fun ⟨k, hk⟩ => hi k hk
  simp [glue, h]

end Glue

variable [Fintype ι] [DecidableEq ι]

instance (s' s : ι → F2) : Decidable (Agree e s' s) := by
  unfold Agree; infer_instance

variable (e) in
/-- The three-qubit operator `M` acting on the qubits `e 0, e 1, e 2` of the register `ι`, and as
the identity on the other qubits. -/
def emb (M : Matrix V3 V3 ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s => if Agree e s' s then M (s' ∘ e) (s ∘ e) else 0

theorem sum_agree (he : Function.Injective e) (s' : ι → F2) (F : V3 → ℂ) :
    ∑ u : ι → F2, (if Agree e s' u then F (u ∘ e) else 0) = ∑ x : V3, F x := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun u => u ∘ e) (glue s') (fun _ _ => Finset.mem_univ _)
    (fun x _ => by simp [agree_glue]) ?_ (fun x _ => glue_comp he s' x) (fun _ _ => rfl)
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  funext i
  by_cases h : ∃ k, e k = i
  · simp only [glue, dite_eq_left h, Function.comp_apply]
    rw [h.choose_spec]
  · simp only [glue, dite_eq_right h]
    exact hu i fun k hk => h ⟨k, hk⟩

theorem emb_mul (he : Function.Injective e) (M N : Matrix V3 V3 ℂ) :
    emb e M * emb e N = emb e (M * N) := by
  ext s' s
  simp only [Matrix.mul_apply, emb, Matrix.of_apply]
  by_cases hA : Agree e s' s
  · rw [ite_eq_left hA]
    have : ∀ u : ι → F2, (if Agree e s' u then M (s' ∘ e) (u ∘ e) else 0) *
        (if Agree e u s then N (u ∘ e) (s ∘ e) else 0) =
        if Agree e s' u then M (s' ∘ e) (u ∘ e) * N (u ∘ e) (s ∘ e) else 0 := by
      intro u
      by_cases h1 : Agree e s' u
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (agree_trans (agree_symm h1) hA)]
      · rw [ite_eq_right h1, ite_eq_right h1, zero_mul]
    simp_rw [this]
    exact sum_agree he s' fun x => M (s' ∘ e) x * N x (s ∘ e)
  · rw [ite_eq_right hA]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : Agree e s' u
    · rw [ite_eq_right fun h2 => hA (agree_trans h1 h2), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem emb_one : emb e (1 : Matrix V3 V3 ℂ) = 1 := by
  ext s' s
  simp only [emb, Matrix.of_apply, Matrix.one_apply]
  by_cases h : s' = s
  · subst h; simp [Agree]
  · have : ¬ (Agree e s' s ∧ s' ∘ e = s ∘ e) := fun h' => h (agree_and_comp_iff.1 h')
    by_cases hA : Agree e s' s
    · have hc : ¬ s' ∘ e = s ∘ e := fun hc => this ⟨hA, hc⟩
      simp [hA, hc, h]
    · simp [hA, h]

theorem emb_add (M N : Matrix V3 V3 ℂ) : emb e (M + N) = emb e M + emb e N := by
  ext s' s
  simp only [emb, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem emb_zero : emb e (0 : Matrix V3 V3 ℂ) = 0 := by
  ext s' s
  simp [emb]

theorem emb_conjTranspose (M : Matrix V3 V3 ℂ) : emb e Mᴴ = (emb e M)ᴴ := by
  ext s' s
  simp only [emb, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h : Agree e s' s
  · rw [ite_eq_left h, ite_eq_left (agree_symm h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (agree_symm h'), star_zero]

/-- `emb e` as a ring homomorphism. -/
def embHom (he : Function.Injective e) : Matrix V3 V3 ℂ →+* Matrix (ι → F2) (ι → F2) ℂ where
  toFun := emb e
  map_one' := emb_one
  map_mul' M N := (emb_mul he M N).symm
  map_zero' := emb_zero
  map_add' := emb_add

theorem continuous_emb : Continuous (emb (ι := ι) e) := by
  refine continuous_pi fun s' => continuous_pi fun s => ?_
  simp only [emb, Matrix.of_apply]
  split_ifs
  · exact (continuous_apply (s ∘ e)).comp (continuous_apply (s' ∘ e))
  · exact continuous_const

theorem emb_mem_unitaryGroup (he : Function.Injective e) {M : Matrix V3 V3 ℂ}
    (hM : M ∈ Matrix.unitaryGroup V3 ℂ) : emb e M ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← emb_conjTranspose,
    emb_mul he, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hM, emb_one]

/-- `emb e` as a homomorphism of unitary groups. -/
def embU (he : Function.Injective e) :
    Matrix.unitaryGroup V3 ℂ →* Matrix.unitaryGroup (ι → F2) ℂ where
  toFun U := ⟨emb e U, emb_mem_unitaryGroup he U.property⟩
  map_one' := Subtype.ext (emb_one)
  map_mul' U V := Subtype.ext (emb_mul he U V).symm

theorem continuous_embU (he : Function.Injective e) : Continuous (embU (ι := ι) he) :=
  (continuous_emb.comp continuous_subtypeVal).subtype_mk _

theorem emb_diagonal (d : V3 → ℂ) :
    emb e (Matrix.diagonal d) = Matrix.diagonal fun s => d (s ∘ e) := by
  ext s' s
  simp only [emb, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : s' = s
  · subst h; simp [Agree]
  · by_cases hA : Agree e s' s
    · have hc : ¬ s' ∘ e = s ∘ e := fun hc => h (agree_and_comp_iff.1 ⟨hA, hc⟩)
      simp [hA, hc, h]
    · simp [hA, h]

private theorem onSite_apply' {κ : Type*} [Fintype κ] [DecidableEq κ] (j : κ)
    (K : Matrix F2 F2 ℂ) (t s : κ → F2) :
    Qubit.onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  rw [Qubit.onSite_eq_piKronecker]
  rw [Matrix.piKronecker_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

theorem emb_onSite (he : Function.Injective e) (k : Fin 3) (K : Matrix F2 F2 ℂ) :
    emb e (Qubit.onSite k K) = Qubit.onSite (e k) K := by
  ext s' s
  simp only [emb, Matrix.of_apply, onSite_apply', Function.comp_apply]
  have hiff : (Agree e s' s ∧ ∀ k' ≠ k, s' (e k') = s (e k')) ↔ ∀ i ≠ e k, s' i = s i := by
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : ∃ k', e k' = i
      · obtain ⟨k', rfl⟩ := h
        exact h2 k' fun hk => hi (hk ▸ rfl)
      · exact h1 i fun k' hk => h ⟨k', hk⟩
    · intro h
      exact ⟨fun i hi => h i (hi k).symm, fun k' hk => h _ fun h' => hk (he h')⟩
  by_cases h1 : Agree e s' s
  · by_cases h2 : ∀ k' ≠ k, s' (e k') = s (e k')
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.1 ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h => h2 (hiff.2 h).2]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hiff.2 h).1]

end Embedding

/-! ### Reflections and the action of real `3 × 3` matrices through an orthonormal frame -/

section Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The reflection `1 - 2 |u⟩⟨u|`. -/
def refl (u : n → ℂ) : Matrix n n ℂ := 1 - (2 : ℂ) • vecMulVec u (star u)

theorem mul_refl_mul_conjTranspose {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (u : n → ℂ) : U * refl u * Uᴴ = refl (U *ᵥ u) := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [refl, refl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.mul_smul,
    Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_conjTranspose, star_star]

omit [Fintype n] in
theorem refl_smul {c : ℂ} (hc : star c * c = 1) (u : n → ℂ) : refl (c • u) = refl u := by
  rw [refl, refl, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, mul_assoc,
    show c * star c = 1 by rw [mul_comm]; exact hc, mul_one]

/-- The matrix whose columns are the three vectors `b i`. -/
def frameMat (b : Fin 3 → n → ℂ) : Matrix n (Fin 3) ℂ := Matrix.of fun x i => b i x

/-- A real `3 × 3` matrix acting through the frame `b`: `Op R = 1 + B (R - 1) B†`, which is
`1 - Π + ∑ R_ij |b_i⟩⟨b_j|` with `Π` the projector onto the span of the frame. -/
def frameOp (b : Fin 3 → n → ℂ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix n n ℂ :=
  1 + frameMat b * (R.map (fun r : ℝ => (r : ℂ)) - 1) * (frameMat b)ᴴ

variable {b : Fin 3 → n → ℂ}

private theorem map_ofReal_mul (R R' : Matrix (Fin 3) (Fin 3) ℝ) :
    (R * R').map (fun r : ℝ => (r : ℂ)) =
      R.map (fun r : ℝ => (r : ℂ)) * R'.map (fun r : ℝ => (r : ℂ)) :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem map_ofReal_one :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).map (fun r : ℝ => (r : ℂ)) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

theorem frameOp_mul (hb : (frameMat b)ᴴ * frameMat b = 1) (R R' : Matrix (Fin 3) (Fin 3) ℝ) :
    frameOp b R * frameOp b R' = frameOp b (R * R') := by
  set B := frameMat b
  set X := R.map (fun r : ℝ => (r : ℂ))
  set Y := R'.map (fun r : ℝ => (r : ℂ))
  have key : B * (X - 1) * Bᴴ * (B * (Y - 1) * Bᴴ) = B * ((X - 1) * (Y - 1)) * Bᴴ := by
    calc B * (X - 1) * Bᴴ * (B * (Y - 1) * Bᴴ) = B * (X - 1) * (Bᴴ * B) * (Y - 1) * Bᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [frameOp, frameOp, frameOp, map_ofReal_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, key]
  have : X * Y - 1 = (X - 1) + (Y - 1) + (X - 1) * (Y - 1) := by noncomm_ring
  rw [this, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  abel

omit [Fintype n] in
theorem frameOp_one : frameOp b 1 = 1 := by
  rw [frameOp, map_ofReal_one, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]

omit [Fintype n] in
theorem frameOp_conjTranspose (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (frameOp b R)ᴴ = frameOp b Rᵀ := by
  rw [frameOp, frameOp, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_assoc]
  congr 3
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem frameOp_mem_unitaryGroup (hb : (frameMat b)ᴴ * frameMat b = 1)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) :
    frameOp b R ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, frameOp_conjTranspose,
    frameOp_mul hb, hR, frameOp_one]

/-- The vector `∑ v_i b_i` of the frame. -/
def frameVec (b : Fin 3 → n → ℂ) (v : Fin 3 → ℝ) : n → ℂ :=
  frameMat b *ᵥ fun i => (v i : ℂ)

omit [Fintype n] in
/-- **Reflections through the frame**: `Op (1 - 2 vvᵀ) = 1 - 2 |Bv⟩⟨Bv|`. -/
theorem frameOp_refl (v : Fin 3 → ℝ) :
    frameOp b (1 - (2 : ℝ) • vecMulVec v v) = refl (frameVec b v) := by
  have hmap : (1 - (2 : ℝ) • vecMulVec v v).map (fun r : ℝ => (r : ℂ)) - 1 =
      -(2 : ℂ) • vecMulVec (fun i => (v i : ℂ)) (fun i => (v i : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      vecMulVec_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hstar : star (fun i => (v i : ℂ)) = fun i => (v i : ℂ) := by
    funext i; simp
  rw [frameOp, hmap, refl, frameVec, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
    vecMulVec_mul, vecMul_conjTranspose, hstar, neg_smul, ← sub_eq_add_neg]

end Frame

/-! ### Product vectors of three qubits -/

section ProductVectors

/-- The product vector `u₀ ⊗ u₁ ⊗ u₂`. -/
def prodVec (u : Fin 3 → F2 → ℂ) : V3 → ℂ := fun x => ∏ k, u k (x k)

theorem sum_prod_V3 (g : Fin 3 → F2 → ℂ) : ∑ x : V3, ∏ k, g k (x k) = ∏ k, ∑ w, g k w := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem star_prodVec_dotProduct (u v : Fin 3 → F2 → ℂ) :
    star (prodVec u) ⬝ᵥ prodVec v = ∏ k, (star (u k) ⬝ᵥ v k) := by
  simp only [dotProduct, prodVec, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  exact sum_prod_V3 fun k w => star (u k w) * v k w

theorem piKron_mulVec_prodVec (K : Fin 3 → Matrix F2 F2 ℂ) (u : Fin 3 → F2 → ℂ) :
    Matrix.piKronecker K *ᵥ prodVec u = prodVec fun k => K k *ᵥ u k := by
  funext x
  simp only [mulVec, dotProduct, Matrix.piKronecker_apply, prodVec, ← Finset.prod_mul_distrib]
  exact sum_prod_V3 fun k w => K k (x k) w * u k w

theorem onSite_mulVec_prodVec (k : Fin 3) (K : Matrix F2 F2 ℂ) (u : Fin 3 → F2 → ℂ) :
    Qubit.onSite k K *ᵥ prodVec u = prodVec (Function.update u k (K *ᵥ u k)) := by
  rw [Qubit.onSite_eq_piKronecker, piKron_mulVec_prodVec]
  congr 1
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem prodVec_smul_zero (c : ℂ) (u v w : F2 → ℂ) :
    prodVec ![c • u, v, w] = c • prodVec ![u, v, w] := by
  funext x
  simp [prodVec, Fin.prod_univ_three, mul_assoc]

theorem prodVec_add_zero (u u' v w : F2 → ℂ) :
    prodVec ![u + u', v, w] = prodVec ![u, v, w] + prodVec ![u', v, w] := by
  funext x
  simp [prodVec, Fin.prod_univ_three]
  ring

/-- `|0⟩`. -/
def q0 : F2 → ℂ := fun x => if x = 0 then 1 else 0

/-- `|1⟩`. -/
def q1 : F2 → ℂ := fun x => if x = 1 then 1 else 0

/-- `1/√2` as a complex number. -/
noncomputable def r2 : ℂ := (rt : ℂ)

/-- `|−⟩ = (|0⟩ - |1⟩)/√2`. -/
noncomputable def qm : F2 → ℂ := fun x => r2 * (-1) ^ x.val

/-- `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
noncomputable def qp : F2 → ℂ := fun _ => r2

theorem star_r2 : star r2 = r2 := by simp [r2]

theorem conj_r2 : (starRingEnd ℂ) r2 = r2 := star_r2

theorem r2_mul_r2 : r2 * r2 = 1 / 2 := by
  rw [r2, ← Complex.ofReal_mul, rt_mul_rt]; push_cast; ring

private theorem sum_F2 (f : F2 → ℂ) : ∑ x : F2, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem star_q0 : star q0 = q0 := by funext x; simp [q0]
theorem star_q1 : star q1 = q1 := by funext x; simp [q1]
theorem star_qm : star qm = qm := by
  funext x
  simp only [qm, Pi.star_apply, star_mul', star_r2, star_pow, star_neg, star_one]
theorem star_qp : star qp = qp := by funext x; simp [qp, star_r2]

theorem ip_q0_q0 : star q0 ⬝ᵥ q0 = 1 := by simp [dotProduct, q0]
theorem ip_q0_q1 : star q0 ⬝ᵥ q1 = 0 := by simp [dotProduct, q0, q1]
theorem ip_q1_q0 : star q1 ⬝ᵥ q0 = 0 := by simp [dotProduct, q0, q1]
theorem ip_q1_q1 : star q1 ⬝ᵥ q1 = 1 := by simp [dotProduct, q1]
theorem ip_qm_qm : star qm ⬝ᵥ qm = 1 := by
  simp only [star_qm, dotProduct, sum_F2, qm]
  simp [show (1 : F2).val = 1 from rfl]
  linear_combination 2 * r2_mul_r2
theorem ip_qm_q1 : star qm ⬝ᵥ q1 = -r2 := by
  simp [dotProduct, qm, q1, show (1 : F2).val = 1 from rfl, conj_r2]
theorem ip_q1_qm : star q1 ⬝ᵥ qm = -r2 := by
  simp [dotProduct, qm, q1, show (1 : F2).val = 1 from rfl]

/-- The three-qubit basis state `|111⟩`. -/
def e111 : V3 → ℂ := prodVec ![q1, q1, q1]

/-- The frame vector `b₀ = |0⟩|−−⟩`. -/
noncomputable def bv0 : V3 → ℂ := prodVec ![q0, qm, qm]

/-- The frame vector `b₁ = |1⟩|−−⟩`. -/
noncomputable def bv1 : V3 → ℂ := prodVec ![q1, qm, qm]

/-- `2/√3` as a complex number. -/
noncomputable def c3 : ℂ := ((2 / Real.sqrt 3 : ℝ) : ℂ)

/-- The frame vector `b₂ = (2/√3)(|111⟩ - ½ b₁)`. -/
noncomputable def bv2 : V3 → ℂ := c3 • (e111 - (1 / 2 : ℂ) • bv1)

/-- The orthonormal frame `(b₀, b₁, b₂)`. -/
noncomputable def frame : Fin 3 → V3 → ℂ := ![bv0, bv1, bv2]

private theorem ip3 (u v : Fin 3 → F2 → ℂ) :
    star (prodVec u) ⬝ᵥ prodVec v =
      (star (u 0) ⬝ᵥ v 0) * (star (u 1) ⬝ᵥ v 1) * (star (u 2) ⬝ᵥ v 2) := by
  rw [star_prodVec_dotProduct, Fin.prod_univ_three]

theorem ip_bv0_bv0 : star bv0 ⬝ᵥ bv0 = 1 := by
  rw [bv0, ip3]; simp [ip_q0_q0, ip_qm_qm]
theorem ip_bv0_bv1 : star bv0 ⬝ᵥ bv1 = 0 := by
  rw [bv0, bv1, ip3]; simp [ip_q0_q1]
theorem ip_bv1_bv0 : star bv1 ⬝ᵥ bv0 = 0 := by
  rw [bv0, bv1, ip3]; simp [ip_q1_q0]
theorem ip_bv1_bv1 : star bv1 ⬝ᵥ bv1 = 1 := by
  rw [bv1, ip3]; simp [ip_q1_q1, ip_qm_qm]
theorem ip_bv0_e : star bv0 ⬝ᵥ e111 = 0 := by
  rw [bv0, e111, ip3]; simp [ip_q0_q1]
theorem ip_e_bv0 : star e111 ⬝ᵥ bv0 = 0 := by
  rw [bv0, e111, ip3]; simp [ip_q1_q0]
theorem ip_bv1_e : star bv1 ⬝ᵥ e111 = 1 / 2 := by
  rw [bv1, e111, ip3]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ip_q1_q1,
    ip_qm_q1]
  linear_combination r2_mul_r2
theorem ip_e_bv1 : star e111 ⬝ᵥ bv1 = 1 / 2 := by
  rw [bv1, e111, ip3]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ip_q1_q1,
    ip_q1_qm]
  linear_combination r2_mul_r2
theorem ip_e_e : star e111 ⬝ᵥ e111 = 1 := by
  rw [e111, ip3]; simp [ip_q1_q1]

theorem star_c3 : star c3 = c3 := by simp [c3]

theorem c3_mul_c3 : c3 * c3 = 4 / 3 := by
  rw [c3, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem frameMat_conjTranspose_mul_apply (b : Fin 3 → V3 → ℂ) (i j : Fin 3) :
    ((frameMat b)ᴴ * frameMat b) i j = star (b i) ⬝ᵥ b j := by
  simp [frameMat, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]

/-- The frame is orthonormal. -/
theorem frame_orthonormal : (frameMat frame)ᴴ * frameMat frame = 1 := by
  ext i j
  rw [frameMat_conjTranspose_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [frame, bv2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne,
      star_smul, star_sub, dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct,
      star_c3, ip_bv0_bv0, ip_bv0_bv1, ip_bv1_bv0, ip_bv1_bv1, ip_bv0_e, ip_e_bv0, ip_bv1_e,
      ip_e_bv1, ip_e_e, smul_eq_mul, star_div₀, star_one, star_ofNat] <;>
    first | ring1 | linear_combination (3 / 4 : ℂ) * c3_mul_c3

theorem frameVec_frame (v : Fin 3 → ℝ) :
    frameVec frame v = (v 0 : ℂ) • bv0 + (v 1 : ℂ) • bv1 + (v 2 : ℂ) • bv2 := by
  funext x
  simp [frameVec, frameMat, mulVec, dotProduct, Fin.sum_univ_three, frame, mul_comm]

/-- The frame coordinates `f = (0, 1/2, √3/2)` of `|111⟩`. -/
noncomputable def vf : Fin 3 → ℝ := ![0, 1 / 2, Real.sqrt 3 / 2]

/-- The frame coordinates `h = (1/√2, -1/√2, 0)` of `|−−−⟩`. -/
noncomputable def vh : Fin 3 → ℝ := ![rt, -rt, 0]

/-- The frame coordinates `h' = (1/√2, 1/√2, 0)` of `|+−−⟩`. -/
noncomputable def vh' : Fin 3 → ℝ := ![rt, rt, 0]

theorem frameVec_vf : frameVec frame vf = e111 := by
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  rw [frameVec_frame, bv2, c3]
  simp only [vf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_zero, zero_smul, zero_add]
  push_cast
  rw [smul_smul, smul_sub, smul_smul, div_mul_div_comm, mul_comm (Real.sqrt 3 : ℂ) 2,
    ← div_mul_div_comm, div_self h3, mul_one, div_self (two_ne_zero), one_smul, one_mul]
  module

/-- `|−−−⟩`. -/
noncomputable def hmm : V3 → ℂ := prodVec ![qm, qm, qm]

/-- `|+−−⟩`. -/
noncomputable def hpm : V3 → ℂ := prodVec ![qp, qm, qm]

theorem frameVec_vh : frameVec frame vh = hmm := by
  rw [frameVec_frame]
  simp only [vh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_zero, zero_smul, add_zero]
  rw [bv0, bv1, hmm, ← prodVec_smul_zero, ← prodVec_smul_zero, ← prodVec_add_zero]
  congr 2
  funext x
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    simp [q0, q1, qm, r2, show (1 : F2).val = 1 from rfl]

theorem frameVec_vh' : frameVec frame vh' = hpm := by
  rw [frameVec_frame]
  simp only [vh', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_zero, zero_smul, add_zero]
  rw [bv0, bv1, hpm, ← prodVec_smul_zero, ← prodVec_smul_zero, ← prodVec_add_zero]
  congr 2
  funext x
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp [q0, q1, qp, r2]

/-- The controlled-controlled-`Z` on the three qubits. -/
def ccz3 : Matrix V3 V3 ℂ := Clifford.ccz 0 1 2

theorem e111_apply (x : V3) : e111 x = if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then 1 else 0 := by
  simp only [e111, prodVec, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, q1]
  split_ifs <;> simp_all

theorem ccz3_eq_refl : ccz3 = refl e111 := by
  ext x y
  simp only [ccz3, Clifford.ccz, refl, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, e111_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rcases F2.eq_zero_or_eq_one (x 0) with h0 | h0 <;>
      rcases F2.eq_zero_or_eq_one (x 1) with h1 | h1 <;>
      rcases F2.eq_zero_or_eq_one (x 2) with h2 | h2 <;>
      simp [h0, h1, h2, show (1 : F2).val = 1 from rfl]
    norm_num
  · have : ¬ ((x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) ∧ (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1)) := by
      rintro ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩
      apply hxy
      funext k
      fin_cases k <;> simp [a0, a1, a2, b0, b1, b2]
    by_cases hx : x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1
    · have hy : ¬ (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1) := fun hy => this ⟨hx, hy⟩
      simp [hxy, hx, hy]
    · simp [hxy, hx]

/-- `H ⊗ H ⊗ H`. -/
noncomputable def H3 : Matrix V3 V3 ℂ :=
  Clifford.hadamard 0 * Clifford.hadamard 1 * Clifford.hadamard 2

theorem hadamard_mulVec_q1 : Qubit.hadamard *ᵥ q1 = qm := by
  funext x
  simp [Qubit.hadamard, mulVec, dotProduct, q1, qm, r2, rt, show (1 : F2).val = 1 from rfl]

theorem hadamard_mulVec_qm_eq : Qubit.hadamard *ᵥ q1 = qm := hadamard_mulVec_q1

theorem H3_mulVec_e111 : H3 *ᵥ e111 = hmm := by
  rw [H3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e111, Clifford.hadamard,
    Clifford.hadamard, Clifford.hadamard, onSite_mulVec_prodVec, onSite_mulVec_prodVec,
    onSite_mulVec_prodVec, hmm]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update, hadamard_mulVec_q1]

theorem H3_mem_unitaryGroup : H3 ∈ Matrix.unitaryGroup V3 ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (Clifford.hadamard_mem_unitaryGroup 0)
    (Clifford.hadamard_mem_unitaryGroup 1)) (Clifford.hadamard_mem_unitaryGroup 2)

/-- `R_{π/2} = S²` (up to phase, `Z`) on the first qubit. -/
noncomputable def S2 : Matrix V3 V3 ℂ := Clifford.rot (Real.pi / 2) 0

theorem rot_half_pi_mulVec_qm : Qubit.rot (Real.pi / 2) *ᵥ qm = (-Complex.I) • qp := by
  funext x
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp [Qubit.rot, mulVec, dotProduct, qm, qp, Matrix.diagonal_apply, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  · simp [Qubit.rot, mulVec, dotProduct, qm, qp, Matrix.diagonal_apply,
      Complex.exp_pi_div_two_mul_I, show (1 : F2).val = 1 from rfl]

theorem S2_mulVec_hmm : S2 *ᵥ hmm = (-Complex.I) • hpm := by
  rw [S2, Clifford.rot, hmm, onSite_mulVec_prodVec, hpm, ← prodVec_smul_zero]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update, rot_half_pi_mulVec_qm]

theorem S2_mem_unitaryGroup : S2 ∈ Matrix.unitaryGroup V3 ℂ :=
  Clifford.rot_mem_unitaryGroup _ _

theorem refl_hmm : refl hmm = H3 * ccz3 * H3ᴴ := by
  rw [ccz3_eq_refl, mul_refl_mul_conjTranspose H3_mem_unitaryGroup, H3_mulVec_e111]

theorem refl_hpm : refl hpm = S2 * refl hmm * S2ᴴ := by
  rw [mul_refl_mul_conjTranspose S2_mem_unitaryGroup, S2_mulVec_hmm,
    refl_smul (by simp)]

end ProductVectors

/-! ### The adjoint representation `SU(2) → SO(3)` and the homomorphism `Ψ : SU(2) → U(8)` -/

section Psi

/-- The rotation matrix of the unit quaternion `c + x i + y j + z k`. -/
def rotMat (c x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * (x * y - c * z), 2 * (x * z + c * y);
    2 * (x * y + c * z), c ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * (y * z - c * x);
    2 * (x * z - c * y), 2 * (y * z + c * x), c ^ 2 - x ^ 2 - y ^ 2 + z ^ 2]

theorem adjAct_eq_rotMat {U : Matrix.specialUnitaryGroup F2 ℂ} {c x y z : ℝ}
    (hU : U.val = su2OfAxis c x y z) (u : Fin 3 → ℝ) :
    adjAct U u = rotMat c x y z *ᵥ u := by
  have h := conj_su2OfAxis_zero U u
  rw [hU, su2OfAxis_conjTranspose, su2OfAxis_mul, su2OfAxis_mul] at h
  obtain ⟨-, h1, h2, h3⟩ := su2OfAxis_injective h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [← h1]
    simp [rotMat, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [← h2]
    simp [rotMat, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [← h3]
    simp [rotMat, mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- The `3 × 3` rotation matrix of the adjoint action of `U ∈ SU(2)`. -/
def so3 (U : Matrix.specialUnitaryGroup F2 ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => adjAct U (Pi.single j 1) i

theorem adjAct_eq_so3_mulVec (U : Matrix.specialUnitaryGroup F2 ℂ) (u : Fin 3 → ℝ) :
    adjAct U u = so3 U *ᵥ u := by
  obtain ⟨c, x, y, z, -, hU⟩ := exists_su2OfAxis_of_mem_specialUnitaryGroup U.property
  have hso : so3 U = rotMat c x y z := by
    ext i j
    simp only [so3, Matrix.of_apply, adjAct_eq_rotMat hU, mulVec_single_one]
    rfl
  rw [hso, adjAct_eq_rotMat hU]

theorem so3_eq_rotMat {U : Matrix.specialUnitaryGroup F2 ℂ} {c x y z : ℝ}
    (hU : U.val = su2OfAxis c x y z) : so3 U = rotMat c x y z := by
  ext i j
  simp only [so3, Matrix.of_apply, adjAct_eq_rotMat hU, mulVec_single_one]
  rfl

theorem so3_mul (U V : Matrix.specialUnitaryGroup F2 ℂ) : so3 (U * V) = so3 U * so3 V := by
  ext i j
  have h := congrFun (adjAct_mul U V (Pi.single j 1)) i
  rw [adjAct_eq_so3_mulVec V, adjAct_eq_so3_mulVec U, Matrix.mulVec_mulVec,
    mulVec_single_one] at h
  exact h

theorem so3_one : so3 1 = 1 := by
  ext i j
  simp only [so3, Matrix.of_apply, adjAct_one]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

theorem so3_transpose_mul (U : Matrix.specialUnitaryGroup F2 ℂ) : (so3 U)ᵀ * so3 U = 1 := by
  ext i j
  have h := dot3_adjAct U (Pi.single i 1) (Pi.single j 1)
  rw [adjAct_eq_so3_mulVec, adjAct_eq_so3_mulVec, mulVec_single_one, mulVec_single_one] at h
  simp only [dot3, Matrix.col_apply] at h
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  rw [h]
  fin_cases i <;> fin_cases j <;> simp

theorem continuous_adjAct (u : Fin 3 → ℝ) :
    Continuous fun U : Matrix.specialUnitaryGroup F2 ℂ => adjAct U u := by
  have hM : Continuous fun U : Matrix.specialUnitaryGroup F2 ℂ =>
      U.val * su2OfAxis 0 (u 0) (u 1) (u 2) * U.valᴴ :=
    (continuous_subtypeVal.matrix_mul continuous_const).matrix_mul
      continuous_subtypeVal.matrix_conjTranspose
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (Complex.continuous_im.comp (hM.matrix_elem 0 1)).neg
  · exact (Complex.continuous_re.comp (hM.matrix_elem 0 1)).neg
  · exact (Complex.continuous_im.comp (hM.matrix_elem 0 0)).neg

theorem continuous_so3 : Continuous so3 :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp (continuous_adjAct (Pi.single j 1))

/-- `Ψ = Op ∘ so3 : SU(2) → U(8)`. -/
noncomputable def psi : Matrix.specialUnitaryGroup F2 ℂ →* Matrix.unitaryGroup V3 ℂ where
  toFun U := ⟨frameOp frame (so3 U), frameOp_mem_unitaryGroup frame_orthonormal
    (so3_transpose_mul U)⟩
  map_one' := Subtype.ext (by simp only [so3_one, frameOp_one]; rfl)
  map_mul' U V := Subtype.ext (by
    change frameOp frame (so3 (U * V)) = frameOp frame (so3 U) * frameOp frame (so3 V)
    rw [so3_mul, frameOp_mul frame_orthonormal])

theorem coe_psi (U : Matrix.specialUnitaryGroup F2 ℂ) :
    (psi U : Matrix V3 V3 ℂ) = frameOp frame (so3 U) := rfl

theorem continuous_frameOp (b : Fin 3 → V3 → ℂ) : Continuous (frameOp b) := by
  unfold frameOp
  refine continuous_const.add ((continuous_const.matrix_mul ?_).matrix_mul continuous_const)
  exact (continuous_id.matrix_map Complex.continuous_ofReal).sub continuous_const

theorem continuous_psi : Continuous psi :=
  ((continuous_frameOp frame).comp continuous_so3).subtype_mk _

/-- A half turn about a unit axis acts on `ℝ³` by `2vvᵀ - 1`. -/
theorem so3_rotAxisSU_half_pi {v : Fin 3 → ℝ} (hv : normSq3 v = 1) :
    so3 (rotAxisSU v hv (Real.pi / 2)) = -(1 - (2 : ℝ) • vecMulVec v v) := by
  have hU : (rotAxisSU v hv (Real.pi / 2)).val = su2OfAxis 0 (v 0) (v 1) (v 2) := by
    simp [rotAxis, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [so3_eq_rotMat hU]
  have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [normSq3, dot3, sq] using hv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, vecMulVec_apply] <;> nlinarith [hn]

/-- The rotation of `SU(2)` about the `z` axis acts on `ℝ³` by a rotation in the `xy` plane by
twice the angle. -/
theorem so3_rotAxisSU_ez (t : ℝ) :
    so3 (rotAxisSU ez normSq3_ez t) =
      !![Real.cos (2 * t), -Real.sin (2 * t), 0; Real.sin (2 * t), Real.cos (2 * t), 0;
        0, 0, 1] := by
  have hU : (rotAxisSU ez normSq3_ez t).val = su2OfAxis (Real.cos t) 0 0 (Real.sin t) := by
    simp [rotAxis, ez]
  rw [so3_eq_rotMat hU, Real.cos_two_mul, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat] <;> nlinarith [hsc]

end Psi

/-! ### The two generating elements and two irrational rotations -/

section TwoRotations

theorem normSq3_vf : normSq3 vf = 1 := by
  simp only [normSq3, dot3, vf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem normSq3_vh : normSq3 vh = 1 := by
  simp only [normSq3, dot3, vh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  nlinarith [rt_mul_rt]

theorem normSq3_vh' : normSq3 vh' = 1 := by
  simp only [normSq3, dot3, vh', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  nlinarith [rt_mul_rt]

/-- `q₁ = R_h(π) R_f(π)`, with `Ψ q₁ = (H⊗H⊗H) CCZ (H⊗H⊗H) CCZ`. -/
noncomputable def q₁ : Matrix.specialUnitaryGroup F2 ℂ :=
  rotAxisSU vh normSq3_vh (Real.pi / 2) * rotAxisSU vf normSq3_vf (Real.pi / 2)

/-- `q₂ = R_{h'}(π) R_f(π)`, with `Ψ q₂` the conjugate of `(H⊗H⊗H) CCZ (H⊗H⊗H)` by `S²` on the
first qubit, times `CCZ`. -/
noncomputable def q₂ : Matrix.specialUnitaryGroup F2 ℂ :=
  rotAxisSU vh' normSq3_vh' (Real.pi / 2) * rotAxisSU vf normSq3_vf (Real.pi / 2)

private theorem frameOp_half_turns {v w : Fin 3 → ℝ} (hv : normSq3 v = 1) (hw : normSq3 w = 1) :
    (psi (rotAxisSU v hv (Real.pi / 2) * rotAxisSU w hw (Real.pi / 2)) : Matrix V3 V3 ℂ) =
      refl (frameVec frame v) * refl (frameVec frame w) := by
  rw [coe_psi, so3_mul, so3_rotAxisSU_half_pi, so3_rotAxisSU_half_pi, neg_mul_neg,
    ← frameOp_mul frame_orthonormal, frameOp_refl, frameOp_refl]

theorem psi_q₁ : (psi q₁ : Matrix V3 V3 ℂ) = (H3 * ccz3 * H3ᴴ) * ccz3 := by
  rw [q₁, frameOp_half_turns, frameVec_vh, frameVec_vf, refl_hmm, ccz3_eq_refl]

theorem psi_q₂ : (psi q₂ : Matrix V3 V3 ℂ) = (S2 * (H3 * ccz3 * H3ᴴ) * S2ᴴ) * ccz3 := by
  rw [q₂, frameOp_half_turns, frameVec_vh', frameVec_vf, refl_hpm, refl_hmm, ccz3_eq_refl]

/-- A unit quaternion with nonzero vector part is a rotation about the normalized vector part by
the angle `arccos c`. -/
theorem su2OfAxis_eq_rotAxis {c x y z : ℝ} (hn : c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    su2OfAxis c x y z = rotAxis ![x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2),
      y / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2), z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)]
      (Real.arccos c) := by
  set σ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.2 hpos
  have hc1 : c ^ 2 ≤ 1 := by nlinarith
  have hcabs : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c + 1), sq_nonneg (c - 1)]
  have hsin : Real.sin (Real.arccos c) = σ := by
    rw [Real.sin_arccos, hσ]
    congr 1
    linarith
  rw [rotAxis, Real.cos_arccos hcabs.1 hcabs.2, hsin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  congr 1 <;> field_simp

theorem normSq3_normalize {x y z : ℝ} (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    normSq3 ![x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2), y / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2),
      z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)] = 1 := by
  have hs := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  simp only [normSq3, dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  linarith

/-- If `(2 cos α)² = 1/2`, then `α / π` is irrational: otherwise `e^{iα}` would be a root of unity,
`2 cos α = e^{iα} + e^{-iα}` an algebraic integer, and so would be `(2 cos α)² = 1/2`. -/
theorem irrational_of_two_cos_sq {α : ℝ} (h : (2 * Real.cos α) ^ 2 = 1 / 2) :
    Irrational (α / Real.pi) := by
  rintro ⟨q, hq⟩
  set a : ℤ := q.num
  set b : ℕ := q.den
  have hb : 0 < b := q.den_pos
  have hα : α = (a : ℝ) / (b : ℝ) * Real.pi := by
    have hq' : (q : ℝ) = (a : ℝ) / (b : ℝ) := by rw [Rat.cast_def]
    rw [← hq', hq, div_mul_cancel₀ _ Real.pi_ne_zero]
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hpow : ζ ^ (2 * b) = 1 := by
    rw [← Complex.exp_natCast_mul, hα]
    have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hexp : ((2 * b : ℕ) : ℂ) * (Complex.I * (((a : ℝ) / (b : ℝ) * Real.pi : ℝ) : ℂ)) =
        (a : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hbC]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hint_of_pow : ∀ z : ℂ, z ^ (2 * b) = 1 → IsIntegral ℤ z := fun z hz =>
    ⟨Polynomial.X ^ (2 * b) - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hz]⟩
  have hsum : IsIntegral ℤ (ζ + ζ⁻¹) :=
    (hint_of_pow ζ hpow).add (hint_of_pow ζ⁻¹ (by rw [inv_pow, hpow, inv_one]))
  have hcos : ζ + ζ⁻¹ = ((2 * Real.cos α : ℝ) : ℂ) := by
    have h1 : ζ = Complex.exp ((α : ℂ) * Complex.I) := by simp only [ζ, mul_comm]
    rw [h1, ← Complex.exp_neg, Complex.exp_mul_I,
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hcos] at hsum
  have hsq := hsum.pow 2
  rw [← Complex.ofReal_pow, h] at hsq
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  rw [hhalf] at hsq
  exact not_isIntegral_half hsq

/-- **Closed subgroups containing an irrational rotation contain its whole circle.** -/
theorem rotAxisSU_mem_of_irrational {K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}
    (hK : IsClosed (K : Set (Matrix.specialUnitaryGroup F2 ℂ))) {n : Fin 3 → ℝ}
    (hn : normSq3 n = 1) {α : ℝ} (hα : Irrational (α / Real.pi))
    (hmem : rotAxisSU n hn α ∈ K) (t : ℝ) : rotAxisSU n hn t ∈ K := by
  let A : AddSubgroup ℝ :=
    { carrier := {t | rotAxisSU n hn t ∈ K}
      zero_mem' := by simp only [Set.mem_ofPred_eq, rotAxisSU_zero]; exact K.one_mem
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, ← rotAxisSU_add]; exact K.mul_mem ha hb
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, ← rotAxisSU_inv]; exact K.inv_mem ha }
  have h2pi : 2 * Real.pi ∈ A := by
    change rotAxisSU n hn (2 * Real.pi) ∈ K
    rw [show 2 * Real.pi = 0 + 2 * Real.pi by ring, rotAxisSU_add_two_pi, rotAxisSU_zero]
    exact K.one_mem
  have hsub : AddSubgroup.closure {α, 2 * Real.pi} ≤ A := by
    rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hmem
    · exact h2pi
  have hirr : Irrational (α / (2 * Real.pi)) := by
    rintro ⟨q, hq⟩
    apply hα
    refine ⟨2 * q, ?_⟩
    push_cast
    rw [hq]
    field_simp
  have hdense := dense_addSubgroupClosure_pair_iff.2 hirr
  have hclosed : IsClosed (A : Set ℝ) := hK.preimage (continuous_rotAxisSU n hn)
  have ht : t ∈ closure (A : Set ℝ) := closure_mono (fun x hx => hsub hx) (hdense t)
  rwa [hclosed.closure_eq] at ht

private theorem rt_sq' : rt ^ 2 = 1 / 2 := rt_sq

private theorem s_sq : (rt * Real.sqrt 3 / 2) ^ 2 = 3 / 8 := by
  rw [div_pow, mul_pow, rt_sq', Real.sq_sqrt (by norm_num)]; norm_num

theorem coe_q₁ : (q₁ : Matrix F2 F2 ℂ) =
    su2OfAxis (rt / 2) (-(rt * Real.sqrt 3 / 2)) (-(rt * Real.sqrt 3 / 2)) (rt / 2) := by
  change rotAxis vh (Real.pi / 2) * rotAxis vf (Real.pi / 2) = _
  simp only [rotAxis, Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul, su2OfAxis_mul, vh, vf,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  congr 1 <;> ring

theorem coe_q₂ : (q₂ : Matrix F2 F2 ℂ) =
    su2OfAxis (-(rt / 2)) (rt * Real.sqrt 3 / 2) (-(rt * Real.sqrt 3 / 2)) (rt / 2) := by
  change rotAxis vh' (Real.pi / 2) * rotAxis vf (Real.pi / 2) = _
  simp only [rotAxis, Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul, su2OfAxis_mul, vh', vf,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  congr 1 <;> ring

/-- A unit quaternion `c + w` with `(2c)² = 1/2` in a closed subgroup gives the full rotation
circle about the axis `w / |w|`. -/
private theorem circle_of_mem {K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}
    (hK : IsClosed (K : Set (Matrix.specialUnitaryGroup F2 ℂ)))
    {q : Matrix.specialUnitaryGroup F2 ℂ} (hq : q ∈ K) {c x y z : ℝ}
    (hqe : (q : Matrix F2 F2 ℂ) = su2OfAxis c x y z)
    (hc : (2 * c) ^ 2 = 1 / 2) (hn : c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) (t : ℝ) :
    rotAxisSU _ (normSq3_normalize hpos) t ∈ K := by
  have hcabs : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c + 1), sq_nonneg (c - 1)]
  have hqrot : q = rotAxisSU _ (normSq3_normalize hpos) (Real.arccos c) :=
    Subtype.ext (hqe.trans (su2OfAxis_eq_rotAxis hn hpos))
  refine rotAxisSU_mem_of_irrational hK _ (irrational_of_two_cos_sq ?_) (hqrot ▸ hq) t
  rw [Real.cos_arccos hcabs.1 hcabs.2, hc]

private theorem two_axes_aux {K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}
    (hK : IsClosed (K : Set (Matrix.specialUnitaryGroup F2 ℂ))) {σ ρ : ℝ} (hσ : σ ^ 2 = 3 / 8)
    (hρ : ρ ^ 2 = 1 / 8) {p₁ p₂ : Matrix.specialUnitaryGroup F2 ℂ} (hp₁ : p₁ ∈ K)
    (hp₂ : p₂ ∈ K) (e₁ : (p₁ : Matrix F2 F2 ℂ) = su2OfAxis ρ (-σ) (-σ) ρ)
    (e₂ : (p₂ : Matrix F2 F2 ℂ) = su2OfAxis (-ρ) σ (-σ) ρ) : K = ⊤ := by
  have hpos₁ : 0 < (-σ) ^ 2 + (-σ) ^ 2 + ρ ^ 2 := by nlinarith
  have hpos₂ : 0 < σ ^ 2 + (-σ) ^ 2 + ρ ^ 2 := by nlinarith
  have c₁ := circle_of_mem hK hp₁ e₁ (by nlinarith) (by nlinarith) hpos₁
  have c₂ := circle_of_mem hK hp₂ e₂ (by nlinarith) (by nlinarith) hpos₂
  refine su2_eq_top_of_two_axes _ _ c₁ c₂ ?_
  have f₁ : (-σ) ^ 2 + (-σ) ^ 2 + ρ ^ 2 = 7 / 8 := by nlinarith
  have f₂ : σ ^ 2 + (-σ) ^ 2 + ρ ^ 2 = 7 / 8 := by nlinarith
  have hs : Real.sqrt (7 / 8) * Real.sqrt (7 / 8) = 7 / 8 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt (7 / 8) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, f₁, f₂]
  have hd : -σ / Real.sqrt (7 / 8) * (σ / Real.sqrt (7 / 8)) +
      -σ / Real.sqrt (7 / 8) * (-σ / Real.sqrt (7 / 8)) +
      ρ / Real.sqrt (7 / 8) * (ρ / Real.sqrt (7 / 8)) = 1 / 7 := by
    field_simp
    nlinarith
  rw [hd]
  norm_num

/-- **The closed subgroup argument**: a closed subgroup of `SU(2)` containing `q₁` and `q₂` is all
of `SU(2)`. Both are rotations by angles `α` with `2 cos α = ±1/√2` (irrational multiples of
`π`), about axes with inner product `1/7`. -/
theorem eq_top_of_q₁_q₂_mem {K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}
    (hK : IsClosed (K : Set (Matrix.specialUnitaryGroup F2 ℂ))) (h₁ : q₁ ∈ K) (h₂ : q₂ ∈ K) :
    K = ⊤ :=
  two_axes_aux hK s_sq (by rw [div_pow, rt_sq']; norm_num) h₁ h₂ coe_q₁ coe_q₂

end TwoRotations

/-! ### From frame rotations to a single-qubit gate -/

section SingleQubit

theorem conj_qm (v : F2) : (starRingEnd ℂ) (qm v) = qm v := congrFun star_qm v

theorem mk0 (r : ℝ) : (⟨r, 0⟩ : ℂ) = (r : ℂ) := rfl

/-- `|−⟩⟨−|`. -/
noncomputable def Pm : Matrix F2 F2 ℂ := vecMulVec qm qm

/-- `|+⟩⟨+|`. -/
noncomputable def Pp : Matrix F2 F2 ℂ := vecMulVec qp qp

theorem psi_rotAxisSU_ez (t : ℝ) :
    (psi (rotAxisSU ez normSq3_ez t) : Matrix V3 V3 ℂ) =
      1 + Matrix.piKronecker ![rotAxis ey (2 * t) - 1, Pm, Pm] := by
  rw [coe_psi, so3_rotAxisSU_ez, frameOp]
  congr 1
  ext x y
  simp only [Matrix.mul_apply, frameMat, Matrix.of_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, frame,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.piKronecker_apply, Fin.prod_univ_three, Pm, vecMulVec_apply, bv0, bv1,
    prodVec, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.ofReal_zero, sub_self, sub_zero,
    mul_zero, add_zero, zero_add]
  rcases F2.eq_zero_or_eq_one (x 0) with h0 | h0 <;>
    rcases F2.eq_zero_or_eq_one (y 0) with h1 | h1 <;>
    simp [h0, h1, q0, q1, rotAxis, ey, conj_qm, mk0] <;> ring

theorem piKronecker3_add0 (A A' B C : Matrix F2 F2 ℂ) :
    Matrix.piKronecker ![A + A', B, C] = Matrix.piKronecker ![A, B, C] + Matrix.piKronecker ![A',
        B, C] := by
  ext x y; simp [Matrix.piKronecker_apply, Fin.prod_univ_three]; ring

theorem piKronecker3_add1 (A B B' C : Matrix F2 F2 ℂ) :
    Matrix.piKronecker ![A, B + B', C] = Matrix.piKronecker ![A, B, C] + Matrix.piKronecker ![A,
        B', C] := by
  ext x y; simp [Matrix.piKronecker_apply, Fin.prod_univ_three]; ring

theorem piKronecker3_add2 (A B C C' : Matrix F2 F2 ℂ) :
    Matrix.piKronecker ![A, B, C + C'] = Matrix.piKronecker ![A, B, C] + Matrix.piKronecker ![A, B,
        C'] := by
  ext x y; simp [Matrix.piKronecker_apply, Fin.prod_univ_three]; ring

theorem piKronecker3_mul (A B C A' B' C' : Matrix F2 F2 ℂ) :
    Matrix.piKronecker ![A, B, C] * Matrix.piKronecker ![A', B', C'] =
      Matrix.piKronecker ![A * A', B * B', C * C'] := by
  rw [Matrix.piKronecker_mul]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem piKronecker3_conjTranspose (A B C : Matrix F2 F2 ℂ) :
    (Matrix.piKronecker ![A, B, C])ᴴ = Matrix.piKronecker ![Aᴴ, Bᴴ, Cᴴ] := by
  rw [Matrix.conjTranspose_piKronecker]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem piKronecker3_one : Matrix.piKronecker ![(1 : Matrix F2 F2 ℂ), 1, 1] = 1 := by
  rw [← Matrix.piKronecker_one]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem onSite_eq_piKronecker3 (k : Fin 3) (M : Matrix F2 F2 ℂ) :
    Qubit.onSite k M = Matrix.piKronecker (Function.update ![1, 1, 1] k M) := by
  rw [Qubit.onSite_eq_piKronecker]
  congr 1
  funext i
  by_cases h : i = k
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    fin_cases i <;> rfl

theorem ip_qm_qp : star qm ⬝ᵥ qp = 0 := by
  rw [star_qm, dotProduct, sum_F2]
  simp [qm, qp, show (1 : F2).val = 1 from rfl]

theorem Pm_mul_Pp : Pm * Pp = 0 := by
  rw [Pm, Pp, vecMulVec_mul_vecMulVec, ← star_qm, ip_qm_qp, zero_smul]
  ext; simp

theorem Pm_add_Pp : Pm + Pp = 1 := by
  ext x y
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [Pm, Pp, vecMulVec_apply, qm, qp, show (1 : F2).val = 1 from rfl] <;>
    linear_combination 2 * r2_mul_r2

theorem rot_half_pi_conj_Pm :
    Qubit.rot (Real.pi / 2) * Pm * (Qubit.rot (Real.pi / 2))ᴴ = Pp := by
  have h : Pm = vecMulVec qm (star qm) := by rw [star_qm]; rfl
  rw [h, mul_vecMulVec, vecMulVec_mul, vecMul_conjTranspose, star_star, rot_half_pi_mulVec_qm,
    star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, star_qp, Pp]
  simp

/-- The rotation `R_{π/2}` on qubit `1` of the three qubits. -/
noncomputable def Sq1 : Matrix V3 V3 ℂ := Clifford.rot (Real.pi / 2) 1

/-- The rotation `R_{π/2}` on qubit `2` of the three qubits. -/
noncomputable def Sq2 : Matrix V3 V3 ℂ := Clifford.rot (Real.pi / 2) 2

private theorem unitary_conj_one_add {S P : Matrix V3 V3 ℂ} (hS : S ∈ Matrix.unitaryGroup V3 ℂ) :
    S * (1 + P) * Sᴴ = 1 + S * P * Sᴴ := by
  have hSS : S * Sᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hS
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS]

theorem Sq1_conj (K A B : Matrix F2 F2 ℂ) :
    Sq1 * (1 + Matrix.piKronecker ![K, A, B]) * Sq1ᴴ =
      1 + Matrix.piKronecker ![K, Qubit.rot (Real.pi / 2) * A * (Qubit.rot (Real.pi / 2))ᴴ, B] := by
  rw [Sq1, unitary_conj_one_add (Clifford.rot_mem_unitaryGroup _ _), Clifford.rot,
    onSite_eq_piKronecker3, show Function.update ![(1 : Matrix F2 F2 ℂ), 1, 1] 1
      (Qubit.rot (Real.pi / 2)) = ![1, Qubit.rot (Real.pi / 2), 1] by
        funext k; fin_cases k <;> rfl,
    piKronecker3_conjTranspose, piKronecker3_mul, piKronecker3_mul]
  simp

theorem Sq2_conj (K A B : Matrix F2 F2 ℂ) :
    Sq2 * (1 + Matrix.piKronecker ![K, A, B]) * Sq2ᴴ =
      1 + Matrix.piKronecker ![K, A, Qubit.rot (Real.pi / 2) * B * (Qubit.rot (Real.pi / 2))ᴴ] := by
  rw [Sq2, unitary_conj_one_add (Clifford.rot_mem_unitaryGroup _ _), Clifford.rot,
    onSite_eq_piKronecker3, show Function.update ![(1 : Matrix F2 F2 ℂ), 1, 1] 2
      (Qubit.rot (Real.pi / 2)) = ![1, 1, Qubit.rot (Real.pi / 2)] by
        funext k; fin_cases k <;> rfl,
    piKronecker3_conjTranspose, piKronecker3_mul, piKronecker3_mul]
  simp

/-- **Four conjugates make a single-qubit gate**: if `X = 1 + K ⊗ |−⟩⟨−| ⊗ |−⟩⟨−|`, the product
of `X` and its conjugates by `R_{π/2}` on qubits `1`, `2` and both (which turn `|−⟩` into `|+⟩`
up to phase) is `(1 + K) ⊗ 1 ⊗ 1`. -/
theorem prod_four_eq (K : Matrix F2 F2 ℂ) :
    let X : Matrix V3 V3 ℂ := 1 + Matrix.piKronecker ![K, Pm, Pm]
    X * (Sq1 * X * Sq1ᴴ) * (Sq2 * X * Sq2ᴴ) * (Sq1 * (Sq2 * X * Sq2ᴴ) * Sq1ᴴ) =
      Qubit.onSite 0 (1 + K) := by
  intro X
  have hprod : ∀ P Q : Matrix V3 V3 ℂ, P * Q = 0 → (1 + P) * (1 + Q) = 1 + P + Q := by
    intro P Q h
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, h, add_zero]
    abel
  simp only [X, Sq1_conj, Sq2_conj, rot_half_pi_conj_Pm]
  rw [hprod _ _ (by rw [piKronecker3_mul, Pm_mul_Pp]; ext; simp [Matrix.piKronecker_apply,
      Fin.prod_univ_three]), add_assoc, ← piKronecker3_add1, Pm_add_Pp]
  rw [Matrix.mul_assoc, hprod _ _ (by rw [piKronecker3_mul, Pm_mul_Pp]; ext; simp
      [Matrix.piKronecker_apply,
      Fin.prod_univ_three]), add_assoc, ← piKronecker3_add1, Pm_add_Pp]
  rw [hprod _ _ (by rw [piKronecker3_mul, Pm_mul_Pp]; ext; simp [Matrix.piKronecker_apply,
      Fin.prod_univ_three]), add_assoc, ← piKronecker3_add2, Pm_add_Pp]
  rw [← piKronecker3_one, ← piKronecker3_add0, onSite_eq_piKronecker3]
  congr 1
  funext k
  fin_cases k <;> rfl

end SingleQubit

/-! ### Universality of Clifford + `CCZ` and Clifford + Toffoli -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `R_y(π/8)` on one qubit is not a Clifford gate: a quarter turn about `x` (a Clifford gate)
conjugates it to `T`. -/
theorem onSite_rotAxis_ey_notMem_clifford (j : ι) :
    (⟨Qubit.onSite j (rotAxis ey (Real.pi / 8)), onSite_mem_unitaryGroup j
      (rotAxis_mem_specialUnitaryGroup normSq3_ey _).1⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∉
      Clifford ι := by
  intro h
  obtain ⟨W, hW, hWe⟩ := memQ_qX
  have hC := onSite_mem_clifford_of_mem_cliffordSU2 j hW
  have hconj := mul_mem (mul_mem hC h) (inv_mem hC)
  have hq : rotAxis ey (Real.pi / 8) =
      quatMat ⟨Real.cos (Real.pi / 8), 0, Real.sin (Real.pi / 8), 0⟩ := by
    simp [rotAxis, quatMat, ey]
  have hrot : W.val * rotAxis ey (Real.pi / 8) * W.valᴴ = Qubit.rot (Real.pi / 8) := by
    rw [hWe, hq, ← quatMat_star, ← quatMat_mul, ← quatMat_mul, conj_qX, rot_eq_rotAxis_ez]
    simp [rotAxis, quatMat, ez]
  have heq : (⟨Qubit.onSite j W.val, onSite_mem_unitaryGroup j W.property.1⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) * ⟨Qubit.onSite j (rotAxis ey (Real.pi / 8)),
        onSite_mem_unitaryGroup j (rotAxis_mem_specialUnitaryGroup normSq3_ey _).1⟩ *
      (⟨Qubit.onSite j W.val, onSite_mem_unitaryGroup j W.property.1⟩ :
        Matrix.unitaryGroup (ι → F2) ℂ)⁻¹ =
      ⟨Clifford.tGate j, Clifford.tGate_mem_unitaryGroup j⟩ := by
    apply Subtype.ext
    change Qubit.onSite j W.val * Qubit.onSite j (rotAxis ey (Real.pi / 8)) *
      star (Qubit.onSite j W.val) = Clifford.tGate j
    rw [Matrix.star_eq_conjTranspose, Qubit.onSite_conjTranspose, Qubit.onSite_mul,
      Qubit.onSite_mul, hrot]
    rfl
  rw [heq] at hconj
  exact Clifford.tGate_notMem_clifford j hconj

private theorem rot_half_pi_mem_clifford (j : ι) :
    (⟨Clifford.rot (Real.pi / 2) j, Clifford.rot_mem_unitaryGroup _ j⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
  have h := mul_mem (Clifford.phaseGate_mem_clifford j) (Clifford.phaseGate_mem_clifford j)
  have heq : (⟨Clifford.phaseGate j, Clifford.rot_mem_unitaryGroup (Real.pi / 4) j⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) * ⟨Clifford.phaseGate j,
        Clifford.rot_mem_unitaryGroup (Real.pi / 4) j⟩ =
      ⟨Clifford.rot (Real.pi / 2) j, Clifford.rot_mem_unitaryGroup _ j⟩ := by
    apply Subtype.ext
    change Clifford.phaseGate j * Clifford.phaseGate j = Clifford.rot (Real.pi / 2) j
    rw [Clifford.phaseGate, Clifford.rot_mul_rot]
    congr 1
    ring
  rwa [heq] at h

/-- **Clifford + `CCZ` is universal** (Gottesman, Theorem 6.9 for the three-qubit gate `CCZ`):
every subgroup `G` of `U(2^n)` containing the Clifford group and `CCZ` on three distinct qubits is
dense in `U(2^n)`. -/
theorem dense_of_clifford_le_of_ccz {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hccz : (⟨Clifford.ccz a b c, Clifford.ccz_mem_unitaryGroup a b c⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ G) :
    Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  let e : Fin 3 → ι := ![a, b, c]
  have he : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [e, eq_comm]
  have he0 : e 0 = a := rfl
  have he1 : e 1 = b := rfl
  have he2 : e 2 = c := rfl
  set K := G.topologicalClosure with hKdef
  have hGK : G ≤ K := G.le_topologicalClosure
  have hKc : IsClosed (K : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
    G.isClosed_topologicalClosure
  let Φ := (embU he).comp psi
  have hΦ : Continuous Φ := (continuous_embU he).comp continuous_psi
  have hcoeΦ : ∀ U, (Φ U : Matrix (ι → F2) (ι → F2) ℂ) = emb e (psi U : Matrix V3 V3 ℂ) :=
    fun _ => rfl
  -- The images of the three-qubit gates.
  have hembH : emb e H3 = Clifford.hadamard a * Clifford.hadamard b * Clifford.hadamard c := by
    rw [H3, ← emb_mul he, ← emb_mul he, Clifford.hadamard, Clifford.hadamard,
      Clifford.hadamard, emb_onSite he, emb_onSite he, emb_onSite he]
    rfl
  have hembC : emb e ccz3 = Clifford.ccz a b c := by
    rw [ccz3, Clifford.ccz, emb_diagonal]
    rfl
  have hembR : ∀ k : Fin 3, emb e (Clifford.rot (Real.pi / 2) k) =
      Clifford.rot (Real.pi / 2) (e k) := fun k => by
    rw [Clifford.rot, emb_onSite he]; rfl
  let Hu : Matrix.unitaryGroup (ι → F2) ℂ := ⟨emb e H3, emb_mem_unitaryGroup he H3_mem_unitaryGroup⟩
  have hHu : Hu ∈ Clifford ι := by
    have : Hu = ⟨Clifford.hadamard a, Clifford.hadamard_mem_unitaryGroup a⟩ *
        ⟨Clifford.hadamard b, Clifford.hadamard_mem_unitaryGroup b⟩ *
        ⟨Clifford.hadamard c, Clifford.hadamard_mem_unitaryGroup c⟩ := Subtype.ext hembH
    rw [this]
    exact mul_mem (mul_mem (Clifford.hadamard_mem_clifford a)
      (Clifford.hadamard_mem_clifford b)) (Clifford.hadamard_mem_clifford c)
  let Ru : Fin 3 → Matrix.unitaryGroup (ι → F2) ℂ := fun k =>
    ⟨emb e (Clifford.rot (Real.pi / 2) k),
      emb_mem_unitaryGroup he (Clifford.rot_mem_unitaryGroup _ _)⟩
  have hRu : ∀ k, Ru k ∈ Clifford ι := fun k => by
    have : Ru k = ⟨Clifford.rot (Real.pi / 2) (e k), Clifford.rot_mem_unitaryGroup _ _⟩ :=
      Subtype.ext (hembR k)
    rw [this]
    exact rot_half_pi_mem_clifford (e k)
  let Cu : Matrix.unitaryGroup (ι → F2) ℂ :=
    ⟨Clifford.ccz a b c, Clifford.ccz_mem_unitaryGroup a b c⟩
  have hinv : ∀ U : Matrix.unitaryGroup (ι → F2) ℂ,
      ((U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
        (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := fun U => by
    rw [← Matrix.star_eq_conjTranspose]; rfl
  -- `q₁` and `q₂` lie in the preimage of the closure.
  have hq₁ : q₁ ∈ K.comap Φ := by
    have heq : Φ q₁ = Hu * Cu * Hu⁻¹ * Cu := by
      apply Subtype.ext
      rw [hcoeΦ, psi_q₁, ← emb_mul he, ← emb_mul he, ← emb_mul he, emb_conjTranspose, hembC]
      simp only [Submonoid.coe_mul, hinv]
      rfl
    change Φ q₁ ∈ K
    rw [heq]
    exact hGK (mul_mem (mul_mem (mul_mem (hCG hHu) hccz) (inv_mem (hCG hHu))) hccz)
  have hq₂ : q₂ ∈ K.comap Φ := by
    have heq : Φ q₂ = (Ru 0 * Hu) * Cu * (Ru 0 * Hu)⁻¹ * Cu := by
      apply Subtype.ext
      rw [hcoeΦ, psi_q₂, ← emb_mul he, ← emb_mul he, ← emb_mul he, ← emb_mul he,
        ← emb_mul he, emb_conjTranspose, emb_conjTranspose, hembC]
      simp only [Submonoid.coe_mul, hinv, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rfl
    change Φ q₂ ∈ K
    rw [heq]
    have hRH := mul_mem (hRu 0) hHu
    exact hGK (mul_mem (mul_mem (mul_mem (hCG hRH) hccz) (inv_mem (hCG hRH))) hccz)
  have htop : K.comap Φ = ⊤ := eq_top_of_q₁_q₂_mem (hKc.preimage hΦ) hq₁ hq₂
  -- A single-qubit non-Clifford gate in the closure.
  have hV : ∀ t : ℝ, (⟨Qubit.onSite a (rotAxis ey (2 * t)), onSite_mem_unitaryGroup a
      (rotAxis_mem_specialUnitaryGroup normSq3_ey _).1⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ K := by
    intro t
    have hX : Φ (rotAxisSU ez normSq3_ez t) ∈ K := by
      have : rotAxisSU ez normSq3_ez t ∈ K.comap Φ := by rw [htop]; trivial
      exact this
    set X := Φ (rotAxisSU ez normSq3_ez t)
    have hK1 := hGK (hCG (hRu 1))
    have hK2 := hGK (hCG (hRu 2))
    have hmem := mul_mem (mul_mem (mul_mem hX (mul_mem (mul_mem hK1 hX) (inv_mem hK1)))
      (mul_mem (mul_mem hK2 hX) (inv_mem hK2)))
      (mul_mem (mul_mem hK1 (mul_mem (mul_mem hK2 hX) (inv_mem hK2))) (inv_mem hK1))
    convert hmem using 1
    apply Subtype.ext
    have h4 := prod_four_eq (rotAxis ey (2 * t) - 1)
    simp only at h4
    rw [← psi_rotAxisSU_ez] at h4
    simp only [Submonoid.coe_mul, hinv, X, hcoeΦ]
    simp only [Ru, ← emb_conjTranspose, emb_mul he]
    rw [show Clifford.rot (Real.pi / 2) (1 : Fin 3) = Sq1 from rfl,
      show Clifford.rot (Real.pi / 2) (2 : Fin 3) = Sq2 from rfl, h4, emb_onSite he, he0]
    congr 2
    abel
  have hKd : Dense (K : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
    dense_unitary_of_clifford_le_of_onSite (hCG.trans hGK)
      (V := ⟨rotAxis ey (Real.pi / 8), (rotAxis_mem_specialUnitaryGroup normSq3_ey _).1⟩)
      (onSite_rotAxis_ey_notMem_clifford a) (by
        have := hV (Real.pi / 16)
        rwa [show 2 * (Real.pi / 16) = Real.pi / 8 by ring] at this)
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, ← hKdef]
  rw [← hKc.closure_eq]
  exact hKd.closure_eq

/-- **Clifford + Toffoli is universal** (Gottesman, Theorem 6.9 and Section 13.2.2, the universal
set `⟨C_n, Tof⟩`): every subgroup of `U(2^n)` containing the Clifford group and a Toffoli gate on
three distinct qubits is dense. -/
theorem dense_of_clifford_le_of_tof {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) {a b t : ι} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (htof : Clifford.tofU hat hbt ∈ G) : Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  refine dense_of_clifford_le_of_ccz hCG hab hat hbt ?_
  let Hu : Matrix.unitaryGroup (ι → F2) ℂ :=
    ⟨Clifford.hadamard t, Clifford.hadamard_mem_unitaryGroup t⟩
  have hH : Hu ∈ G := hCG (Clifford.hadamard_mem_clifford t)
  have heq : Hu * Clifford.tofU hat hbt * Hu =
      ⟨Clifford.ccz a b t, Clifford.ccz_mem_unitaryGroup a b t⟩ := by
    apply Subtype.ext
    change Clifford.hadamard t * Clifford.tof a b t * Clifford.hadamard t = Clifford.ccz a b t
    rw [← Clifford.hadamard_mul_ccz_mul_hadamard hat hbt]
    simp only [← Matrix.mul_assoc, Clifford.hadamard_mul_self, Matrix.one_mul]
    rw [Matrix.mul_assoc, Clifford.hadamard_mul_self, Matrix.mul_one]
  rw [← heq]
  exact mul_mem (mul_mem hH htof) hH

/-- **The gate set `{H, S, CNOT, phases, Tof}` is universal**: the subgroup of `U(2^n)` generated by
the Hadamard, phase and `CNOT` gates, the global phases, and one Toffoli gate is dense. -/
theorem dense_closure_gateSet_insert_tof {a b t : ι} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    Dense (Subgroup.closure (Clifford.gateSet ι ∪
        {U | ∃ μ : ℂ, (U : Matrix (ι → F2) (ι → F2) ℂ) = μ • 1} ∪
        {Clifford.tofU hat hbt}) : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  set G := Subgroup.closure (Clifford.gateSet ι ∪
    {U | ∃ μ : ℂ, (U : Matrix (ι → F2) (ι → F2) ℂ) = μ • 1} ∪ {Clifford.tofU hat hbt})
  refine dense_of_clifford_le_of_tof (G := G) ?_ hab hat hbt
    (Subgroup.subset_closure (Or.inr rfl))
  intro C hC
  obtain ⟨c, W, hW, hCW⟩ := Clifford.exists_smul_mem_closure_gateSet ⟨C, hC⟩
  have hWG : W ∈ G := Subgroup.closure_mono (fun x hx => Or.inl (Or.inl hx)) hW
  have hC' : (C : Matrix (ι → F2) (ι → F2) ℂ) = c • (W : Matrix (ι → F2) (ι → F2) ℂ) := hCW
  have hcWinv : ((C * W⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      c • 1 := by
    change (C : Matrix (ι → F2) (ι → F2) ℂ) * star (W : Matrix (ι → F2) (ι → F2) ℂ) = c • 1
    rw [hC', Matrix.smul_mul, Unitary.mul_star_self_of_mem W.property]
  have hph : C * W⁻¹ ∈ G := Subgroup.subset_closure (Or.inl (Or.inr ⟨c, hcWinv⟩))
  have := G.mul_mem hph hWG
  simpa using this

end Main

end UniversalityToffoli
