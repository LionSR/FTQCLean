/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Octahedron

/-!
# `B_1 = STAB_1`

Theorem 1 (vi) of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872), `B_1 = STAB_1`, with `STAB_1`
the convex hull of the Clifford images of `|0⟩` (`stabSet`, the paper's definition). The six
vertices `(1 ± σ_a)/2` of the octahedron are Clifford images of `|0⟩⟨0| = (1 + σ_Z)/2`: the
unitaries `(σ_a + σ_Z)/√2` for `a = X, Y` exchange `σ_a` and `σ_Z`, and Pauli matrices flip
signs. Together with `mem_boundSet_unit_iff` (`B_1` is the octahedron) and
`stabSet_subset_boundSet` this gives `B_1 = STAB_1`.

## Main statements

* `BoundMagic.isClifford_pauli`, `BoundMagic.IsClifford.mul`.
* `BoundMagic.vertex_mem_stabSet`: the vertices of the octahedron are in `STAB_1`.
* `BoundMagic.boundSet_unit_eq_stabSet`: `B_1 = STAB_1`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

/-! ### Clifford unitaries -/

theorem isClifford_pauli {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Symp ι F2) :
    IsClifford (pauli w) where
  conjTranspose_mul_self := by rw [conjTranspose_pauli, pauli_mul_self]
  mul_conjTranspose_self := by rw [conjTranspose_pauli, pauli_mul_self]
  conj_pauli v := by
    refine ⟨v, ?_⟩
    rw [conjTranspose_pauli, pauli_mul_pauli_mul_pauli, chi]
    rcases F2.eq_zero_or_eq_one (Symp.form w v) with h | h <;> rw [h]
    · left; simp
    · right; simp [show (1 : F2).val = 1 from rfl]

theorem IsClifford.mul {ι : Type*} [Fintype ι] [DecidableEq ι] {U V : QubitOp ι} (hU : IsClifford U)
    (hV : IsClifford V) : IsClifford (U * V) where
  conjTranspose_mul_self := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.conjTranspose_mul_self,
      Matrix.one_mul, hV.conjTranspose_mul_self]
  mul_conjTranspose_self := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV.mul_conjTranspose_self,
      Matrix.one_mul, hU.mul_conjTranspose_self]
  conj_pauli v := by
    obtain ⟨w, hw⟩ := hV.conj_pauli v
    obtain ⟨u, hu⟩ := hU.conj_pauli w
    refine ⟨u, ?_⟩
    have e : U * V * pauli v * (U * V)ᴴ = U * (V * pauli v * Vᴴ) * Uᴴ := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    rcases hw with hw | hw <;> rw [hw]
    · exact hu
    · rw [Matrix.mul_neg, Matrix.neg_mul]
      rcases hu with hu | hu <;> rw [hu]
      · right; rfl
      · left; rw [neg_neg]

/-! ### Three pairwise anticommuting involutions -/

section Ring

variable {R : Type*} [Ring R] {A B C : R}

theorem hadamard_one (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) :
    (A + B) * (A + B) = 2 := by
  calc (A + B) * (A + B) = A * A + B * B + (A * B + B * A) := by noncomm_ring
    _ = 2 := by rw [hA, hB, hAB, neg_add_cancel, add_zero]; norm_num

theorem hadamard_right (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) :
    (A + B) * B * (A + B) = 2 * A := by
  have h1 : A * B * A = -B := by rw [hAB, neg_mul, mul_assoc, hA, mul_one]
  calc (A + B) * B * (A + B) = A * B * A + A * (B * B) + B * B * A + B * (B * B) := by
        noncomm_ring
    _ = 2 * A := by rw [h1, hB, mul_one, one_mul, mul_one]; noncomm_ring

theorem hadamard_left (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) :
    (A + B) * A * (A + B) = 2 * B := by
  have hBA : B * A = -(A * B) := by rw [hAB, neg_neg]
  have := hadamard_right hB hA hBA
  rwa [add_comm B A] at this

theorem hadamard_third (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A))
    (hAC : A * C = -(C * A)) (hBC : B * C = -(C * B)) :
    (A + B) * C * (A + B) = -(2 * C) := by
  have h1 : A * C * A = -C := by rw [hAC, neg_mul, mul_assoc, hA, mul_one]
  have h2 : B * C * B = -C := by rw [hBC, neg_mul, mul_assoc, hB, mul_one]
  have hBA : B * A = -(A * B) := by rw [hAB, neg_neg]
  have hCA : C * A = -(A * C) := by rw [hAC, neg_neg]
  have h3 : B * C * A = -(A * C * B) := by
    rw [hBC, neg_mul, mul_assoc, hBA, mul_neg, neg_neg, ← mul_assoc, hCA, neg_mul]
  calc (A + B) * C * (A + B) = A * C * A + B * C * B + (A * C * B + B * C * A) := by
        noncomm_ring
    _ = -(2 * C) := by rw [h1, h2, h3, add_neg_cancel, add_zero]; noncomm_ring

end Ring

/-! ### One qubit -/

/-- The labels of `X`, `Y`, `Z`. -/
abbrev lX : Symp Unit F2 := lab 1 0
abbrev lY : Symp Unit F2 := lab 1 1
abbrev lZ : Symp Unit F2 := lab 0 1

theorem lab_cases (v : Symp Unit F2) : v = 0 ∨ v = lX ∨ v = lY ∨ v = lZ := by
  have hv : v = lab (Symp.x v ()) (Symp.z v ()) := by
    refine Symp.ext_xz ?_ ?_ <;> funext u <;> cases u <;> rfl
  rw [hv]
  rcases F2.eq_zero_or_eq_one (Symp.x v ()) with h1 | h1 <;>
    rcases F2.eq_zero_or_eq_one (Symp.z v ()) with h2 | h2 <;> rw [h1, h2]
  · left; exact lab_zero
  · right; right; right; rfl
  · right; left; rfl
  · right; right; left; rfl

theorem anticomm_of_chi {a b : Symp Unit F2} (h : chi a b = -1) :
    pauli a * pauli b = -(pauli b * pauli a) := by
  have e := pauli_mul_pauli_mul_pauli a b
  rw [h, neg_one_smul] at e
  calc pauli a * pauli b = pauli a * pauli b * pauli a * pauli a := by
        rw [Matrix.mul_assoc _ (pauli a), pauli_mul_self, Matrix.mul_one]
    _ = -(pauli b * pauli a) := by rw [e, Matrix.neg_mul]

theorem chi_XZ : chi lX lZ = -1 := by rw [chi_lab]; norm_num [show (1 : F2).val = 1 from rfl]
theorem chi_YZ : chi lY lZ = -1 := by rw [chi_lab]; norm_num [show (1 : F2).val = 1 from rfl]
theorem chi_XY : chi lX lY = -1 := by rw [chi_lab]; norm_num [show (1 : F2).val = 1 from rfl]
theorem chi_YX : chi lY lX = -1 := by rw [chi_lab]; norm_num [show (1 : F2).val = 1 from rfl]
theorem chi_ZX : chi lZ lX = -1 := by rw [chi_lab]; norm_num [show (1 : F2).val = 1 from rfl]
theorem chi_ZY : chi lZ lY = -1 := by rw [chi_lab]; norm_num [show (1 : F2).val = 1 from rfl]

/-- The unitary `(σ_a + σ_b)/√2`. -/
noncomputable def hadamardOp (a b : Symp Unit F2) : QubitOp Unit :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (pauli a + pauli b)

theorem hadamardOp_conj (a b : Symp Unit F2) (X : QubitOp Unit) :
    hadamardOp a b * X * (hadamardOp a b)ᴴ = (2⁻¹ : ℂ) • ((pauli a + pauli b) * X *
      (pauli a + pauli b)) := by
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [hadamardOp, conjTranspose_smul, conjTranspose_add, conjTranspose_pauli,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, hs]

/-- If `σ_a`, `σ_b`, `σ_c` pairwise anticommute (`{a, b, c} = {X, Y, Z}`), then
`(σ_a + σ_b)/√2` is a Clifford unitary exchanging `σ_a` and `σ_b`. -/
theorem isClifford_hadamardOp {a b c : Symp Unit F2}
    (hab : chi a b = -1) (hac : chi a c = -1) (hbc : chi b c = -1)
    (hcover : ∀ v : Symp Unit F2, v = 0 ∨ v = a ∨ v = b ∨ v = c) :
    IsClifford (hadamardOp a b) ∧
      hadamardOp a b * pauli b * (hadamardOp a b)ᴴ = pauli a := by
  have hA := pauli_mul_self a
  have hB := pauli_mul_self b
  have hAB := anticomm_of_chi hab
  have hAC := anticomm_of_chi hac
  have hBC := anticomm_of_chi hbc
  have two : ∀ M : QubitOp Unit, (2⁻¹ : ℂ) • ((2 : QubitOp Unit) * M) = M := fun M => by
    rw [show (2 : QubitOp Unit) = (2 : ℂ) • (1 : QubitOp Unit) by
      rw [two_smul, one_add_one_eq_two], Matrix.smul_mul, Matrix.one_mul, smul_smul]; norm_num
  have cB : hadamardOp a b * pauli b * (hadamardOp a b)ᴴ = pauli a := by
    rw [hadamardOp_conj, hadamard_right hA hB hAB, two]
  have cA : hadamardOp a b * pauli a * (hadamardOp a b)ᴴ = pauli b := by
    rw [hadamardOp_conj, hadamard_left hA hB hAB, two]
  have cC : hadamardOp a b * pauli c * (hadamardOp a b)ᴴ = -pauli c := by
    rw [hadamardOp_conj, hadamard_third hA hB hAB hAC hBC, smul_neg, two]
  have c1 : hadamardOp a b * (hadamardOp a b)ᴴ = 1 := by
    have := hadamardOp_conj a b 1
    rw [Matrix.mul_one, Matrix.mul_one, hadamard_one hA hB hAB] at this
    rw [this, show (2 : QubitOp Unit) = (2 : ℂ) • (1 : QubitOp Unit) by
      rw [two_smul, one_add_one_eq_two], smul_smul]; norm_num
  have hH : (hadamardOp a b)ᴴ = hadamardOp a b := by
    simp only [hadamardOp, conjTranspose_smul, conjTranspose_add, conjTranspose_pauli,
      star_inv₀, Complex.star_def, Complex.conj_ofReal]
  refine ⟨⟨by rw [hH]; rw [hH] at c1; exact c1, c1, fun v => ?_⟩, cB⟩
  rcases hcover v with h | h | h | h <;> rw [h]
  · exact ⟨0, Or.inl (by rw [pauli_zero, Matrix.mul_one, c1])⟩
  · exact ⟨b, Or.inl cA⟩
  · exact ⟨a, Or.inl cB⟩
  · exact ⟨c, Or.inr cC⟩

/-! ### The vertices are stabilizer states -/

theorem zeroState_unit : zeroState Unit = vertex lZ 1 := by
  have h := two_pow_smul_zeroState (ι := Unit)
  have e : (Symp.mk 0 (fun _ => 1) : Symp Unit F2) = lZ := rfl
  rw [sum_unit_F2, show (Symp.mk 0 (fun _ => 0) : Symp Unit F2) = 0 from lab_zero,
    pauli_zero, e, Fintype.card_unit, pow_one] at h
  rw [vertex, Complex.ofReal_one, one_smul, ← h, smul_smul]
  norm_num

theorem conj_vertex_flip {a b : Symp Unit F2} (h : chi b a = -1) :
    pauli b * vertex a 1 * (pauli b)ᴴ = vertex a (-1) := by
  rw [conjTranspose_pauli]
  simp only [vertex, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, pauli_mul_self, pauli_mul_pauli_mul_pauli, h]
  push_cast
  module

theorem pureStab_conj {U : QubitOp Unit} (hU : IsClifford U) {ρ : QubitOp Unit}
    (hρ : ρ ∈ pureStab Unit) :
    U * ρ * Uᴴ ∈ pureStab Unit := by
  obtain ⟨V, hV, rfl⟩ := hρ
  exact ⟨U * V, hU.mul hV, by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

theorem vertex_mem_pureStab {a : Symp Unit F2} (ha : a ≠ 0) {s : ℝ} (hs : s * s = 1) :
    vertex a s ∈ pureStab Unit := by
  have h0 : zeroState Unit ∈ pureStab Unit :=
    ⟨1, ⟨by simp, by simp, fun v => ⟨v, Or.inl (by simp)⟩⟩, by simp⟩
  have hXZ := isClifford_hadamardOp chi_XZ chi_XY chi_ZY (fun v => by
    rcases lab_cases v with h | h | h | h <;> simp [h])
  have hYZ := isClifford_hadamardOp chi_YZ chi_YX chi_ZX (fun v => by
    rcases lab_cases v with h | h | h | h <;> simp [h])
  have conjV : ∀ a b : Symp Unit F2, ∀ U, U * pauli b * Uᴴ = pauli a → U * Uᴴ = 1 →
      U * vertex b 1 * Uᴴ = vertex a 1 := fun a b U hU h1 => by
    simp only [vertex, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, h1, hU]
  have pos : ∀ a, a = lX ∨ a = lY ∨ a = lZ → vertex a 1 ∈ pureStab Unit := by
    rintro a (rfl | rfl | rfl)
    · rw [← conjV lX lZ _ hXZ.2 hXZ.1.mul_conjTranspose_self, ← zeroState_unit]
      exact pureStab_conj hXZ.1 h0
    · rw [← conjV lY lZ _ hYZ.2 hYZ.1.mul_conjTranspose_self, ← zeroState_unit]
      exact pureStab_conj hYZ.1 h0
    · rw [← zeroState_unit]; exact h0
  have hs' : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have ha' : a = lX ∨ a = lY ∨ a = lZ := by
    rcases lab_cases a with h | h | h | h
    · exact absurd h ha
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hs' with rfl | rfl
  · exact pos a ha'
  · rcases ha' with rfl | rfl | rfl
    · rw [← conj_vertex_flip chi_ZX]; exact pureStab_conj (isClifford_pauli _) (pos _ (by simp))
    · rw [← conj_vertex_flip chi_ZY]; exact pureStab_conj (isClifford_pauli _) (pos _ (by simp))
    · rw [← conj_vertex_flip chi_XZ]; exact pureStab_conj (isClifford_pauli _) (pos _ (by simp))

theorem trace_of_mem_stabSet {ρ : QubitOp Unit} (hρ : ρ ∈ stabSet Unit) : ρ.trace = 1 :=
  trace_of_mem_boundSet (stabSet_subset_boundSet hρ)

/-- **Theorem 1 (vi)** of arXiv:2611.34872: `B_1 = STAB_1`, with `STAB_1` the convex hull of
the Clifford images of `|0⟩`. -/
theorem boundSet_unit_eq_stabSet : boundSet Unit = stabSet Unit := by
  refine subset_antisymm (fun ρ hρ => ?_) stabSet_subset_boundSet
  obtain ⟨h1, h2, h3⟩ := mem_boundSet_unit_iff.1 hρ
  exact mem_of_blochSum_le (convex_convexHull ℝ _) (fun _ h => trace_of_mem_stabSet h)
    (fun _ ha _ hs => subset_convexHull ℝ _ (vertex_mem_pureStab ha hs)) h1 h2 h3

end BoundMagic
