/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPStabilizer
import FTQCLean.Codes.Quantum.Transversal.ReedMullerTriorthogonal

/-!
# The distance of a GKP code can exceed the successive minima of the dual lattice

Theorem 3 of Conrad, Eisert and Arzani (arXiv:2109.14645v3, eq. (69)) states
`Δ ≤ λ_{2n}(L^⊥) ≤ 2n / λ₁(L)`, where `Δ` is the length of the shortest vector of `L^⊥ \ L` and
`λ_{2n}(L^⊥)` is the least `r` such that `L^⊥` contains `2n` linearly independent vectors of
length at most `r`. The first inequality is false: the `2n` short independent vectors can all lie
in `L`. For a qubit stabilizer code concatenated with the square code, `L` contains the `2n`
vectors `√2 e_i`, so `λ_{2n}(L^⊥) ≤ √2`, while `Δ ≥ √(d/2)`, which is larger than `√2` once the
qubit code has distance `d ≥ 5`.

See `docs/paper-gaps/conrad22_minima_bound.tex`, which also shows that the outer inequality
`Δ ≤ 2n / λ₁(L)` still holds.

## Main statements

* `StabCode.sqrt_two_lt_of_logical`: for `d ≥ 5` every nontrivial logical vector is longer than
  `√2`.
* `GKP.exists_minima_lt_distance`: a GKP code with a nontrivial logical vector and with `2n`
  independent vectors of `L^⊥`, all shorter than every nontrivial logical vector.
-/

open Module

namespace GKP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The length of a multiple of a coordinate vector. -/
theorem pnorm_single (i : ι ⊕ ι) {a : ℝ} (ha : 0 ≤ a) :
    pnorm (Pi.single i a : Symp ι ℝ) = a := by
  have h := pnorm_sq (Pi.single i a : Symp ι ℝ)
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same] at h
  exact (pow_left_inj₀ (pnorm_nonneg _) ha two_ne_zero).1 h

omit [Fintype ι] in
/-- Nonzero multiples of the coordinate vectors are linearly independent. -/
theorem linearIndependent_single [Finite ι] {a : ℝ} (ha : a ≠ 0) :
    LinearIndependent ℝ (fun i : ι ⊕ ι => (Pi.single i a : Symp ι ℝ)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  rw [Finset.sum_apply, Finset.sum_eq_single i
    (fun j _ hj => by rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_right ha

end GKP

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vectors `√2 e_i` are stabilizer vectors of every qubit code concatenated with the square
code. -/
theorem single_sqrt_two_mem_gkp (S : StabCode ι) (i : ι ⊕ ι) :
    (Pi.single i (Real.sqrt 2) : Symp ι ℝ) ∈ S.gkp := by
  have h := GKP.embedSqrt_prime_smul_mem (p := 2) S.hat (Pi.single i 1)
  rw [GKP.embedSqrt_prime_smul_single] at h
  exact_mod_cast h

omit [DecidableEq ι] in
/-- If the qubit code has distance at least `5`, every nontrivial logical vector of the
concatenated code is longer than `√2`. -/
theorem sqrt_two_lt_of_logical {S : StabCode ι} (hS : S.DistGE 5) {y : Symp ι ℝ}
    (hy : y ∈ GKP.symplecticDual S.gkp) (hyS : y ∉ S.gkp) : Real.sqrt 2 < GKP.pnorm y :=
  (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_le (distGE_gkp hS y hy hyS)

omit [DecidableEq ι] in
/-- A concatenated code that encodes a qubit has a nontrivial logical vector. -/
theorem exists_logical_gkp {S : StabCode ι} (hS : S.numLogical ≠ 0) :
    ∃ y ∈ GKP.symplecticDual S.gkp, y ∉ S.gkp := by
  by_contra h
  push Not at h
  have h1 := S.relIndex_gkp
  have h0 : (GKP.symplecticDual S.gkp).toAddSubgroup ≤ S.gkp.toAddSubgroup := fun y hy => h y hy
  rw [AddSubgroup.relIndex_eq_one.2 h0] at h1
  have h2 : 1 < 2 ^ S.numLogical := Nat.one_lt_two_pow hS
  nlinarith

end StabCode

namespace GKP

/-- **The bound `Δ ≤ λ_{2n}(L^⊥)` is false** (arXiv:2109.14645v3, Theorem 3, eq. (69)). There is a
qubit stabilizer code whose concatenation with the square code has a nontrivial logical vector, and
whose dual lattice contains `2n` linearly independent vectors that are all shorter than every
nontrivial logical vector. The code is the punctured Reed–Muller code of distance `7` on
`2^7 - 1` qubits. -/
theorem exists_minima_lt_distance :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S : StabCode ι) (v : ι ⊕ ι → Symp ι ℝ),
      (∃ y ∈ symplecticDual S.gkp, y ∉ S.gkp) ∧ LinearIndependent ℝ v ∧
      ∀ i, v i ∈ symplecticDual S.gkp ∧
        ∀ y ∈ symplecticDual S.gkp, y ∉ S.gkp → pnorm (v i) < pnorm y := by
  let S := (PuncturedRMTriorthogonal.triorthogonal (m := 7) (r := 2) (by norm_num)
    (by norm_num)).toCSSCode.toStabCode
  have hd : S.DistGE 5 := fun P hP hw =>
    PuncturedRMTriorthogonal.distGE (m := 7) (r := 2) (by norm_num) (by norm_num) P hP
      (hw.trans (by norm_num))
  have hk : S.numLogical ≠ 0 := by
    rw [PuncturedRMTriorthogonal.numLogical]
    exact one_ne_zero
  refine ⟨_, inferInstance, inferInstance, S, fun i => Pi.single i (Real.sqrt 2),
    StabCode.exists_logical_gkp hk,
    linearIndependent_single (Real.sqrt_pos.2 (by norm_num)).ne', fun i =>
    ⟨S.gkp_le_symplecticDual (S.single_sqrt_two_mem_gkp i), fun y hy hyS => ?_⟩⟩
  rw [pnorm_single i (Real.sqrt_nonneg 2)]
  exact StabCode.sqrt_two_lt_of_logical hd hy hyS

end GKP
