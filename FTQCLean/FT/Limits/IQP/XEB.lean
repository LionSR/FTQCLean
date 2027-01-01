/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.IQP.Collision

/-!
# IQP circuits with `{CCZ, CZ, Z}` and CNOT layers; the cross-entropy benchmark

Bluvstein et al., arXiv:2312.03982, Methods, *Classically hard circuits with [[8,3,2]] codes*.

An IQP circuit on `n` qubits prepares `|+⟩^{⊗n}`, applies a diagonal phase `(-1)^{f(z)}` and
measures in the `X` basis; its output amplitude is the path sum
`2^{-n} ∑_z (-1)^{f(z) + x·z}` (`IQP.ampOf`). For `{CCZ, CZ, Z}` gates `f` is a polynomial of
degree three (`IQP.cubicPhase`); the degree-2 circuits of `FT/Limits/IQP/Collision.lean` are the
case without `CCZ` (`IQP.amp_eq_ampOf`).

* `IQP.sum_probOf`: the output probabilities of every IQP circuit sum to one.
* `IQP.pathSum_equiv`: a layer of CNOT gates between two diagonal layers acts on bit
  strings by an invertible linear map `L`, and the path sum of `D_g P_L D_f` is that of the IQP
  circuit with phase `f ∘ L⁻¹ + g`. This is the source's remark that the CNOT layers "permute
  bitstrings" and the hypercube circuits are "equivalent to an effective IQP circuit". The
  amplitude is given by its path sum; the identification of the path sum with the matrix element
  of the gate sequence is not restated here.
* `IQP.xeb`: the cross-entropy benchmark `XEB = 2^N ∑_x p(x) q(x) − 1`;
  `IQP.xeb_uniform`: a uniform measured distribution has `XEB = 0`;
  `IQP.avgIdealXEB_eq`: averaged over uniformly random degree-2 IQP circuits the ideal
  `XEB = 2^N ∑_x p(x)² − 1` is `2 − 2^{1−N}`, the "uniform-IQP value of 2" of the source, from
  the collision probability `IQP.avgCollision_eq`.

The hypercube connectivity, anticoncentration of the hypercube ensemble (ED Fig. 9) and the
relation between XEB and fidelity are numerical or cited and are not formalized.
-/

open Finset

namespace IQP

variable {n : ℕ}

/-- The output amplitude of the IQP circuit with phase polynomial `f`:
`⟨x| H^{⊗n} (-1)^{f} H^{⊗n} |0^n⟩ = 2^{-n} ∑_z (-1)^{f(z) + x·z}`. -/
noncomputable def ampOf (f : (Fin n → F2) → F2) (x : Fin n → F2) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → F2, sgn (f z + x ⬝ᵥ z)

/-- The output probability of the IQP circuit with phase polynomial `f`. -/
noncomputable def probOf (f : (Fin n → F2) → F2) (x : Fin n → F2) : ℝ :=
  ampOf f x ^ 2

theorem amp_eq_ampOf (a : Fin n → F2) (b : Fin n × Fin n → F2) : amp a b = ampOf (phase a b) :=
  rfl

theorem prob_eq_probOf (a : Fin n → F2) (b : Fin n × Fin n → F2) :
    prob a b = probOf (phase a b) :=
  rfl

/-- The phase polynomial of a circuit of `CCZ`, `CZ` and `Z` gates: a cubic polynomial
`∑ c_{klm} z_k z_l z_m + ∑ b_{kl} z_k z_l + ∑ a_k z_k` over `F₂` (arXiv:2312.03982, Methods:
"randomly applied `{CCZ, CZ, Z}` gates (random degree-3 polynomials)"). -/
def cubicPhase (c : Fin n × Fin n × Fin n → F2) (a : Fin n → F2) (b : Fin n × Fin n → F2)
    (z : Fin n → F2) : F2 :=
  c ⬝ᵥ (fun p => z p.1 * z p.2.1 * z p.2.2) + phase a b z

theorem sgn_mul_self (u : F2) : sgn u * sgn u = 1 := by
  rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

/-- **The output distribution of an IQP circuit is normalized**: `∑_x p_f(x) = 1`. -/
theorem sum_probOf (f : (Fin n → F2) → F2) : ∑ x, probOf f x = 1 := by
  classical
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have key : ∀ x : Fin n → F2, probOf f x = ((2 : ℝ) ^ n)⁻¹ ^ 2 *
      ∑ z : Fin n → F2, ∑ z' : Fin n → F2, sgn (f z) * sgn (f z') * sgn (x ⬝ᵥ (z + z')) := by
    intro x
    rw [probOf, ampOf, mul_pow, pow_two (∑ z : Fin n → F2, sgn (f z + x ⬝ᵥ z)),
      Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [dotProduct_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  simp_rw [key, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hz : ∀ z : Fin n → F2, ∑ x : Fin n → F2, ∑ z' : Fin n → F2,
      sgn (f z) * sgn (f z') * sgn (x ⬝ᵥ (z + z')) = (2 : ℝ) ^ n := by
    intro z
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hd : ∀ z' : Fin n → F2, ∑ x : Fin n → F2, sgn (x ⬝ᵥ (z + z')) =
        if z' = z then (2 : ℝ) ^ n else 0 := by
      intro z'
      rw [sum_sgn_dotProduct, Fintype.card_fin]
      congr 1
      apply propext
      constructor
      · intro h; funext i
        have := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        exact (CharTwo.add_eq_zero.1 this).symm
      · rintro rfl; funext i; exact CharTwo.add_self_eq_zero _
    simp_rw [hd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sgn_mul_self, one_mul]
  simp_rw [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  field_simp

/-- **CNOT layers give an effective IQP circuit** (arXiv:2312.03982, Methods: the CNOTs "permute
bitstrings", so the circuits are "equivalent to an effective IQP circuit"). A layer of CNOT gates
acts on bit strings by an invertible linear map `L` (the statement holds for every bijection
`L`); the path sum of the circuit
`H^{⊗n} D_g P_L D_f H^{⊗n}` is the amplitude of the IQP circuit with phase `f ∘ L⁻¹ + g`. -/
theorem pathSum_equiv (f g : (Fin n → F2) → F2)
    (L : (Fin n → F2) ≃ (Fin n → F2)) (x : Fin n → F2) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → F2, sgn (f z + g (L z) + x ⬝ᵥ L z) =
      ampOf (fun w => f (L.symm w) + g w) x := by
  rw [ampOf]
  congr 1
  exact Fintype.sum_equiv L _ _ fun z => by simp

/-- The **cross-entropy benchmark** `XEB = 2^N ∑_x p(x) q(x) − 1` of a measured distribution `q`
against the ideal distribution `p` (arXiv:2312.03982, Methods). -/
noncomputable def xeb (p q : (Fin n → F2) → ℝ) : ℝ :=
  2 ^ n * ∑ x, p x * q x - 1

/-- A uniform measured distribution has `XEB = 0` (arXiv:2312.03982, Methods: "if noise
overwhelms the circuit, the measured distribution will be uniform, and the measured XEB will
be 0"). -/
theorem xeb_uniform (p : (Fin n → F2) → ℝ) (hp : ∑ x, p x = 1) :
    xeb p (fun _ => ((2 : ℝ) ^ n)⁻¹) = 0 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [xeb, ← Finset.sum_mul, hp, one_mul, mul_inv_cancel₀ h2, sub_self]

/-- **The average ideal XEB of random degree-2 IQP circuits** is `2 − 2^{1−N}`
(arXiv:2312.03982, Methods, "the uniform-IQP value of 2"), from the average collision
probability `3·2^{-N} − 2^{-2N+1}` (`avgCollision_eq`). -/
theorem avgIdealXEB_eq (n : ℕ) :
    ((2 : ℝ) ^ n * 2 ^ (n * n))⁻¹ *
        ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, xeb (prob a b) (prob a b) =
      2 - 2 / 2 ^ n := by
  have hcol := avgCollision_eq n
  have hpp : ∀ (a : Fin n → F2) (b : Fin n × Fin n → F2) (x : Fin n → F2),
      prob a b x ^ 2 = prob a b x * prob a b x := fun _ _ _ => sq _
  simp only [avgCollision, hpp] at hcol
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h2' : (0 : ℝ) < 2 ^ (n * n) := by positivity
  generalize hS : ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, ∑ x : Fin n → F2,
    prob a b x * prob a b x = S at hcol
  have hsum : ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, xeb (prob a b) (prob a b) =
      2 ^ n * S - 2 ^ n * 2 ^ (n * n) := by
    simp only [xeb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hS]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    push_cast
    ring
  rw [hsum]
  have hS' : S = (3 / 2 ^ n - 2 / 2 ^ (2 * n)) * (2 ^ n * 2 ^ (n * n)) := by
    rw [← hcol]; field_simp
  rw [hS', show (2 : ℝ) ^ (2 * n) = 2 ^ n * 2 ^ n by rw [two_mul, pow_add]]
  field_simp
  ring

end IQP
