/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.Quantum
import FTQCLean.Classical.Cyclic.BinaryBCH

/-!
# Quantum Reed–Solomon codes are quantum MDS

Let `p` be a prime, `n ∣ p - 1` and `α ∈ 𝔽_p` a primitive `n`-th root of unity. The Reed–Solomon
code with zeros `α, α², …, α^{δ-1}` has generator `∏_{j=1}^{δ-1} (X - α^j)` and dimension
`n - δ + 1` (`QuantumRS.map_bchGen`). If `2(δ - 1) < n`, no two zeros multiply to `1`, so the
code contains its dual, and the qudit CSS construction gives

`[[n, n - 2(δ - 1), ≥ δ]]_p`

(`QuantumRS.exists_quantumMDS`). These codes meet the quantum Singleton bound
`n - k ≥ 2(d - 1)` with equality.

## References

* M. Grassl, T. Beth and M. Rötteler, *On optimal quantum codes*, Int. J. Quantum Inf. 2 (2004).
* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inf. Theory 52 (2006), §VII.
-/

open Polynomial Finset Module

namespace CyclicCode.QuantumRS

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- `𝔽_p` contains a primitive `n`-th root of unity for every `n ∣ p - 1`. -/
theorem exists_primitive (hn : n ∣ p - 1) : ∃ α : ZMod p, IsPrimitiveRoot α n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
  have h2 : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hprim : IsPrimitiveRoot (g : ZMod p) (p - 1) := by
    have := IsPrimitiveRoot.orderOf (g : ZMod p)
    rwa [orderOf_units, h1, h2] at this
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨k, hk⟩ := hn
  exact ⟨(g : ZMod p) ^ k, hprim.pow (by omega) (by rw [hk, mul_comm])⟩

variable [NeZero n] {α : ZMod p}

/-- The Reed–Solomon generator `lcm_{1 ≤ j < δ} m_{α^j}` is `∏_{j=1}^{δ-1} (X - α^j)`. -/
theorem map_bchGen (hα : IsPrimitiveRoot α n) {δ : ℕ} (hδ : δ ≤ n) :
    (bchGen (ZMod p) α 1 δ).map (algebraMap (ZMod p) (ZMod p)) =
      ∏ j ∈ Icc 1 (δ - 1), (X - C (α ^ j)) := by
  have hmon := bchGen_monic (K := ZMod p) α 1 δ
  have hlt : ∀ j ∈ Icc 1 (δ - 1), j < n := fun j hj => by
    have := (mem_Icc.1 hj).2
    have := NeZero.ne n
    omega
  have hdeg : (∏ j ∈ Icc 1 (δ - 1), (X - C (α ^ j))).natDegree = δ - 1 := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
      sum_congr rfl fun j _ => natDegree_X_sub_C (α ^ j)]
    simp
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun j _ =>
    monic_X_sub_C _) (hmon.map _) ?_ ?_
  · refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) fun j hj => ?_
    · refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h' => hij ?_).isUnit
      exact hα.pow_inj (hlt i hi) (hlt j hj) h'
    · rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
      have h := aeval_bchGen (K := ZMod p) α 1 δ (j := j - 1) (by
        have := mem_Icc.1 hj
        omega)
      rwa [show 1 + (j - 1) = j by have := (mem_Icc.1 hj).1; omega] at h
  · rw [hdeg, natDegree_map]
    have := natDegree_bchGen_le (K := ZMod p) α 1 δ
    rwa [finrank_self, mul_one] at this

theorem natDegree_bchGen (hα : IsPrimitiveRoot α n) {δ : ℕ} (hδ : δ ≤ n) :
    (bchGen (ZMod p) α 1 δ).natDegree = δ - 1 := by
  rw [← natDegree_map (algebraMap (ZMod p) (ZMod p)), map_bchGen hα hδ,
    natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
    sum_congr rfl fun j _ => natDegree_X_sub_C (α ^ j)]
  simp

/-- If `2(δ - 1) < n`, the Reed–Solomon code with zeros `α, …, α^{δ-1}` contains its dual. -/
theorem dual_le (hα : IsPrimitiveRoot α n) {δ : ℕ} (hδ : 2 * (δ - 1) < n) :
    (gen n (bchGen (ZMod p) α 1 δ)).dual ≤ gen n (bchGen (ZMod p) α 1 δ) := by
  obtain ⟨h, hh⟩ := bchGen_dvd (K := ZMod p) hα 1 δ
  refine dual_le_of_roots hα hh.symm (bchGen_monic α 1 δ) (Icc 1 (δ - 1))
    (fun j hj => ?_) (map_bchGen hα (by omega)) ?_
  · have := (mem_Icc.1 hj).2
    omega
  · intro i hi j hj hdvd
    have hi' := mem_Icc.1 hi
    have hj' := mem_Icc.1 hj
    have := Nat.le_of_dvd (by omega) hdvd
    omega

open QuditStabCode in
/-- **Quantum MDS codes.** For a prime `p`, `n ∣ p - 1` and `1 ≤ δ` with `2(δ - 1) < n`, there is a
qudit stabilizer code over `𝔽_p` on `n` qudits with `n - 2(δ - 1)` logical qudits and distance at
least `δ`: it meets the quantum Singleton bound. -/
theorem exists_quantumMDS (hn : n ∣ p - 1) {δ : ℕ} (hδ : 2 * (δ - 1) < n) :
    ∃ Q : QuditStabCode p (ZMod n), Q.numLogical = n - 2 * (δ - 1) ∧ δ ≤ Q.distance := by
  obtain ⟨α, hα⟩ := exists_primitive (p := p) hn
  obtain ⟨hQ1, hQ2⟩ := quantum_params (dual_le hα hδ) (reedSolomon_params hα 1 δ).2
  refine ⟨_, ?_, hQ2⟩
  rw [finrank_gen (bchGen_monic α 1 δ) (bchGen_dvd hα 1 δ), natDegree_bchGen hα (by omega)] at hQ1
  omega

end CyclicCode.QuantumRS
