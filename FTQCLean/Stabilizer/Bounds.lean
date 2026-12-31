/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Distance
import FTQCLean.Symplectic.GilbertVarshamov

/-!
# Bounds on stabilizers by counting

Two bounds on the parameters of stabilizer codes that are proved by counting classes of Pauli
operators, with no Hilbert space: the quantum Hamming bound for stabilizers that are not
degenerate for the errors they correct, and the quantum Gilbert-Varshamov bound, which asserts
the existence of stabilizers with given parameters. The number of classes of Pauli operators of
weight `j` on `n` qubits is `n.choose j * 3 ^ j`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 7.1 (Theorem 7.1) and Section 7.2 (Theorem 7.2), pp. 109-111.

## Main statements

* `Symp.card_weight_eq`: the number of classes of Pauli operators of a given weight.
* `StabCode.hamming_bound`: the quantum Hamming bound for stabilizers (Theorem 7.2).
* `StabCode.exists_distGE_of_gilbertVarshamov`: the quantum Gilbert-Varshamov bound
  (Theorem 7.1).
-/

open Finset

/-- On `n` qubits there are `n.choose j * 3 ^ j` classes of Pauli operators of weight `j`
(Gottesman, eq. (7.12), p. 111, for qubits). -/
theorem Symp.card_weight_eq {ι : Type*} [Fintype ι] (j : ℕ) :
    Nat.card {v : Symp ι F2 // Symp.weight v = j} = (Fintype.card ι).choose j * 3 ^ j := by
  simpa using Symp.card_weight_eq_of_field (ι := ι) (K := F2) j

/-- On `n` qubits there are `∑ j < d, n.choose j * 3 ^ j` classes of Pauli operators of weight
less than `d`. -/
theorem Symp.card_weight_lt {ι : Type*} [Fintype ι] (d : ℕ) :
    Nat.card {v : Symp ι F2 // Symp.weight v < d} =
      ∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa using Symp.card_weight_lt_of_field (ι := ι) (K := F2) d

/-- The volume `V_t(n) = ∑_{i ≤ t} 3^i (n choose i)` of the Pauli ball of radius `t`. -/
def QCode.volume (t n : ℕ) : ℕ := ∑ i ∈ Finset.range (t + 1), 3 ^ i * n.choose i

namespace QCode

/-- The radius-one Hamming ball of `r` qubits. -/
theorem volume_one (r : ℕ) : volume 1 r = 1 + 3 * r := by
  simp only [volume, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right]
  ring

/-- Adding sites cannot shrink a Hamming ball. -/
theorem volume_mono (t : ℕ) {m n : ℕ} (h : m ≤ n) : volume t m ≤ volume t n :=
  Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h)

end QCode

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The quantum Hamming bound for stabilizers: a stabilizer on `n` qubits with `k` encoded
qubits and distance at least `2 t + 1` that is not degenerate for errors of weight at most `t`
satisfies `(∑ j ≤ t, n.choose j * 3 ^ j) * 2 ^ k ≤ 2 ^ n` (Gottesman, Theorem 7.2, p. 111, for
stabilizer codes on qubits). -/
theorem hamming_bound {S : StabCode ι} {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (hn : ¬ S.IsDegenerateFor t) :
    (∑ j ∈ range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ S.numLogical ≤
      2 ^ Fintype.card ι := by
  classical
  obtain ⟨M, hM⟩ := S.exists_isBasis
  let f : {v : Symp ι F2 // Symp.weight v < t + 1} → (Fin S.rank → F2) :=
    fun v => Pauli.syndrome M (GenPauli.ofSymp v.val)
  have hf : Function.Injective f := fun v w hvw => by
    have hv : (GenPauli.ofSymp v.val : Pauli ι).weight ≤ t := by
      rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
      exact Nat.lt_succ_iff.1 v.property
    have hw : (GenPauli.ofSymp w.val : Pauli ι).weight ≤ t := by
      rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
      exact Nat.lt_succ_iff.1 w.property
    have hEq := syndrome_injOn_of_not_isDegenerateFor hM.isGeneratedBy hd hn hv hw hvw
    rw [GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp] at hEq
    exact Subtype.ext hEq
  have hle : ∑ j ∈ range (t + 1), (Fintype.card ι).choose j * 3 ^ j ≤ 2 ^ S.rank := by
    rw [← Symp.card_weight_lt (ι := ι) (t + 1)]
    calc Nat.card {v : Symp ι F2 // Symp.weight v < t + 1}
        ≤ Nat.card (Fin S.rank → F2) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective f hf
      _ = 2 ^ S.rank := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  calc (∑ j ∈ range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ S.numLogical
      ≤ 2 ^ S.rank * 2 ^ S.numLogical := Nat.mul_le_mul_right _ hle
    _ = 2 ^ Fintype.card ι := by rw [← pow_add, S.rank_add_numLogical]

/-- The quantum Gilbert-Varshamov bound: if `2 ^ k * ∑ j < d, n.choose j * 3 ^ j ≤ 2 ^ n` then
some stabilizer on `n` qubits has `k` encoded qubits and distance at least `d` (Gottesman,
Theorem 7.1, p. 109).

**Book ambiguity:** the counting argument of the book divides by `4 ^ k - 1` and so needs
`1 ≤ k`. For `k = 0` the statement holds here because the distance of a stabilizer with no
encoded qubit is `⊤`. The hypothesis `k ≤ n` is needed only for `d = 0`, where the sum is
empty. -/
theorem exists_distGE_of_gilbertVarshamov {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (h : 2 ^ k * ∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j ≤ 2 ^ Fintype.card ι) :
    ∃ S : StabCode ι, S.numLogical = k ∧ S.DistGE d := by
  obtain ⟨V, hViso, hVdim, hV⟩ := Symp.exists_isIsotropic_of_gilbertVarshamov (K := F2) hk
    (d := d) (by simpa using h)
  obtain ⟨S, hS⟩ := exists_hat_eq hViso
  refine ⟨S, ?_, by rw [distGE_iff_symp, hS]; exact hV⟩
  have h1 := S.rank_add_numLogical
  rw [rank, hS, hVdim] at h1
  omega

end StabCode
