/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Fold.JointLayers
import FTQCLean.Stabilizer.ProductCodes.HGP.FoldGadgets

/-!
# The fold gadgets of a symmetric hypergraph product code with signs

arXiv:2407.18490 (Xu et al.), Fig. `fig:Clifford_circuits`(a), (b) and Table `tab:HGP_gadgets`:
on the symmetric hypergraph product code `CSSCode.hgp H H` the fold-transversal H-SWAP (`H` on
every qubit followed by the swaps `q ↔ τ q`, `τ (a, b) = (b, a)` on both sublattices) and CZ-S
(`CZ` on every pair `{q, τ q}`, `S` on the diagonal `(a, a)` of the `n × n` sublattice, `S†` on
the diagonal `(c, c)` of the `r × r` sublattice) are Clifford conjugations that carry every
stabilizer, sign included, to a stabilizer. `Stabilizer/ProductCodes/HGP/FoldGadgets.lean` records
their binary symplectic actions; this file supplies the signs, through the fold layers of
`FT/AlgorithmicFT/Fold/JointLayers.lean`.

The `Z` check row `(j, i)` of `hgpHZ H H` meets the diagonal `(a, a)` of the first sublattice
only at `a = j`, with value `H i j`, and the diagonal `(c, c)` of the second only at `c = i`, with
the same value `H i j`; and it contains no pair `{q, τ q}`, `q ≠ τ q`. So the `X` check `h ∘ τ`
acquires `i ^ (H i j + 3 H i j) = 1` under CZ-S: this is the sign condition `AFT.FoldCode.SignOK`
with `S` on one diagonal sublattice and `S†` on the other.

## Main results

* `HGPFold.hgpFoldCode`: the code `hgpHZ H H` with the fold `τ`, `S` on the first diagonal and
  `S†` on the second, as an `AFT.FoldCode`.
* `HGPFold.hgpHZ_isFoldCSS`: the fold CSS condition `∑_q h_j(q) h_{j'}(τ q) = 0`.
* `HGPFold.hgpFoldCode_signOK`: the sign condition of CZ-S.
* `HGPFold.hgpFoldCode_hstab`: every layer of transversal `CNOT`, H-SWAP and CZ-S carries every
  product of checks to a product of checks with sign `+1`.
* `HGPFold.hgpFoldCode_detOK`: the detectors of any circuit of these layers are deterministic.

**Scope restriction (stabilizer signs):** the signs are proved for the stabilizer group, in the
frame of `FT/AlgorithmicFT/Fold/JointLayers.lean`; the signs of the logical action are those of
`Stabilizer/ProductCodes/HGP/FoldGadgets.lean` (binary), up to logical Pauli corrections. Documented
in `docs/paper-gaps/xu24_hgp_clifford_generation.tex`.
-/

open Matrix Finset

namespace HGPFold

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]

/-- arXiv:2407.18490, Fig. `fig:Clifford_circuits`(a), (b): the `Z` check `j` and the `Z` check
`j'` composed with `τ` overlap evenly, because the latter is the `X` check `j'.swap`
(`HGPFold.hgpHZ_eq_submatrix`). -/
theorem hgpHZ_isFoldCSS (H : Matrix r n F2) (j j' : n × r) :
    ∑ q, hgpHZ H H j q * hgpHZ H H j' (transpose r n q) = 0 := by
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H H) j'.swap) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hf : hgpHZ H H j' (transpose r n q) = hgpHX H H j'.swap q := by
    rw [hgpHZ_eq_submatrix, Matrix.submatrix_apply, transpose_transpose]
    rfl
  rw [hf, mul_comm]

/-- A sum over the fixed qubits of `τ`: the diagonals of the two sublattices.
(arXiv:2407.18490, Fig. `fig:Clifford_circuits`(b)) -/
theorem sum_fixed_transpose {M : Type*} [AddCommMonoid M] (f : (n × n) ⊕ (r × r) → M) :
    ∑ q ∈ univ.filter (fun q => transpose r n q = q), f q =
      ∑ a, f (Sum.inl (a, a)) + ∑ c, f (Sum.inr (c, c)) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [transpose_inl, transpose_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> rw [Finset.sum_eq_single a] <;>
    simp (config := { contextual := true }) [eq_comm]

omit [Fintype r] in
/-- The check row `(j, i)` meets the first diagonal in the value `H i j`.
(arXiv:2407.18490, Fig. `fig:Clifford_circuits`(b)) -/
theorem sum_val_inl_diag (H : Matrix r n F2) (j : n × r) :
    ∑ a, ((hgpHZ H H j (Sum.inl (a, a))).val : ZMod 4) = ((H j.2 j.1).val : ZMod 4) := by
  obtain ⟨j₁, i₂⟩ := j
  rw [Finset.sum_eq_single j₁]
  · simp
  · intro a _ ha
    simp [hgpHZ_apply_inl, Ne.symm ha]
  · simp

omit [Fintype n] in
/-- The check row `(j, i)` meets the second diagonal in the value `H i j`.
(arXiv:2407.18490, Fig. `fig:Clifford_circuits`(b)) -/
theorem sum_val_inr_diag (H : Matrix r n F2) (j : n × r) :
    ∑ c, ((hgpHZ H H j (Sum.inr (c, c))).val : ZMod 4) = ((H j.2 j.1).val : ZMod 4) := by
  obtain ⟨j₁, i₂⟩ := j
  rw [Finset.sum_eq_single i₂]
  · simp
  · intro c _ hc
    simp [hgpHZ_apply_inr, Ne.symm hc]
  · simp

omit [Fintype r] [Fintype n] in
/-- **A check of the symmetric hypergraph product contains no pair `{q, τ q}`, `q ≠ τ q`.**
(arXiv:2407.18490, Fig. `fig:Clifford_circuits`(b)) -/
theorem hgpHZ_mul_transpose (H : Matrix r n F2) (j : n × r) (q : (n × n) ⊕ (r × r))
    (hq : transpose r n q ≠ q) : hgpHZ H H j q * hgpHZ H H j (transpose r n q) = 0 := by
  obtain ⟨j₁, i₂⟩ := j
  rcases q with ⟨a, b⟩ | ⟨a, b⟩
  · have hab : a ≠ b := fun e => hq (by subst e; rfl)
    simp only [transpose_inl, hgpHZ_apply_inl]
    by_cases h : j₁ = a
    · subst h; simp [hab]
    · simp [h]
  · have hab : a ≠ b := fun e => hq (by subst e; rfl)
    simp only [transpose_inr, hgpHZ_apply_inr]
    by_cases h : i₂ = b
    · subst h; simp [Ne.symm hab]
    · simp [h]

variable [LinearOrder r] [LinearOrder n]

/-- **The symmetric hypergraph product code with the data of its fold gates** (arXiv:2407.18490,
Fig. `fig:Clifford_circuits`(a), (b)): `Z` checks `hgpHZ H H`, the fold `τ`, logical `Z̄`
representatives `zLog`, pivots `piv`; the chosen qubit of a pair `{(a, b), (b, a)}` is the one
with `a < b`; CZ-S applies `S` on the diagonal of the `n × n` sublattice and `S†` on the diagonal
of the `r × r` sublattice. -/
def hgpFoldCode (H : Matrix r n F2) {Lg : Type*} (zLog : Matrix Lg ((n × n) ⊕ (r × r)) F2)
    (piv : n × r → (n × n) ⊕ (r × r)) (hpiv : ∀ j, hgpHZ H H j (piv j) = 1) :
    AFT.FoldCode ((n × n) ⊕ (r × r)) (n × r) Lg where
  H := hgpHZ H H
  σ := transpose r n
  hσ := transpose_transpose
  zLog := zLog
  piv := piv
  hpiv := hpiv
  lo := Sum.elim (fun p => decide (p.1 < p.2)) (fun p => decide (p.1 < p.2))
  hlo := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) h
    · have hab : a ≠ b := fun e => h (by subst e; rfl)
      change decide (b < a) = !decide (a < b)
      rcases lt_or_gt_of_ne hab with h' | h'
      · simp [h', not_lt.2 h'.le]
      · simp [h', not_lt.2 h'.le]
    · have hab : a ≠ b := fun e => h (by subst e; rfl)
      change decide (b < a) = !decide (a < b)
      rcases lt_or_gt_of_ne hab with h' | h'
      · simp [h', not_lt.2 h'.le]
      · simp [h', not_lt.2 h'.le]
  sgn := Sum.elim (fun _ => true) (fun _ => false)

variable (H : Matrix r n F2) {Lg : Type*} (zLog : Matrix Lg ((n × n) ⊕ (r × r)) F2)
  (piv : n × r → (n × n) ⊕ (r × r)) (hpiv : ∀ j, hgpHZ H H j (piv j) = 1)

/-- **The sign condition of CZ-S holds on the symmetric hypergraph product code**
(arXiv:2407.18490, Fig. `fig:Clifford_circuits`(b)): every check meets the two diagonal
sublattices in the same value `H i j`, so `S` on one and `S†` on the other give
`i ^ (H i j + 3 H i j) = 1`, and no check contains a pair `{q, τ q}`. -/
theorem hgpFoldCode_signOK : (hgpFoldCode H zLog piv hpiv).SignOK := by
  intro j
  have hfix : (hgpFoldCode H zLog piv hpiv).fixedPts =
      univ.filter fun q => transpose r n q = q := rfl
  have hneg : ∑ q ∈ (hgpFoldCode H zLog piv hpiv).fixedNeg,
      (((hgpFoldCode H zLog piv hpiv).H j q).val : ZMod 4) =
      ∑ c, ((hgpHZ H H j (Sum.inr (c, c))).val : ZMod 4) := by
    have : (hgpFoldCode H zLog piv hpiv).fixedNeg =
        (univ.filter fun q => transpose r n q = q).filter
          fun q => Sum.elim (fun _ => true) (fun _ => false) q = false := by
      rw [Finset.filter_filter]; rfl
    rw [this, Finset.sum_filter, sum_fixed_transpose]
    simp [hgpFoldCode]
  have hpair : ∑ q ∈ (hgpFoldCode H zLog piv hpiv).reps,
      F2.toPhase ((hgpFoldCode H zLog piv hpiv).H j q *
        (hgpFoldCode H zLog piv hpiv).H j ((hgpFoldCode H zLog piv hpiv).σ q)) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [show (hgpFoldCode H zLog piv hpiv).H j q *
        (hgpFoldCode H zLog piv hpiv).H j ((hgpFoldCode H zLog piv hpiv).σ q) = 0
      from hgpHZ_mul_transpose H j q ((AFT.FoldCode.mem_reps _).1 hq).1, map_zero]
  rw [hpair, hneg, hfix, sum_fixed_transpose]
  change ∑ a, ((hgpHZ H H j (Sum.inl (a, a))).val : ZMod 4) +
    ∑ c, ((hgpHZ H H j (Sum.inr (c, c))).val : ZMod 4) +
    2 * ∑ c, ((hgpHZ H H j (Sum.inr (c, c))).val : ZMod 4) + 0 = 0
  rw [sum_val_inl_diag, sum_val_inr_diag]
  generalize ((H j.2 j.1).val : ZMod 4) = t
  ring_nf
  rw [show (4 : ZMod 4) = 0 from rfl, mul_zero]

variable [Fintype Lg] [DecidableEq Lg] {B : ℕ} (ls : List (AFT.JLayer B)) (pb xb : Fin B → Bool)

omit [Fintype Lg] [DecidableEq Lg] in
/-- The joint circuit of any layers on `hgpFoldCode` is fold-symmetric CSS.
(arXiv:2407.18490, Fig. `fig:Clifford_circuits`(a), (b)) -/
theorem hgpFoldCode_isCSS : ((hgpFoldCode H zLog piv hpiv).circuit ls pb xb).IsCSS :=
  fun j j' => hgpHZ_isFoldCSS H j j'

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- **H-SWAP, CZ-S and transversal `CNOT` preserve the stabilizer group with signs**
(arXiv:2407.18490, Fig. `fig:Clifford_circuits`(a), (b), Table `tab:HGP_gadgets`): on `B` blocks
of the symmetric hypergraph product code, every layer of a circuit of transversal `CNOT`s,
H-SWAPs and CZ-Ss (with `S` and `S†` on the two diagonal sublattices) carries every product of
checks to a product of checks with sign `+1`. -/
theorem hgpFoldCode_hstab :
    ∀ t K, ∃ K', CliffordCircuit.apply (((hgpFoldCode H zLog piv hpiv).circuit ls pb xb).gates t)
      (((hgpFoldCode H zLog piv hpiv).circuit ls pb xb).checkOp K) =
        ((hgpFoldCode H zLog piv hpiv).circuit ls pb xb).checkOp K' :=
  AFT.FoldCode.circuit_hstab (hgpFoldCode_isCSS H zLog piv hpiv ls pb xb)
    (hgpFoldCode_signOK H zLog piv hpiv)

/-- **The detectors of a circuit of fold gadgets on symmetric hypergraph product codes are
deterministic** (arXiv:2407.18490, Fig. `fig:Clifford_circuits`(a), (b); the frame of Zhou et
al., arXiv:2406.17653v2, SI §B): no sign hypothesis remains. -/
theorem hgpFoldCode_detOK : ((hgpFoldCode H zLog piv hpiv).circuit ls pb xb).DetOK :=
  AFT.FoldCode.circuit_detOK (hgpFoldCode_isCSS H zLog piv hpiv ls pb xb)
    (hgpFoldCode_signOK H zLog piv hpiv)

end HGPFold
