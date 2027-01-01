/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit
import FTQCLean.FT.Surface.LatticeSurgery.Multi

/-!
# Multi-patch lattice surgery for any number of patches, branch by branch

Litinski (arXiv:1808.02892, §2, Fig. 5 and App. A) measures a product `P̄₁ ⋯ P̄_N` of logical
Pauli operators of `N` patches by growing an ancilla region that touches every patch, measuring
the new checks, and reading the ancilla out. This file proves the Hilbert-space statement of that
step for any number of patches, on the full state, outcome by outcome.

* `ancillaMerge_split`: the generic statement. New checks `X(h_j) ⊗ X(k_j)` on a data register
  and an ancilla register in `|0⟩`, whose ancilla parts have only the relations `κ = 0` and
  `κ = 1`. Measuring them with outcomes `t` and then the ancilla in the `Z` basis with outcome
  `x` is, up to the scalar `2^{1-r} (-1)^{κx·t}`, the projector of `X(∑_j h_j)` with outcome
  `∑_j t_j` followed by the Pauli frame `X(∑_j κx_j h_j)`, where `κx` solves
  `∑_j κx_j k_j = x`; the ancilla is left in `|x⟩`.
* `stripMerge_split`: the instance of a strip of `n` ancilla qubits joining `n + 1` patches,
  with frame given by the prefix sums of `x`.
* `ancillaMerge_split_Z`, `stripMerge_split_Z`: the Hadamard duals, measuring `Z̄ ⋯ Z̄` through an
  ancilla in `|+⟩` read in the `X` basis.

The data checks of the patches themselves are not part of these statements: the data register is
arbitrary and the patch logical operators enter only through their supports. What remains at the
concrete sizes of `LatticeSurgeryMultiProtocol` is the combinatorial certificate that a planar
layout of the patches realizes such a strip with commuting checks; that certificate is still
decided only for the sizes recorded there.
-/

open Finset Matrix

namespace LatticeSurgery

open CSSCode AncillaMeas

section Generic

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The ancilla outcomes compatible with the readout `x`: if the ancilla parts `k_j` of the
checks have only the trivial relations `κ = 0` and `κ = 1`, and `κx` is one solution of
`∑_j κ_j k_j = x`, then summing over the solutions is summing over `κx` and `κx + 1`. -/
theorem sum_ite_ancilla_eq {r : ℕ} (hr : 0 < r) (k : Fin r → α → F2) (x : α → F2)
    (κx : Fin r → F2) (hκx : ∑ j, κx j • k j = x)
    (hker : ∀ κ : Fin r → F2, ∑ j, κ j • k j = 0 → κ = 0 ∨ κ = fun _ => 1)
    (hone : ∑ j, k j = 0) (F : (Fin r → F2) → ℂ) :
    ∑ κ : Fin r → F2, (if ∑ j, κ j • k j = x then F κ else 0) =
      ∑ κ₀ : F2, F (κx + fun _ => κ₀) := by
  rw [← Finset.sum_filter]
  have hinj : Function.Injective fun κ₀ : F2 => κx + fun _ : Fin r => κ₀ := by
    intro a b e
    have := congrFun e ⟨0, hr⟩
    simpa using this
  have hlin : ∀ κ κ' : Fin r → F2, ∑ j, (κ + κ') j • k j = ∑ j, κ j • k j + ∑ j, κ' j • k j :=
    fun κ κ' => by simp [add_smul, Finset.sum_add_distrib]
  have himg : Finset.univ.filter (fun κ : Fin r → F2 => ∑ j, κ j • k j = x) =
      Finset.univ.image fun κ₀ : F2 => κx + fun _ : Fin r => κ₀ := by
    ext κ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have h0 : ∑ j, (κ + κx) j • k j = 0 := by rw [hlin, h, hκx, F2.vec_add_self]
      rcases hker _ h0 with h1 | h1
      · refine ⟨0, ?_⟩
        funext j
        have := congrFun h1 j
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        rw [add_zero]
        exact (CharTwo.add_eq_zero.mp this).symm
      · refine ⟨1, ?_⟩
        funext j
        have := congrFun h1 j
        simp only [Pi.add_apply] at this ⊢
        rw [← this]
        ring_nf
        rw [show (2 : F2) = 0 from rfl]
        ring
    · rintro ⟨κ₀, rfl⟩
      rw [hlin, hκx]
      rcases F2.eq_zero_or_eq_one κ₀ with rfl | rfl
      · simp
      · simpa using hone
  rw [himg, Finset.sum_image fun a _ b _ e => hinj e]

/-- **Measuring `X`-type checks through an ancilla register, then the ancilla.** Let the new
checks be `X(h_j) ⊗ X(k_j)` on a data register and an ancilla register prepared in `|0⟩`, with
ancilla parts that have only the relations `κ = 0` and `κ = 1` (`hker`, `hone`: every ancilla
qubit occurs an even number of times, and no other combination clears the ancilla). Measure the
checks with outcomes `t`, then the ancilla in the `Z` basis with outcome `x`, and let `κx` solve
`∑_j κx_j k_j = x`. The result is
`2^{1-r} (-1)^{κx·t} (X(∑_j κx_j h_j) Π^{X(∑_j h_j)}_{∑ t} φ) ⊗ |x⟩`: the measurement of the
product `X(∑_j h_j)` with outcome the parity of `t`, followed by the Pauli frame
`X(∑_j κx_j h_j)` computed from the ancilla outcome (Litinski, arXiv:1808.02892, §2, Fig. 5 and
App. A; Horsman et al., arXiv:1111.4022, §3). -/
theorem ancillaMerge_split {r : ℕ} (hr : 0 < r) (h : Fin r → ι → F2) (k : Fin r → α → F2)
    (hker : ∀ κ : Fin r → F2, ∑ j, κ j • k j = 0 → κ = 0 ∨ κ = fun _ => 1)
    (hone : ∑ j, k j = 0) (t : Fin r → F2) (x : α → F2) (κx : Fin r → F2)
    (hκx : ∑ j, κx j • k j = x) (φ : (ι → F2) → ℂ) :
    seamProj Sum.inr x *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofX (Sum.elim (h j) (k j))) t *ᵥ
          tensorSum φ (ancKet 0)) =
      ((1 / 2 : ℂ) ^ r * 2 * (-1 : ℂ) ^ (∑ j, κx j * t j).val) •
        tensorSum (Pauli.toMatrix (Pauli.ofX (∑ j, κx j • h j)) *ᵥ
          (Pauli.measProj (Pauli.ofX (∑ j, h j)) (∑ j, t j) *ᵥ φ)) (ancKet x) := by
  funext y
  rw [seamProj_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y ∘ Sum.inr = x
  swap
  · simp [hy, tensorSum, ancKet]
  simp only [hy, ite_true, tensorSum, ancKet, mul_one]
  rw [synProj_ofX_mulVec_apply]
  have hcomp : ∀ κ : Fin r → F2, (y + ∑ j, κ j • Sum.elim (h j) (k j)) ∘ Sum.inr =
      x + ∑ j, κ j • k j := by
    intro κ
    funext a
    simp [← hy, Finset.sum_apply]
  have hcompl : ∀ κ : Fin r → F2, (y + ∑ j, κ j • Sum.elim (h j) (k j)) ∘ Sum.inl =
      y ∘ Sum.inl + ∑ j, κ j • h j := by
    intro κ
    funext i
    simp [Finset.sum_apply]
  have hiff : ∀ κ : Fin r → F2, (x + ∑ j, κ j • k j = 0 ↔ ∑ j, κ j • k j = x) := by
    intro κ
    constructor
    · intro e; funext a; exact (CharTwo.add_eq_zero.mp (congrFun e a)).symm
    · intro e; rw [e, F2.vec_add_self]
  simp only [tensorSum, ancKet, hcomp, hcompl, hiff, mul_ite, mul_one, mul_zero]
  rw [sum_ite_ancilla_eq hr k x κx hκx hker hone, Pauli.toMatrix_ofX_mulVec_apply,
    measProj_ofX_mulVec_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ₀ _ => ?_
  have hsign : ∑ j, (κx + fun _ : Fin r => κ₀) j * t j = ∑ j, κx j * t j + κ₀ * ∑ j, t j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
  have harg : y ∘ Sum.inl + ∑ j, (κx + fun _ : Fin r => κ₀) j • h j =
      y ∘ Sum.inl + ∑ j, κx j • h j + κ₀ • ∑ j, h j := by
    simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, add_assoc]
  rw [hsign, harg, F2.neg_one_pow_val_add]
  ring

end Generic

/-! ### The strip of ancilla qubits -/

section Strip

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ancilla part of a combination of the strip checks: `κ_a + κ_{a+1}` on strip qubit `a`
(Litinski, arXiv:1808.02892, Fig. 5). -/
theorem sum_smul_stripAnc_apply (n : ℕ) (κ : Fin (n + 1) → F2) (a : Fin n) :
    (∑ j, κ j • stripAnc n j) a = κ a.castSucc + κ a.succ := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stripAnc, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single a.succ, Finset.sum_eq_single a.castSucc]
  · simp [add_comm]
  · intro j _ hj
    split_ifs with e
    · exact absurd (Fin.ext (by simp [← e])) hj
    · rfl
  · simp
  · intro j _ hj
    split_ifs with e
    · exact absurd (Fin.ext (by simp [← e])) hj
    · rfl
  · simp

/-- The only relations among the ancilla parts of the strip checks are `κ = 0` and `κ = 1`. -/
theorem stripAnc_ker (n : ℕ) (κ : Fin (n + 1) → F2) (h0 : ∑ j, κ j • stripAnc n j = 0) :
    κ = 0 ∨ κ = fun _ => 1 := by
  have hstep : ∀ a : Fin n, κ a.castSucc = κ a.succ := fun a => by
    have := congrFun h0 a
    rw [sum_smul_stripAnc_apply, Pi.zero_apply] at this
    exact CharTwo.add_eq_zero.mp this
  have hconst : ∀ c : Fin (n + 1), κ c = κ 0 := by
    intro c
    induction c using Fin.induction with
    | zero => rfl
    | succ j ih => rw [← hstep j, ih]
  rcases F2.eq_zero_or_eq_one (κ 0) with h | h
  · left; funext c; rw [hconst c, h]; rfl
  · right; funext c; rw [hconst c, h]

/-- The prefix sums of the ancilla outcomes solve `∑_j κ_j k_j = x` for the strip. -/
theorem sum_seamPrefix_smul_stripAnc (n : ℕ) (x : Fin n → F2) :
    ∑ j, seamPrefix n x j • stripAnc n j = x := by
  funext a
  rw [sum_smul_stripAnc_apply, seamPrefix_castSucc_add_succ]

/-- The ancilla parts of the strip checks sum to zero. -/
theorem sum_stripAnc_eq_zero (n : ℕ) : ∑ j, stripAnc n j = 0 := by
  funext a
  rw [Finset.sum_apply]
  exact sum_stripAnc n a

/-- **Multi-patch `X̄ ⋯ X̄` measurement along a strip, branch by branch, for any number of
patches.** Let `n + 1` patches have `X`-type logical operators `X̄_j = X(z_j)` on the data
register, joined by a strip of `n` ancilla qubits in `|0⟩`; the `j`-th new check is `X̄_j` times
`X` on the strip qubits `j - 1` and `j`. Measuring the checks with outcomes `t` and then the strip
in the `Z` basis with outcome `x` gives
`2^{-n} (-1)^{∑_j P_x(j) t_j} (X(∑_j P_x(j) z_j) Π^{X̄₀⋯X̄_n}_{∑ t} φ) ⊗ |x⟩`, with `P_x(j)` the
prefix sums of `x`: the measurement of `X̄₀ ⋯ X̄_n` with outcome the parity of `t`, followed by
the Pauli frame `∏_j X̄_j^{P_x(j)}` (Litinski, arXiv:1808.02892, §2, Fig. 5 and App. A). -/
theorem stripMerge_split (n : ℕ) (z : Fin (n + 1) → ι → F2) (t : Fin (n + 1) → F2)
    (x : Fin n → F2) (φ : (ι → F2) → ℂ) :
    seamProj Sum.inr x *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofX (Sum.elim (z j) (stripAnc n j))) t *ᵥ
          tensorSum φ (ancKet 0)) =
      ((1 / 2 : ℂ) ^ (n + 1) * 2 * (-1 : ℂ) ^ (∑ j, seamPrefix n x j * t j).val) •
        tensorSum (Pauli.toMatrix (Pauli.ofX (∑ j, seamPrefix n x j • z j)) *ᵥ
          (Pauli.measProj (Pauli.ofX (∑ j, z j)) (∑ j, t j) *ᵥ φ)) (ancKet x) :=
  ancillaMerge_split (Nat.succ_pos n) z (stripAnc n) (stripAnc_ker n) (sum_stripAnc_eq_zero n)
    t x _ (sum_seamPrefix_smul_stripAnc n x) φ

end Strip

/-! ### Hadamard duality: `Z`-type checks, ancilla in `|+⟩`, ancilla read in the `X` basis -/

section Hadamard

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The transversal Hadamard gate on a joint register acts factorwise on product states
(Nielsen--Chuang §4.5: `H^{⊗(n+m)} = H^{⊗n} ⊗ H^{⊗m}`). -/
theorem transversalH_mulVec_joint (ψ : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    Clifford.transversalH (ι ⊕ α) *ᵥ tensorSum ψ φ =
      tensorSum (Clifford.transversalH ι *ᵥ ψ) (Clifford.transversalH α *ᵥ φ) := by
  ext t
  simp only [Matrix.mulVec, dotProduct, Clifford.transversalH, Matrix.piKron_apply, tensorSum]
  have hL : (∑ s : ι ⊕ α → F2, (∏ i, Qubit.hadamard (t i) (s i)) *
      (ψ (s ∘ Sum.inl) * φ (s ∘ Sum.inr))) =
      ∑ p : (ι → F2) × (α → F2),
        ((∏ i, Qubit.hadamard (t (Sum.inl i)) (p.1 i)) * ψ p.1) *
          ((∏ a, Qubit.hadamard (t (Sum.inr a)) (p.2 a)) * φ p.2) := by
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι α F2) _ _ fun s => ?_
    have e₁ : (Equiv.sumArrowEquivProdArrow ι α F2 s).1 = s ∘ Sum.inl :=
      funext (Equiv.sumArrowEquivProdArrow_apply_fst s)
    have e₂ : (Equiv.sumArrowEquivProdArrow ι α F2 s).2 = s ∘ Sum.inr :=
      funext (Equiv.sumArrowEquivProdArrow_apply_snd s)
    rw [Fintype.prod_sum_type, e₁, e₂]
    simp only [Function.comp_apply]
    ring
  rw [hL, Fintype.sum_prod_type, Finset.sum_mul_sum]
  rfl

/-- `H^{⊗n} X(v) = Z(v) H^{⊗n}` (Gottesman, arXiv:quant-ph/9705052, Table 5.1). -/
theorem transversalH_mul_ofX (v : ι → F2) :
    Clifford.transversalH ι * Pauli.toMatrix (Pauli.ofX v) =
      Pauli.toMatrix (Pauli.ofZ v) * Clifford.transversalH ι := by
  rw [Clifford.transversalH_mul_toMatrix, PauliAut.transversalH_ofX]

/-- `Π^{Z(v)}_t H^{⊗n} = H^{⊗n} Π^{X(v)}_t`: conjugating a Pauli measurement by a Clifford
gate (Gottesman, arXiv:quant-ph/9705052, §5.2). -/
theorem measProj_ofZ_mul_transversalH (v : ι → F2) (t : F2) :
    Pauli.measProj (Pauli.ofZ v) t * Clifford.transversalH ι =
      Clifford.transversalH ι * Pauli.measProj (Pauli.ofX v) t := by
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · simp only [Pauli.measProj, Pauli.signed_zero, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, transversalH_mul_ofX]
  · simp only [Pauli.measProj, Pauli.signed_one, Pauli.toMatrix_neg, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, transversalH_mul_ofX]

/-- The syndrome projectors of `Z`-type checks are the Hadamard conjugates of those of the
`X`-type checks with the same supports. -/
theorem synProj_ofZ_mul_transversalH {r : ℕ} (c : Fin r → ι → F2) (t : Fin r → F2) :
    AncillaMeas.synProj (fun j => Pauli.ofZ (c j)) t * Clifford.transversalH ι =
      Clifford.transversalH ι * AncillaMeas.synProj (fun j => Pauli.ofX (c j)) t := by
  induction r with
  | zero => simp [AncillaMeas.synProj]
  | succ r ih =>
    have hZ : AncillaMeas.synProj (fun j => Pauli.ofZ (c j)) t =
        Pauli.measProj (Pauli.ofZ (c 0)) (t 0) *
          AncillaMeas.synProj (fun j => Pauli.ofZ (c j.succ)) (fun j => t j.succ) := by
      simp [AncillaMeas.synProj, List.ofFn_succ]
    have hX : AncillaMeas.synProj (fun j => Pauli.ofX (c j)) t =
        Pauli.measProj (Pauli.ofX (c 0)) (t 0) *
          AncillaMeas.synProj (fun j => Pauli.ofX (c j.succ)) (fun j => t j.succ) := by
      simp [AncillaMeas.synProj, List.ofFn_succ]
    rw [hZ, hX, Matrix.mul_assoc, ih (fun j => c j.succ) (fun j => t j.succ),
      ← Matrix.mul_assoc, measProj_ofZ_mul_transversalH, Matrix.mul_assoc]

/-- **Measuring `Z`-type checks through an ancilla register in `|+⟩`, then the ancilla in the
`X` basis** (Litinski, arXiv:1808.02892, §2, Fig. 5 and App. A: the `Z̄ ⋯ Z̄` measurement). The
Hadamard dual of `ancillaMerge_split`: with the ancilla prepared in `H|0⟩ = |+⟩^{⊗α}`, the new
checks `Z(h_j) ⊗ Z(k_j)` measured with outcomes `t`, and the ancilla read in the `X` basis
(`H P_x H†`) with outcome `x`, the result is
`2^{1-r} (-1)^{κx·t} (Z(∑_j κx_j h_j) Π^{Z(∑_j h_j)}_{∑ t} ψ) ⊗ H|x⟩`. -/
theorem ancillaMerge_split_Z {r : ℕ} (hr : 0 < r) (h : Fin r → ι → F2) (k : Fin r → α → F2)
    (hker : ∀ κ : Fin r → F2, ∑ j, κ j • k j = 0 → κ = 0 ∨ κ = fun _ => 1)
    (hone : ∑ j, k j = 0) (t : Fin r → F2) (x : α → F2) (κx : Fin r → F2)
    (hκx : ∑ j, κx j • k j = x) (ψ : (ι → F2) → ℂ) :
    (Clifford.transversalH (ι ⊕ α) * seamProj Sum.inr x *
        (Clifford.transversalH (ι ⊕ α))ᴴ) *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofZ (Sum.elim (h j) (k j))) t *ᵥ
          tensorSum ψ (Clifford.transversalH α *ᵥ ancKet 0)) =
      ((1 / 2 : ℂ) ^ r * 2 * (-1 : ℂ) ^ (∑ j, κx j * t j).val) •
        tensorSum (Pauli.toMatrix (Pauli.ofZ (∑ j, κx j • h j)) *ᵥ
          (Pauli.measProj (Pauli.ofZ (∑ j, h j)) (∑ j, t j) *ᵥ ψ))
          (Clifford.transversalH α *ᵥ ancKet x) := by
  have hUι := Clifford.transversalH_mem_unitaryGroup (ι := ι)
  have hUt := Clifford.transversalH_mem_unitaryGroup (ι := ι ⊕ α)
  have hι : Clifford.transversalH ι * (Clifford.transversalH ι)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff).1 hUι
  have ht : (Clifford.transversalH (ι ⊕ α))ᴴ * Clifford.transversalH (ι ⊕ α) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff').1 hUt
  have hψ : tensorSum ψ (Clifford.transversalH α *ᵥ ancKet 0) =
      Clifford.transversalH (ι ⊕ α) *ᵥ tensorSum ((Clifford.transversalH ι)ᴴ *ᵥ ψ) (ancKet 0) := by
    rw [transversalH_mulVec_joint, Matrix.mulVec_mulVec, hι, Matrix.one_mulVec]
  have key : AncillaMeas.synProj (fun j => Pauli.ofZ (Sum.elim (h j) (k j))) t *ᵥ
      (Clifford.transversalH (ι ⊕ α) *ᵥ tensorSum ((Clifford.transversalH ι)ᴴ *ᵥ ψ) (ancKet 0)) =
      Clifford.transversalH (ι ⊕ α) *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofX (Sum.elim (h j) (k j))) t *ᵥ
          tensorSum ((Clifford.transversalH ι)ᴴ *ᵥ ψ) (ancKet 0)) := by
    rw [Matrix.mulVec_mulVec, synProj_ofZ_mul_transversalH (fun j => Sum.elim (h j) (k j)),
      ← Matrix.mulVec_mulVec]
  have hP : (Clifford.transversalH (ι ⊕ α) * seamProj Sum.inr x *
      (Clifford.transversalH (ι ⊕ α))ᴴ) * Clifford.transversalH (ι ⊕ α) =
      Clifford.transversalH (ι ⊕ α) * seamProj Sum.inr x := by
    rw [Matrix.mul_assoc, ht, Matrix.mul_one]
  have hfr : Pauli.toMatrix (Pauli.ofZ (∑ j, κx j • h j)) *ᵥ
      (Pauli.measProj (Pauli.ofZ (∑ j, h j)) (∑ j, t j) *ᵥ ψ) =
      Clifford.transversalH ι *ᵥ (Pauli.toMatrix (Pauli.ofX (∑ j, κx j • h j)) *ᵥ
        (Pauli.measProj (Pauli.ofX (∑ j, h j)) (∑ j, t j) *ᵥ
          ((Clifford.transversalH ι)ᴴ *ᵥ ψ))) := by
    have hm : Clifford.transversalH ι * (Pauli.toMatrix (Pauli.ofX (∑ j, κx j • h j)) *
        (Pauli.measProj (Pauli.ofX (∑ j, h j)) (∑ j, t j) * (Clifford.transversalH ι)ᴴ)) =
        Pauli.toMatrix (Pauli.ofZ (∑ j, κx j • h j)) *
          Pauli.measProj (Pauli.ofZ (∑ j, h j)) (∑ j, t j) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transversalH_mul_ofX,
        Matrix.mul_assoc (Pauli.toMatrix _) (Clifford.transversalH ι),
        ← measProj_ofZ_mul_transversalH, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ (Clifford.transversalH ι), hι, Matrix.mul_one]
    simp only [Matrix.mulVec_mulVec, hm]
  rw [hψ, key, Matrix.mulVec_mulVec (M := Clifford.transversalH (ι ⊕ α) * seamProj Sum.inr x *
      (Clifford.transversalH (ι ⊕ α))ᴴ), hP,
    ← Matrix.mulVec_mulVec, ancillaMerge_split hr h k hker hone t x κx hκx, Matrix.mulVec_smul,
    transversalH_mulVec_joint, hfr]

/-- **Multi-patch `Z̄ ⋯ Z̄` measurement along a strip, branch by branch, for any number of
patches** (Litinski, arXiv:1808.02892, §2, Fig. 5 and App. A). The Hadamard dual of
`stripMerge_split`: patches with `Z`-type logical operators `Z̄_j = Z(z_j)`, a strip of `n`
ancilla qubits in `|+⟩`, the new checks `Z̄_j ⊗ Z_{j-1} Z_j` on the strip, the strip read in the
`X` basis with outcome `x`. The result is the measurement of `Z̄₀ ⋯ Z̄_n` with outcome the parity
of `t`, followed by the Pauli frame `∏_j Z̄_j^{P_x(j)}`, with the strip left in `H|x⟩`. -/
theorem stripMerge_split_Z (n : ℕ) (z : Fin (n + 1) → ι → F2) (t : Fin (n + 1) → F2)
    (x : Fin n → F2) (ψ : (ι → F2) → ℂ) :
    (Clifford.transversalH (ι ⊕ Fin n) * seamProj Sum.inr x *
        (Clifford.transversalH (ι ⊕ Fin n))ᴴ) *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofZ (Sum.elim (z j) (stripAnc n j))) t *ᵥ
          tensorSum ψ (Clifford.transversalH (Fin n) *ᵥ ancKet 0)) =
      ((1 / 2 : ℂ) ^ (n + 1) * 2 * (-1 : ℂ) ^ (∑ j, seamPrefix n x j * t j).val) •
        tensorSum (Pauli.toMatrix (Pauli.ofZ (∑ j, seamPrefix n x j • z j)) *ᵥ
          (Pauli.measProj (Pauli.ofZ (∑ j, z j)) (∑ j, t j) *ᵥ ψ))
          (Clifford.transversalH (Fin n) *ᵥ ancKet x) :=
  ancillaMerge_split_Z (Nat.succ_pos n) z (stripAnc n) (stripAnc_ker n) (sum_stripAnc_eq_zero n)
    t x _ (sum_seamPrefix_smul_stripAnc n x) ψ

end Hadamard

end LatticeSurgery
