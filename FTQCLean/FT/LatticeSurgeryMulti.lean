/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryMergeIsometry
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# Multi-patch lattice surgery: Pauli product measurements through an ancilla region

Litinski measures a Pauli product `P₁ ⊗ ⋯ ⊗ P_k` of several patches in one step: an ancilla
region adjacent to the boundaries of the patches is initialized, the merged code is measured,
and the product of the outcomes of the new checks is the outcome of the logical measurement.
Horsman et al. do the same for two patches (`LatticeSurgery.xxMerge_eq_encode`).

This file proves the statement behind both, for any number of new checks:

* **Parity of outcomes.** For any Pauli operators `c₁, …, c_r`, the sum of the branch
  projectors `Π_s = Π_{c₁}^{(s₁)} ⋯ Π_{c_r}^{(s_r)}` over the outcome vectors `s` of parity `b`
  is the projector `Π_{c₁ ⋯ c_r}^{(b)}` of the product (`LatticeSurgery.sum_synProj_eq_measProj`).
  So the parity of the outcomes of the new checks has the distribution of a measurement of their
  product, and the branches of one parity, summed, give the state after that measurement.
* **Merge through an ancilla region.** If the product of the new checks on the data register
  `ι` and the ancilla register `α` is a Pauli operator `P` on the data register alone, then on
  `|ψ⟩ ⊗ |φ⟩` (any ancilla state, such as `|+⟩^{⊗α}`) the branches of parity `b` sum to
  `(Π_P^{(b)} |ψ⟩) ⊗ |φ⟩`, and their probabilities sum to `‖Π_P^{(b)} ψ‖² ‖φ‖²`
  (`LatticeSurgery.sum_synProj_mulVec_joint`, `LatticeSurgery.sum_prob_synProj_joint`): the
  merge measures `P` on the data.
* **`Z`-type seams.** For checks `Z(h_j)` in which every ancilla qubit occurs an even number of
  times, the product is `Z(Σ_j h_j)` on the data (`LatticeSurgery.zMerge_mulVec_joint`). For
  `n + 1` patches with logical operators `Z̄_j = Z(z_j)` along an ancilla strip of `n` qubits,
  where the `j`-th check is `Z̄_j` times `Z` on the strip qubits `j - 1` and `j`, the merge
  measures `Z̄₀ Z̄₁ ⋯ Z̄_n` (`LatticeSurgery.stripMerge_mulVec_joint`).

Sources: D. Litinski, *A Game of Surface Codes: large-scale quantum computing with lattice
surgery*, Quantum 3, 128 (2019), arXiv:1808.02892, §2 (Fig. 5, Pauli product measurements by
multi-patch lattice surgery) and Appendix A; C. Horsman, A. G. Fowler, S. Devitt, R. Van Meter,
*Surface code quantum computing by lattice surgery*, New J. Phys. 14 (2012) 123011,
arXiv:1111.4022, §3 (the product of the seam checks is the joint logical operator).

## Scope

**Scope restriction (merge at the level of checks):** the new checks and the logical operators
are arbitrary Pauli operators on a data register and an ancilla register; the planar geometry of
the patches, the split that follows the merge, and the Pauli frame it leaves are not composed
with these statements.
-/

open Matrix Pauli

namespace LatticeSurgery

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The parity of the outcomes of several measurements -/

/-- For any two Pauli operators, `Π_A^{(0)} Π_B^{(b)} + Π_A^{(1)} Π_B^{(b+1)} = Π_{AB}^{(b)}`
(Litinski, arXiv:1808.02892, §2: the outcome of a product measurement is the product of the
outcomes). -/
theorem measProj_zero_mul_add_measProj_one_mul (A B : Pauli ι) (b : F2) :
    measProj A 0 * measProj B b + measProj A 1 * measProj B (b + 1) = measProj (A * B) b := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [measProj, signed_zero, zero_add, signed_one, toMatrix_neg, map_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, ← smul_add]
    rw [show (1 / 2 : ℂ) * (1 / 2) = (1 / 2) * (1 / 2) from rfl]
    module
  · simp only [measProj, signed_zero, signed_one, show (1 : F2) + 1 = 0 by decide, toMatrix_neg,
      map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, ← smul_add]
    module

/-- **The parity of several outcomes is the outcome of the product** (Litinski,
arXiv:1808.02892, §2, Fig. 5; Horsman et al., arXiv:1111.4022, §3). For any Pauli operators
`M₀, …, M_{r-1}`, the branch projectors `Π_s = Π_{M₀}^{(s₀)} ⋯ Π_{M_{r-1}}^{(s_{r-1})}` of the
outcome vectors `s` with `Σ_j s_j = b` sum to the projector `Π_P^{(b)}` of the product
`P = M₀ ⋯ M_{r-1}`. -/
theorem sum_synProj_eq_measProj {r : ℕ} (M : Fin r → Pauli ι) (b : F2) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin r → F2 => ∑ j, s j = b), AncillaMeas.synProj M s =
      measProj (List.ofFn M).prod b := by
  induction r generalizing b with
  | zero =>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · have : Finset.univ.filter (fun s : Fin 0 → F2 => ∑ j, s j = 0) = Finset.univ := by
        ext s; simp
      rw [this, Finset.univ_unique, Finset.sum_singleton]
      simp only [AncillaMeas.synProj, List.ofFn_zero, List.prod_nil, measProj, signed_zero,
        map_one]
      rw [← two_smul ℂ (1 : Matrix (ι → F2) (ι → F2) ℂ), smul_smul]
      norm_num
    · have : Finset.univ.filter (fun s : Fin 0 → F2 => ∑ j, s j = 1) = ∅ := by
        ext s; simp
      rw [this, Finset.sum_empty]
      simp [measProj, toMatrix_neg]
  | succ r ih =>
    rw [Finset.sum_filter]
    rw [← (Fin.consEquiv fun _ : Fin (r + 1) => F2).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ a : F2, ∑ t : Fin r → F2,
        (if ∑ j, (Fin.consEquiv (fun _ : Fin (r + 1) => F2) (a, t)) j = b then
          AncillaMeas.synProj M (Fin.consEquiv (fun _ : Fin (r + 1) => F2) (a, t)) else 0) =
        measProj (M 0) a * measProj (List.ofFn fun j : Fin r => M j.succ).prod (b + a) := by
      intro a
      rw [← ih (fun j => M j.succ) (b + a), Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsum : ∑ j, (Fin.consEquiv (fun _ : Fin (r + 1) => F2) (a, t)) j = a + ∑ j, t j := by
        simp [Fin.consEquiv, Fin.sum_univ_succ]
      have key : ∀ a x b : F2, a + x = b ↔ x = b + a := by decide
      simp only [hsum, key]
      split_ifs with h
      · simp [AncillaMeas.synProj, Fin.consEquiv, List.ofFn_succ]
      · simp
    rw [Fintype.sum_congr _ _ hstep, show (Finset.univ : Finset F2) = {0, 1} from rfl,
      Finset.sum_pair (by decide), add_zero, List.ofFn_succ, List.prod_cons]
    exact measProj_zero_mul_add_measProj_one_mul _ _ b

/-- The syndrome projectors of all outcome vectors sum to the identity. -/
theorem _root_.AncillaMeas.sum_synProj {r : ℕ} (M : Fin r → Pauli ι) :
    ∑ s, AncillaMeas.synProj M s = 1 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun s : Fin r → F2 => ∑ j, s j),
    show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [sum_synProj_eq_measProj]
  exact Pauli.measProj_zero_add_measProj_one _

/-! ### Merging through an ancilla region -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The measurement projector of a Pauli operator on the data register acts on the data factor of
a product state (Litinski, arXiv:1808.02892, §2). -/
theorem measProj_inl_mulVec_joint (P : Pauli ι) (b : F2) (ψ : (ι → F2) → ℂ)
    (φ : (α → F2) → ℂ) :
    measProj (GenPauli.inl P : Pauli (ι ⊕ α)) b *ᵥ AncillaMeas.joint ψ φ =
      AncillaMeas.joint (measProj P b *ᵥ ψ) φ := by
  have hs : signed b (GenPauli.inl P : Pauli (ι ⊕ α)) = GenPauli.inl (signed b P) := by
    ext1
    · rfl
    · rfl
    · change P.phase + (1 : Pauli α).phase + F2.toPhase b =
        P.phase + F2.toPhase b + (1 : Pauli α).phase
      ring
  rw [measProj, measProj, hs, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    AncillaMeas.toMatrix_inl_mulVec_joint, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, ← AncillaMeas.joint_add_left, ← AncillaMeas.joint_smul_left]

/-- **Merging through an ancilla region measures the product of the new checks** (Litinski,
arXiv:1808.02892, §2, Fig. 5, and Appendix A). Let the new checks `c₀, …, c_{r-1}` act on the
data register `ι` and the ancilla register `α`, and let their product be a Pauli operator `P` on
the data alone. On `|ψ⟩ ⊗ |φ⟩`, the branches `Π_s (|ψ⟩ ⊗ |φ⟩)` of the outcome vectors of parity
`b` sum to `(Π_P^{(b)} |ψ⟩) ⊗ |φ⟩`. -/
theorem sum_synProj_mulVec_joint {r : ℕ} (c : Fin r → Pauli (ι ⊕ α)) (P : Pauli ι)
    (hc : (List.ofFn c).prod = GenPauli.inl P) (b : F2) (ψ : (ι → F2) → ℂ)
    (φ : (α → F2) → ℂ) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin r → F2 => ∑ j, s j = b),
        AncillaMeas.synProj c s *ᵥ AncillaMeas.joint ψ φ =
      AncillaMeas.joint (measProj P b *ᵥ ψ) φ := by
  rw [← Matrix.sum_mulVec, sum_synProj_eq_measProj, hc, measProj_inl_mulVec_joint]

/-- The inner product of two product states is the product of the inner products. -/
theorem star_joint_dotProduct (ψ ψ' : (ι → F2) → ℂ) (φ φ' : (α → F2) → ℂ) :
    star (AncillaMeas.joint ψ φ) ⬝ᵥ AncillaMeas.joint ψ' φ' =
      (star ψ ⬝ᵥ ψ') * (star φ ⬝ᵥ φ') := by
  simp only [dotProduct, Finset.sum_mul_sum]
  rw [← (Equiv.sumArrowEquivProdArrow ι α F2).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h1 : (Equiv.sumArrowEquivProdArrow ι α F2).symm (x, y) ∘ Sum.inl = x := by
    funext i; simp
  have h2 : (Equiv.sumArrowEquivProdArrow ι α F2).symm (x, y) ∘ Sum.inr = y := by
    funext i; simp
  simp only [Pi.star_apply, AncillaMeas.joint, h1, h2, star_mul']
  ring

/-- **The outcome probabilities of the merge** (Litinski, arXiv:1808.02892, §2). Under the
hypotheses of `sum_synProj_mulVec_joint`, the Born weights `⟨Ψ, Π_s Ψ⟩` of the outcome vectors of
parity `b`, `Ψ = |ψ⟩ ⊗ |φ⟩`, sum to `⟨ψ, Π_P^{(b)} ψ⟩ ⟨φ, φ⟩`: the parity of the outcomes has the
distribution of the measurement of `P` on the data. -/
theorem sum_prob_synProj_joint {r : ℕ} (c : Fin r → Pauli (ι ⊕ α)) (P : Pauli ι)
    (hc : (List.ofFn c).prod = GenPauli.inl P) (b : F2) (ψ : (ι → F2) → ℂ)
    (φ : (α → F2) → ℂ) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin r → F2 => ∑ j, s j = b),
        star (AncillaMeas.joint ψ φ) ⬝ᵥ (AncillaMeas.synProj c s *ᵥ AncillaMeas.joint ψ φ) =
      (star ψ ⬝ᵥ (measProj P b *ᵥ ψ)) * (star φ ⬝ᵥ φ) := by
  rw [← dotProduct_sum, sum_synProj_mulVec_joint c P hc, star_joint_dotProduct]

/-! ### `Z`-type seams -/

/-- The product of the operators `Z(h_j)` is `Z(Σ_j h_j)`. -/
theorem list_prod_ofFn_ofZ {κ : Type*} [Fintype κ] {r : ℕ} (h : Fin r → κ → F2) :
    (List.ofFn fun j => (GenPauli.ofZ (h j) : Pauli κ)).prod = GenPauli.ofZ (∑ j, h j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun j => h j.succ, Fin.sum_univ_succ,
      GenPauli.ofZ_add]

omit [DecidableEq ι] [DecidableEq α] in
/-- `Z(h)` with `h` vanishing on the ancillas is `Z` of the data part on the data register. -/
theorem ofZ_sumElim_zero (z : ι → F2) :
    (GenPauli.ofZ (Sum.elim z 0) : Pauli (ι ⊕ α)) = GenPauli.inl (GenPauli.ofZ z) := by
  ext1
  · funext j; cases j <;> rfl
  · funext j; cases j <;> rfl
  · change (0 : ZMod 4) = 0 + (1 : Pauli α).phase
    simp

/-- **`Z`-type merge through an ancilla region** (Litinski, arXiv:1808.02892, §2 and
Appendix A; Horsman et al., arXiv:1111.4022, §3). Let the new checks be `Z(h_j)` on the data and
ancilla registers, and let every ancilla qubit occur in an even number of them
(`Σ_j h_j = 0` on the ancillas). Then on `|ψ⟩ ⊗ |φ⟩` the branches of the outcome vectors of
parity `b` sum to `(Π_{Z(z)}^{(b)} |ψ⟩) ⊗ |φ⟩`, `z` the data part of `Σ_j h_j`: the parity of the
outcomes is the outcome of the measurement of `Z(z)`. -/
theorem zMerge_mulVec_joint {r : ℕ} (h : Fin r → ι ⊕ α → F2)
    (hanc : ∀ a, ∑ j, h j (Sum.inr a) = 0) (b : F2) (ψ : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin r → F2 => ∑ j, s j = b),
        AncillaMeas.synProj (fun j => GenPauli.ofZ (h j)) s *ᵥ AncillaMeas.joint ψ φ =
      AncillaMeas.joint (measProj (GenPauli.ofZ fun i => ∑ j, h j (Sum.inl i)) b *ᵥ ψ) φ := by
  refine sum_synProj_mulVec_joint _ _ ?_ b ψ φ
  rw [list_prod_ofFn_ofZ, ← ofZ_sumElim_zero]
  congr 1
  funext x
  cases x with
  | inl i => simp
  | inr a => simpa using hanc a

/-- The ancilla part of the `j`-th check of a strip of `n` ancilla qubits along `n + 1` patches:
`Z` on the strip qubits `j - 1` and `j` (those that exist) (Litinski, arXiv:1808.02892, Fig. 5:
the ancilla region joining the patches). -/
def stripAnc (n : ℕ) (j : Fin (n + 1)) (a : Fin n) : F2 :=
  (if (a : ℕ) + 1 = j then 1 else 0) + if (a : ℕ) = j then 1 else 0

/-- Every strip qubit occurs in exactly two checks (`j = a` and `j = a + 1`). -/
theorem sum_stripAnc (n : ℕ) (a : Fin n) : ∑ j, stripAnc n j a = 0 := by
  simp only [stripAnc, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin (n + 1), (if (a : ℕ) + 1 = j then (1 : F2) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨(a : ℕ) + 1, by omega⟩]
    · simp
    · intro j _ hj
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hj
      · rfl
    · simp
  have h2 : ∑ j : Fin (n + 1), (if (a : ℕ) = j then (1 : F2) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨(a : ℕ), by omega⟩]
    · simp
    · intro j _ hj
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hj
      · rfl
    · simp
  rw [h1, h2]
  decide

/-- **Multi-patch `Z̄ ⋯ Z̄` measurement along an ancilla strip** (Litinski, arXiv:1808.02892,
§2, Fig. 5, Pauli product measurement of several patches in one step). Let `n + 1` patches have
`Z`-type logical operators `Z̄_j = Z(z_j)` on the data register, and join them by a strip of `n`
ancilla qubits, in any state `|φ⟩` (such as `|+⟩^{⊗ n}`); the `j`-th new check is `Z̄_j` times `Z`
on the strip qubits `j - 1` and `j`. Then on `|ψ⟩ ⊗ |φ⟩` the branches of the outcome vectors of
parity `b` sum to `(Π_P^{(b)} |ψ⟩) ⊗ |φ⟩`, where `P = Z̄₀ Z̄₁ ⋯ Z̄_n`: the product of the outcomes
of the new checks is the outcome of the measurement of `Z̄₀ ⋯ Z̄_n`. -/
theorem stripMerge_mulVec_joint {n : ℕ} (z : Fin (n + 1) → ι → F2) (b : F2)
    (ψ : (ι → F2) → ℂ) (φ : (Fin n → F2) → ℂ) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin (n + 1) → F2 => ∑ j, s j = b),
        AncillaMeas.synProj (fun j => GenPauli.ofZ (Sum.elim (z j) (stripAnc n j))) s *ᵥ
          AncillaMeas.joint ψ φ =
      AncillaMeas.joint
        (measProj (List.ofFn fun j => (GenPauli.ofZ (z j) : Pauli ι)).prod b *ᵥ ψ) φ := by
  rw [zMerge_mulVec_joint _ (fun a => by simpa using sum_stripAnc n a), list_prod_ofFn_ofZ]
  congr 4
  funext i
  simp [Finset.sum_apply]

end LatticeSurgery
