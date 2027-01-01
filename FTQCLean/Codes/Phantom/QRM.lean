/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Phantom.PuncturedHypercube

/-!
# Phantom quantum Reed–Muller codes

arXiv:2601.20927 (phantom codes), App. `app:qrm/construction`, Thm. `thm:phantom_qRM`: from the
`[[2^m, C(m, l), min(2^{m-l}, 2^l)]]` quantum Reed–Muller code (`X` stabilizers `RM(l-1, m)`,
Def. `def:general_qrm`) retain the `m - l + 1` `X` logicals
`x_1 ⋯ x_{l-1} x_l, x_1 ⋯ x_{l-1} x_{l+1}, …, x_1 ⋯ x_{l-1} x_m` and fix all other logical
qubits to `|0̄⟩`. The resulting code is phantom with parameters
`[[2^m, m - l + 1, min(2^{m-l}, 2^l)]]`.

## Parametrization

We write `l = a + 1` and `m = a + c`, so that `c = m - l + 1` is the number of logical qubits.
The variables are `Fin (a + c)`: the first `a` (`Fin.castAdd`) are the fixed prefix
`x_1, …, x_{l-1}`, the last `c` (`Fin.natAdd`) are `x_l, …, x_m`.

## The gauge-fixed code

Fixing the dropped logical qubits to `|0̄⟩` adds their `Z` logicals to the `Z` stabilizers. Since
the `Z` logicals of the parent code pair dually with its `X` logicals, the resulting `Z`
stabilizer code is exactly the set of `Z` operators commuting with the `X` stabilizers and with
the retained `X` logicals:
`C_X = RM(a, m)`, `C_Z = (RM(a, m) + span{x_P x_j})^⊥`, `P` the prefix. It contains the parent
`Z` stabilizers `RM(a + 1, m)^⊥` (`CSSCode.reedMuller_dual_le_C_Z_phantomQRM`). This
description of the gauge-fixed code is the one the library uses as definition.

## Main results

* `CSSCode.phantomQRMCode a c`: the gauge-fixed code.
* `CSSCode.numLogical_phantomQRMCode`: it encodes `c = m - l + 1` logical qubits.
* `CSSCode.isLogicalBasis_phantomQRM`: a CSS logical basis, `X̄_j = x_P x_j`, `Z̄_j` the negated
  complement monomial `∏_{k ≠ j} (1 + x_k)` of the source.
* `CSSCode.isPermAut_phantomQRM`, `CSSCode.permXMatrix_phantomQRM`: every `M ∈ GL(c, F₂)`
  acting on `x_l, …, x_m` and fixing the prefix is a permutation automorphism acting on the
  logical qubits by `M` (the full linear group `GL(m - l + 1, F₂)`).
* `CSSCode.phantomQRM_isPhantom`: Thm. `thm:phantom_qRM`, phantomness.
* `CSSCode.xDistance_phantomQRMCode`, `CSSCode.zDistance_phantomQRMCode`,
  `CSSCode.distance_phantomQRMCode`: `d_X = 2^{m-l}`, `d_Z = 2^l`, `d = min(2^{m-l}, 2^l)`.
* `CSSCode.phantomQRM64`: the `[[64, 4, 8]]` instance (`m = 6`, `l = 3`), with
  `card_phantomQRM64`, `numLogical_phantomQRM64`, `distance_phantomQRM64`,
  `phantomQRM64_isPhantom`.

The balanced `[[64, 4, 8]]` variant of Def. `def:balanced_64-4-8` (orbit-wise gauge fixing) is
`CSSCode.balancedQRM64` in `Codes/Phantom/Balanced64.lean`.
-/

open Matrix Module Finset

namespace CSSCode

/-! ### Products of affine factors -/

section Factor

variable {n : ℕ}

/-- The negated monomial `v ↦ ∏_{i ∈ Q} (1 + v_i)` (arXiv:2601.20927, App.
`app:qrm/construction`: the `Z` logical paired with a degree-`l` monomial is its "negated
complementing monomial"). -/
def negMonomial (Q : Finset (Fin n)) : (Fin n → ZMod 2) → ZMod 2 :=
  fun v => reedMullerMonomial Q (v + 1)

theorem negMonomial_apply (Q : Finset (Fin n)) (v : Fin n → ZMod 2) :
    negMonomial Q v = ∏ i ∈ Q, (v i + 1) :=
  rfl

/-- A sum over `F₂^n` of a product of one-variable factors factorizes. -/
theorem sum_prod_eq_prod_sum (g : Fin n → ZMod 2 → ZMod 2) :
    ∑ v : Fin n → ZMod 2, ∏ i, g i (v i) = ∏ i, ∑ t : ZMod 2, g i t :=
  (Fintype.prod_sum g).symm

/-- The one-variable sums of the pairing `negMonomial Q ⬝ reedMullerMonomial S`. -/
theorem sum_factor (p q : Prop) [Decidable p] [Decidable q] :
    ∑ t : ZMod 2, (if p then t + 1 else 1) * (if q then t else 1) =
      if (p ↔ ¬ q) then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp only [hp, hq, not_true_eq_false, not_false_eq_true, iff_self, iff_false, iff_true,
      ↓reduceIte, mul_one, one_mul] <;> decide

/-- **The pairing of a negated monomial with a monomial**:
`∑_v ∏_{i∈Q}(1 + v_i) ∏_{i∈S} v_i` is `1` exactly when `Q` is the complement of `S`, and `0`
otherwise (arXiv:2601.20927,
App. `app:qrm/construction`: a degree-`l` monomial pairs to one with its negated complement). -/
theorem negMonomial_dotProduct (Q S : Finset (Fin n)) :
    negMonomial Q ⬝ᵥ reedMullerMonomial S = if ∀ i, (i ∈ Q ↔ i ∉ S) then 1 else 0 := by
  have h : ∀ v : Fin n → ZMod 2, negMonomial Q v * reedMullerMonomial S v =
      ∏ i, (if i ∈ Q then v i + 1 else 1) * (if i ∈ S then v i else 1) := by
    intro v
    rw [Finset.prod_mul_distrib, negMonomial_apply, reedMullerMonomial_apply,
      Finset.prod_ite_mem, Finset.prod_ite_mem, univ_inter, univ_inter]
  rw [dotProduct]
  simp_rw [h]
  rw [sum_prod_eq_prod_sum (fun i t => (if i ∈ Q then t + 1 else 1) * (if i ∈ S then t else 1))]
  simp_rw [sum_factor]
  rw [Finset.prod_boole]
  simp

/-- A negated monomial in `#Q` variables lies in `RM(#Q, n)`. -/
theorem negMonomial_mem_reedMuller (Q : Finset (Fin n)) :
    negMonomial Q ∈ reedMuller #Q n := by
  induction Q using Finset.induction_on with
  | empty =>
    have : negMonomial (∅ : Finset (Fin n)) = 1 := by funext v; simp [negMonomial_apply]
    rw [this]
    exact one_mem_reedMuller 0 n
  | insert a Q haQ ih =>
    have h1 : (fun v : Fin n → ZMod 2 => v a + 1) ∈ reedMuller 1 n := by
      have : (fun v : Fin n → ZMod 2 => v a + 1) =
          reedMullerMonomial {a} + reedMullerMonomial ∅ := by
        funext v; simp
      rw [this]
      exact Submodule.add_mem _ (reedMullerMonomial_mem_reedMuller (by simp))
        (reedMullerMonomial_mem_reedMuller (by simp))
    have := ReedMuller.mul_mem_reedMuller h1 ih
    rw [Finset.card_insert_of_notMem haQ, add_comm]
    convert this using 1
    funext v
    simp [negMonomial_apply, Finset.prod_insert haQ]

/-- A negated monomial has the weight of the monomial. -/
theorem hammingNorm_negMonomial (Q : Finset (Fin n)) :
    hammingNorm (negMonomial Q) = hammingNorm (reedMullerMonomial Q) := by
  have : negMonomial Q = reedMullerMonomial Q ∘ Equiv.addRight (1 : Fin n → ZMod 2) := rfl
  rw [this, hammingNorm_comp_equiv]

end Factor

/-! ### The code -/

variable (a c : ℕ)

/-- The fixed prefix `{x_1, …, x_{l-1}}` of the variables, `l = a + 1`. -/
def qrmPrefix : Finset (Fin (a + c)) :=
  univ.map (Fin.castAddEmb c)

/-- The variables of the retained `X` logical `x_1 ⋯ x_{l-1} x_{l+j}` (arXiv:2601.20927,
Thm. `thm:phantom_qRM`). -/
def qrmRetained (j : Fin c) : Finset (Fin (a + c)) :=
  insert (Fin.natAdd a j) (qrmPrefix a c)

/-- The variables of the `Z` logical paired with the `j`-th retained `X` logical: the complement
of `qrmRetained a c j` (arXiv:2601.20927, App. `app:qrm/construction`). -/
def qrmComplement (j : Fin c) : Finset (Fin (a + c)) :=
  (univ.erase j).map (Fin.natAddEmb a)

variable {a c}

theorem natAdd_notMem_qrmPrefix (j : Fin c) : Fin.natAdd a j ∉ qrmPrefix a c := by
  simp only [qrmPrefix, mem_map, mem_univ, true_and, not_exists]
  intro i h
  have := congrArg Fin.val h
  simp at this
  omega

theorem mem_qrmRetained_castAdd (j : Fin c) (i : Fin a) :
    Fin.castAdd c i ∈ qrmRetained a c j :=
  mem_insert_of_mem (by simp [qrmPrefix])

theorem mem_qrmRetained_natAdd (j k : Fin c) :
    Fin.natAdd a k ∈ qrmRetained a c j ↔ k = j := by
  simp only [qrmRetained, mem_insert, Fin.natAdd_inj, or_iff_left_iff_imp]
  intro h
  exact absurd h (natAdd_notMem_qrmPrefix k)

theorem card_qrmRetained (j : Fin c) : #(qrmRetained a c j) = a + 1 := by
  rw [qrmRetained, card_insert_of_notMem (natAdd_notMem_qrmPrefix j), qrmPrefix, card_map,
    card_univ, Fintype.card_fin]

theorem qrmRetained_injective : Function.Injective (qrmRetained a c) := by
  intro j k h
  have hj : Fin.natAdd a j ∈ qrmRetained a c j := mem_insert_self _ _
  rw [h, mem_qrmRetained_natAdd] at hj
  exact hj

theorem card_qrmComplement (j : Fin c) : #(qrmComplement a c j) = c - 1 := by
  rw [qrmComplement, card_map, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem castAdd_notMem_qrmComplement (j : Fin c) (i : Fin a) :
    Fin.castAdd c i ∉ qrmComplement a c j := by
  simp only [qrmComplement, mem_map, mem_erase, mem_univ, and_true, Fin.natAddEmb_apply,
    not_exists, not_and]
  intro k _ h
  have := congrArg Fin.val h
  simp at this
  omega

theorem mem_qrmComplement_natAdd (j k : Fin c) :
    Fin.natAdd a k ∈ qrmComplement a c j ↔ k ≠ j := by
  simp [qrmComplement]

variable (a c)

/-- The span of the retained `X` logicals `x_P x_j`. -/
def qrmRetainedSpan : LinearCode F2 (Fin (a + c) → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun j => reedMullerMonomial (qrmRetained a c j))

/-- **The phantom quantum Reed–Muller code** (arXiv:2601.20927, Thm. `thm:phantom_qRM`), with
`m = a + c`, `l = a + 1`: `X` stabilizers `RM(l - 1, m)` and `Z` stabilizers all `Z` operators
commuting with the `X` stabilizers and the retained `X` logicals `x_1 ⋯ x_{l-1} x_j`,
`l ≤ j ≤ m` (the parent `Z` stabilizers together with the `Z` logicals of the dropped logical
qubits, fixed to `|0̄⟩`). -/
def phantomQRMCode : CSSCode (Fin (a + c) → ZMod 2) where
  C_X := reedMuller a (a + c)
  C_Z := (reedMuller a (a + c) ⊔ qrmRetainedSpan a c).dual
  orth := by rw [LinearCode.dual_dual]; exact le_sup_left

theorem phantomQRMCode_C_X : (phantomQRMCode a c).C_X = reedMuller a (a + c) := rfl

theorem dual_C_Z_phantomQRMCode :
    (phantomQRMCode a c).C_Z.dual = reedMuller a (a + c) ⊔ qrmRetainedSpan a c :=
  LinearCode.dual_dual _

/-- The `X` logicals and stabilizers of the phantom qRM code lie in `RM(l, m)` (arXiv:2601.20927,
proof of Thm. `thm:phantom_qRM`: "a subcode of `RM(l, m)`"). -/
theorem dual_C_Z_phantomQRMCode_le :
    (phantomQRMCode a c).C_Z.dual ≤ reedMuller (a + 1) (a + c) := by
  rw [dual_C_Z_phantomQRMCode]
  refine sup_le (reedMuller_mono (by omega) _) (Submodule.span_le.2 ?_)
  rintro _ ⟨j, rfl⟩
  exact reedMullerMonomial_mem_reedMuller (card_qrmRetained j).le

/-- The gauge fixing only adds `Z` stabilizers: the parent `Z` stabilizers `RM(l, m)^⊥` remain
(arXiv:2601.20927, Thm. `thm:phantom_qRM`, "extending the `Z`-type stabilizers"). -/
theorem reedMuller_dual_le_C_Z_phantomQRM :
    (reedMuller (a + 1) (a + c)).dual ≤ (phantomQRMCode a c).C_Z := by
  have := LinearCode.dual_anti (dual_C_Z_phantomQRMCode_le a c)
  rwa [LinearCode.dual_dual] at this

/-- The prefix code and the retained logicals are independent. -/
theorem disjoint_reedMuller_qrmRetainedSpan :
    Disjoint (reedMuller a (a + c)) (qrmRetainedSpan a c) := by
  have h := (linearIndependent_reedMullerMonomial (a + c)).disjoint_span_image
    (s := {S : Finset (Fin (a + c)) | #S ≤ a}) (t := Set.range (qrmRetained a c)) ?_
  · rw [reedMuller, qrmRetainedSpan, Set.range_comp']
    · simpa [← Set.range_comp] using h
  · rw [Set.disjoint_left]
    rintro S hS ⟨j, rfl⟩
    simp only [Set.mem_ofPred_eq, card_qrmRetained] at hS
    omega

theorem finrank_qrmRetainedSpan : finrank F2 (qrmRetainedSpan a c) = c := by
  have hli : LinearIndependent (ZMod 2) (fun j => reedMullerMonomial (qrmRetained a c j)) :=
    (linearIndependent_reedMullerMonomial (a + c)).comp _ qrmRetained_injective
  rw [qrmRetainedSpan, finrank_span_eq_card hli, Fintype.card_fin]

/-- **The phantom qRM code encodes `c = m - l + 1` logical qubits** (arXiv:2601.20927,
Thm. `thm:phantom_qRM`). -/
theorem numLogical_phantomQRMCode : (phantomQRMCode a c).toStabCode.numLogical = c := by
  have h1 : (phantomQRMCode a c).toStabCode.numLogical + finrank F2 (reedMuller a (a + c)) +
      finrank F2 (reedMuller a (a + c) ⊔ qrmRetainedSpan a c).dual =
        Fintype.card (Fin (a + c) → ZMod 2) :=
    (phantomQRMCode a c).numLogical_toStabCode_add
  have h2 : finrank F2 (reedMuller a (a + c) ⊔ qrmRetainedSpan a c).dual +
      finrank F2 ↥(reedMuller a (a + c) ⊔ qrmRetainedSpan a c) =
        Fintype.card (Fin (a + c) → ZMod 2) :=
    LinearCode.finrank_dual_add_finrank _
  have h3 : finrank F2 ↥(reedMuller a (a + c) ⊔ qrmRetainedSpan a c) +
      finrank F2 ↥(reedMuller a (a + c) ⊓ qrmRetainedSpan a c) =
        finrank F2 (reedMuller a (a + c)) + finrank F2 (qrmRetainedSpan a c) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  rw [(disjoint_reedMuller_qrmRetainedSpan a c).eq_bot, finrank_bot,
    finrank_qrmRetainedSpan] at h3
  omega

/-- The number of physical qubits is `2^m`. -/
theorem card_phantomQRM : Fintype.card (Fin (a + c) → ZMod 2) = 2 ^ (a + c) := by
  simp

/-! ### The logical basis -/

/-- **The CSS logical basis of the phantom qRM code** (arXiv:2601.20927, Thm. `thm:phantom_qRM`
and App. `app:qrm/construction`): `X̄_j = x_1 ⋯ x_{l-1} x_{l+j}` and `Z̄_j` its negated
complement `∏_{k ≠ j} (1 + x_{l+k})`. -/
theorem isLogicalBasis_phantomQRM :
    (phantomQRMCode a c).IsLogicalBasis (fun j : Fin c => reedMullerMonomial (qrmRetained a c j))
      fun j => negMonomial (qrmComplement a c j) :=
  .ofPairing
    (fun j => by
      rw [dual_C_Z_phantomQRMCode]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
    (fun j => LinearCode.mem_dual.2 fun f hf => by
      rw [dotProduct_comm]
      change f ∈ Submodule.span _ _ at hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨S, hS, rfl⟩ := hf
        rw [negMonomial_dotProduct, ite_eq_right]
        intro h
        have hQ : qrmComplement a c j = Sᶜ := by
          ext i
          simp [h i]
        have := card_qrmComplement (a := a) j
        rw [hQ, card_compl, Fintype.card_fin] at this
        have hS' : #S ≤ a := hS
        have hj : 0 < c := Fin.pos j
        omega
      | zero => simp
      | add f g _ _ hf hg => rw [dotProduct_add, hf, hg, add_zero]
      | smul r f _ hf => rw [dotProduct_smul, hf, smul_zero])
    (fun l j => by
      rw [negMonomial_dotProduct]
      by_cases hlj : l = j
      · subst hlj
        rw [ite_eq_left, ite_eq_left rfl]
        intro i
        refine Fin.addCases (fun p => ?_) (fun k => ?_) i
        · simp [castAdd_notMem_qrmComplement, mem_qrmRetained_castAdd]
        · rw [mem_qrmComplement_natAdd, mem_qrmRetained_natAdd]
      · rw [ite_eq_right, ite_eq_right hlj]
        intro h
        have := h (Fin.natAdd a j)
        rw [mem_qrmComplement_natAdd, mem_qrmRetained_natAdd] at this
        exact this.1 (Ne.symm hlj) rfl)
    (by rw [Fintype.card_fin, numLogical_phantomQRMCode])

/-! ### The linear group on the free variables -/

variable {a c}

/-- The linear change of variables acting by `M` on `x_l, …, x_m` and fixing the prefix
(arXiv:2601.20927, proof of Thm. `thm:phantom_qRM`: the `GL(m - l + 1, F₂)` subgroup of
`GL(m, F₂)`). -/
def qrmBlock (M : Matrix (Fin c) (Fin c) (ZMod 2)) : Matrix (Fin (a + c)) (Fin (a + c)) (ZMod 2) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 M)

theorem qrmBlock_mulVec_castAdd (M : Matrix (Fin c) (Fin c) (ZMod 2)) (v : Fin (a + c) → ZMod 2)
    (i : Fin a) : (qrmBlock M *ᵥ v) (Fin.castAdd c i) = v (Fin.castAdd c i) := by
  simp [qrmBlock, Matrix.reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]

theorem qrmBlock_mulVec_natAdd (M : Matrix (Fin c) (Fin c) (ZMod 2)) (v : Fin (a + c) → ZMod 2)
    (j : Fin c) : (qrmBlock M *ᵥ v) (Fin.natAdd a j) = ∑ k, M j k * v (Fin.natAdd a k) := by
  simp only [qrmBlock, mulVec, dotProduct, Matrix.reindex_apply, submatrix_apply]
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type]

theorem qrmBlock_mul (M M' : Matrix (Fin c) (Fin c) (ZMod 2)) :
    qrmBlock (a := a) M * qrmBlock M' = qrmBlock (M * M') := by
  simp [qrmBlock, fromBlocks_multiply]

theorem det_qrmBlock (M : Matrix (Fin c) (Fin c) (ZMod 2)) : (qrmBlock (a := a) M).det = M.det := by
  simp [qrmBlock, det_fromBlocks_zero₂₁]

/-- **A retained logical transforms linearly** (arXiv:2601.20927, proof of
Thm. `thm:phantom_qRM`): `(x_P x_j)(N v) = ∑_k M_{jk} (x_P x_k)(v)`. -/
theorem reedMullerMonomial_qrmRetained_comp (M : Matrix (Fin c) (Fin c) (ZMod 2)) (j : Fin c) :
    (fun v => reedMullerMonomial (qrmRetained a c j) (qrmBlock M *ᵥ v)) =
      ∑ k, M j k • reedMullerMonomial (qrmRetained a c k) := by
  funext v
  simp only [reedMullerMonomial_apply, qrmRetained, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, prod_insert (natAdd_notMem_qrmPrefix _), qrmBlock_mulVec_natAdd]
  have hP : ∏ i ∈ qrmPrefix a c, (qrmBlock M *ᵥ v) i = ∏ i ∈ qrmPrefix a c, v i := by
    simp [qrmPrefix, qrmBlock_mulVec_castAdd]
  rw [hP, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The block change of variables preserves the `X` logicals and stabilizers. -/
theorem comp_qrmBlock_mem (M : Matrix (Fin c) (Fin c) (ZMod 2))
    {f : (Fin (a + c) → ZMod 2) → ZMod 2}
    (hf : f ∈ reedMuller a (a + c) ⊔ qrmRetainedSpan a c) :
    (fun v => f (qrmBlock M *ᵥ v)) ∈ reedMuller a (a + c) ⊔ qrmRetainedSpan a c := by
  let φ : ((Fin (a + c) → ZMod 2) → ZMod 2) →ₗ[ZMod 2]
      ((Fin (a + c) → ZMod 2) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (qrmBlock M *ᵥ ·)
  have hle : reedMuller a (a + c) ⊔ qrmRetainedSpan a c ≤
      (reedMuller a (a + c) ⊔ qrmRetainedSpan a c).comap φ := by
    refine sup_le (fun g hg => Submodule.mem_sup_left (comp_mulVec_mem_reedMuller _ hg))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change (fun v => reedMullerMonomial (qrmRetained a c j) (qrmBlock M *ᵥ v)) ∈
      reedMuller a (a + c) ⊔ qrmRetainedSpan a c
    rw [reedMullerMonomial_qrmRetained_comp]
    exact Submodule.mem_sup_right (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  exact hle hf

/-- The permutation `v ↦ N v` of the qubits, `N = diag(1, M)` (arXiv:2601.20927, proof of
Thm. `thm:phantom_qRM`). -/
noncomputable def qrmPerm (M : Matrix (Fin c) (Fin c) (ZMod 2)) (hM : M.det ≠ 0) :
    Equiv.Perm (Fin (a + c) → ZMod 2) :=
  mulVecPerm (qrmBlock M) (by rwa [det_qrmBlock])

theorem qrmPerm_symm_apply (M : Matrix (Fin c) (Fin c) (ZMod 2)) (hM : M.det ≠ 0)
    (v : Fin (a + c) → ZMod 2) : (qrmPerm (a := a) M hM).symm v = qrmBlock M⁻¹ *ᵥ v := by
  change (qrmBlock M)⁻¹ *ᵥ v = _
  congr 1
  refine Matrix.inv_eq_left_inv ?_
  rw [qrmBlock_mul, nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)]
  simp [qrmBlock]

/-- **`GL(m - l + 1, F₂)` acts by permutation automorphisms** (arXiv:2601.20927, proof of
Thm. `thm:phantom_qRM`). -/
theorem isPermAut_phantomQRM (M : Matrix (Fin c) (Fin c) (ZMod 2)) (hM : M.det ≠ 0) :
    (phantomQRMCode a c).IsPermAut (qrmPerm M hM) := by
  have hD : ∀ f : (Fin (a + c) → ZMod 2) → ZMod 2,
      f ∘ qrmPerm M hM ∈ reedMuller a (a + c) ⊔ qrmRetainedSpan a c ↔
        f ∈ reedMuller a (a + c) ⊔ qrmRetainedSpan a c := by
    refine comp_mem_iff_of_forall (fun f hf => comp_qrmBlock_mem M hf) (fun f hf => ?_)
    have : f ∘ (qrmPerm M hM).symm = fun v => f (qrmBlock M⁻¹ *ᵥ v) := by
      funext v
      exact congrArg f (qrmPerm_symm_apply M hM v)
    rw [this]
    exact comp_qrmBlock_mem _ hf
  exact ⟨comp_mulVecPerm_mem_reedMuller_iff _ _, comp_mem_dual_iff hD⟩

/-- **The permutation realizes `M` on the logical qubits** (arXiv:2601.20927, proof of
Thm. `thm:phantom_qRM`: "the action of this subgroup on the `X`-type logical monomials
corresponds one-to-one to the set of possible permutation `CNOT` circuits"). -/
theorem permXMatrix_phantomQRM (M : Matrix (Fin c) (Fin c) (ZMod 2)) (hM : M.det ≠ 0) :
    permXMatrix (fun j : Fin c => reedMullerMonomial (qrmRetained a c j))
      (fun j => negMonomial (qrmComplement a c j)) (qrmPerm M hM) = M := by
  ext i j
  change negMonomial (qrmComplement a c j) ⬝ᵥ
    (fun v => reedMullerMonomial (qrmRetained a c i) (qrmBlock M *ᵥ v)) = M i j
  rw [reedMullerMonomial_qrmRetained_comp, dotProduct_sum]
  simp_rw [dotProduct_smul]
  have hp := (isLogicalBasis_phantomQRM a c).lz_dotProduct_lx j
  change ∀ k, negMonomial (qrmComplement a c j) ⬝ᵥ reedMullerMonomial (qrmRetained a c k) = _
    at hp
  simp [hp]

variable (a c)

/-- **Phantom quantum Reed–Muller codes are phantom** in the basis `isLogicalBasis_phantomQRM`
(arXiv:2601.20927, Thm. `thm:phantom_qRM`). -/
theorem phantomQRM_phantomIn : (isLogicalBasis_phantomQRM a c).PhantomIn :=
  (isLogicalBasis_phantomQRM a c).phantomIn_iff.2 fun M hM =>
    ⟨_, isPermAut_phantomQRM M hM, permXMatrix_phantomQRM M hM⟩

/-- **Thm. `thm:phantom_qRM` (phantomness)** (arXiv:2601.20927): the gauge-fixed quantum
Reed–Muller code with `m - l + 1` retained logical qubits is phantom. -/
theorem phantomQRM_isPhantom : (phantomQRMCode a c).IsPhantom :=
  ⟨_, _, _, _, phantomQRM_phantomIn a c⟩

/-! ### Distances -/

/-- The `X` logical `x_P x_j` has weight `2^{m - l}`. -/
theorem hammingNorm_qrmRetained (s : ℕ) (j : Fin (s + 1)) :
    hammingNorm (reedMullerMonomial (qrmRetained a (s + 1) j)) = 2 ^ s := by
  have h := hammingNorm_reedMullerMonomial (qrmRetained a (s + 1) j)
  have e : 2 ^ (a + (s + 1)) = 2 ^ s * 2 ^ (a + 1) := by ring
  rw [card_qrmRetained, e] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- **`X`-distance `2^{m-l}`** (arXiv:2601.20927, proof of Thm. `thm:phantom_qRM`: the `X`
logicals and stabilizers form a subcode of `RM(l, m)`, and `x_1 ⋯ x_l` has weight `2^{m-l}`).
Here `m - l = s` with `c = s + 1`. -/
theorem xDistance_phantomQRMCode (s : ℕ) :
    (phantomQRMCode a (s + 1)).xDistance = ((2 ^ s : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hmem : reedMullerMonomial (qrmRetained a (s + 1) 0) ∈
        (phantomQRMCode a (s + 1)).C_Z.dual := (isLogicalBasis_phantomQRM a (s + 1)).lx_mem 0
    have hnot : reedMullerMonomial (qrmRetained a (s + 1) 0) ∉ (phantomQRMCode a (s + 1)).C_X :=
      reedMullerMonomial_notMem_reedMuller (by rw [card_qrmRetained]; omega)
    have := iInf_le (fun x : {x : (Fin (a + (s + 1)) → ZMod 2) → F2 //
      x ∈ (phantomQRMCode a (s + 1)).C_Z.dual ∧ x ∉ (phantomQRMCode a (s + 1)).C_X} =>
        (hammingNorm x.val : ℕ∞)) ⟨_, hmem, hnot⟩
    rwa [hammingNorm_qrmRetained] at this
  · rw [le_xDistance_iff]
    intro x hx hlt
    by_contra hnot
    have hx0 : x ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    have h1 := LinearCode.minDist_le_hammingNorm _ (dual_C_Z_phantomQRMCode_le a (s + 1) hx) hx0
    have h2 := pow_le_minDist_reedMuller (a + (s + 1)) (a + 1)
    rw [show a + (s + 1) - (a + 1) = s by omega] at h2
    have := Nat.cast_le.1 (h2.trans h1)
    omega

/-- `C_X^⊥ = RM(m - l, m)`. -/
theorem dual_C_X_phantomQRMCode (s : ℕ) :
    (phantomQRMCode a (s + 1)).C_X.dual = reedMuller s (a + (s + 1)) :=
  dual_reedMuller a s

/-- **`Z`-distance `2^l`** (arXiv:2601.20927, proof of Thm. `thm:phantom_qRM`: the `Z` logicals
and stabilizers stay in `RM(m - l, m)`; the negated complement monomial has weight `2^l`). Here
`l = a + 1`. -/
theorem zDistance_phantomQRMCode (s : ℕ) :
    (phantomQRMCode a (s + 1)).zDistance = ((2 ^ (a + 1) : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hmem : negMonomial (qrmComplement a (s + 1) 0) ∈
        (phantomQRMCode a (s + 1)).C_X.dual := (isLogicalBasis_phantomQRM a (s + 1)).lz_mem 0
    have hnot : negMonomial (qrmComplement a (s + 1) 0) ∉ (phantomQRMCode a (s + 1)).C_Z := by
      intro h
      have h2 := (isLogicalBasis_phantomQRM a (s + 1)).lz_dotProduct_lx 0 0
      change negMonomial (qrmComplement a (s + 1) 0) ⬝ᵥ _ = _ at h2
      rw [ite_eq_left rfl] at h2
      have := LinearCode.mem_dual.1 ((isLogicalBasis_phantomQRM a (s + 1)).lx_mem 0) _ h
      change negMonomial (qrmComplement a (s + 1) 0) ⬝ᵥ _ = 0 at this
      rw [h2] at this
      exact one_ne_zero this
    have := iInf_le (fun z : {z : (Fin (a + (s + 1)) → ZMod 2) → F2 //
      z ∈ (phantomQRMCode a (s + 1)).C_X.dual ∧ z ∉ (phantomQRMCode a (s + 1)).C_Z} =>
        (hammingNorm z.val : ℕ∞)) ⟨_, hmem, hnot⟩
    have hw : hammingNorm (negMonomial (qrmComplement a (s + 1) 0)) = 2 ^ (a + 1) := by
      have h := hammingNorm_reedMullerMonomial (qrmComplement a (s + 1) 0)
      have e : 2 ^ (a + (s + 1)) = 2 ^ (a + 1) * 2 ^ s := by ring
      rw [card_qrmComplement, show s + 1 - 1 = s by omega, e] at h
      rw [hammingNorm_negMonomial]
      exact Nat.eq_of_mul_eq_mul_right (by positivity) h
    rwa [hw] at this
  · rw [le_zDistance_iff]
    intro z hz hlt
    by_contra hnot
    have hz0 : z ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    rw [dual_C_X_phantomQRMCode] at hz
    have h1 := LinearCode.minDist_le_hammingNorm _ hz hz0
    have h2 := pow_le_minDist_reedMuller (a + (s + 1)) s
    rw [show a + (s + 1) - s = a + 1 by omega] at h2
    have := Nat.cast_le.1 (h2.trans h1)
    omega

/-- **Thm. `thm:phantom_qRM` (distance)** (arXiv:2601.20927): the phantom qRM code has
distance `min(2^{m-l}, 2^l)`, with `m - l = s` and `l = a + 1`. -/
theorem distance_phantomQRMCode (s : ℕ) :
    (phantomQRMCode a (s + 1)).toStabCode.distance =
      ((min (2 ^ s) (2 ^ (a + 1)) : ℕ) : ℕ∞) := by
  rw [distance_toStabCode, xDistance_phantomQRMCode, zDistance_phantomQRMCode,
    (Nat.mono_cast : Monotone (Nat.cast : ℕ → ℕ∞)).map_min]

/-! ### The `[[64, 4, 8]]` code -/

/-- The `[[64, 4, 8]]` phantom qRM code of arXiv:2601.20927, Thm. `thm:phantom_qRM` with
`m = 6`, `l = 3` (all extra logicals fixed to `Z`-type stabilizers).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/phantom> -/
abbrev phantomQRM64 : CSSCode (Fin (2 + 4) → ZMod 2) :=
  phantomQRMCode 2 4

/-- `[[64, 4, 8]]`: `n = 64`. -/
theorem card_phantomQRM64 : Fintype.card (Fin (2 + 4) → ZMod 2) = 64 := by
  rw [card_phantomQRM]
  norm_num

/-- `[[64, 4, 8]]`: `k = 4`. -/
theorem numLogical_phantomQRM64 : phantomQRM64.toStabCode.numLogical = 4 :=
  numLogical_phantomQRMCode 2 4

/-- `[[64, 4, 8]]`: `d_X = 8`. -/
theorem xDistance_phantomQRM64 : phantomQRM64.xDistance = 8 := by
  rw [xDistance_phantomQRMCode 2 3]
  rfl

/-- `[[64, 4, 8]]`: `d_Z = 8`. -/
theorem zDistance_phantomQRM64 : phantomQRM64.zDistance = 8 := by
  rw [zDistance_phantomQRMCode 2 3]
  rfl

/-- `[[64, 4, 8]]`: `d = 8`. -/
theorem distance_phantomQRM64 : phantomQRM64.toStabCode.distance = 8 := by
  rw [distance_phantomQRMCode 2 3]
  rfl

/-- The `[[64, 4, 8]]` phantom qRM code is phantom (arXiv:2601.20927, Thm. `thm:phantom_qRM`). -/
theorem phantomQRM64_isPhantom : phantomQRM64.IsPhantom :=
  phantomQRM_isPhantom 2 4

end CSSCode
