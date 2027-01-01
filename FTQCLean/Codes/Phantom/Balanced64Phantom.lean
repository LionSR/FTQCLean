/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Phantom.Balanced64

/-!
# The balanced `[[64, 4, 8]]` code is phantom

arXiv:2601.20927 (phantom codes), App. `app:qrm/construction`, Def. `def:balanced_64-4-8`: the
balanced code is built by gauge fixing orbit by orbit under the action of `GL(4, F₂)` on
`x_3, …, x_6`, so that this action is still a group of permutation automorphisms acting on the
four retained logical qubits by the full linear group; the code is phantom.

The proof: the `X` stabilizers are `C_X = RM(2, 6) + W`, where `W` is spanned by the monomials of
degree at most `3` not containing `x_1` (`CSSCode.balancedCX_eq_sup_avoid`). A change of
variables `diag(1, 1, M)` sends every coordinate other than `x_1` to a linear form not involving
`x_1`, hence preserves `W` (`CSSCode.comp_qrmBlock_mem_avoidRM`); it preserves `RM(2, 6)` and
acts on the retained logicals `x_1 x_2 x_j` by `M` exactly as for the phantom qRM code
(`CSSCode.reedMullerMonomial_qrmRetained_comp`).

## Main results

* `CSSCode.isLogicalBasis_balancedQRM64`: the CSS logical basis `X̄_j = x_1 x_2 x_{j+3}`, `Z̄_j`
  the negated complement monomial, the same as for `CSSCode.phantomQRM64`.
* `CSSCode.isPermAut_balancedQRM64`: every `M ∈ GL(4, F₂)` on `x_3, …, x_6` is a permutation
  automorphism of the balanced code.
* `CSSCode.balancedQRM64_phantomIn`, `CSSCode.balancedQRM64_isPhantom`: the balanced code is
  phantom, every logical `CNOT` circuit being realized by a qubit permutation.

The orbit lists used are the corrected ones of `Codes/Phantom/Balanced64.lean`.
-/

open Matrix Module Finset

namespace CSSCode

section Avoid

variable {m : ℕ}

/-- The span of the monomials of degree at most `r` not containing the variable `p`: the
Reed–Muller code of order `r` in the other variables. -/
def avoidRM (r : ℕ) (p : Fin m) : LinearCode F2 (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) (reedMullerMonomial '' {S : Finset (Fin m) | #S ≤ r ∧ p ∉ S})

theorem reedMullerMonomial_mem_avoidRM {r : ℕ} {p : Fin m} {S : Finset (Fin m)} (hS : #S ≤ r)
    (hp : p ∉ S) : reedMullerMonomial S ∈ avoidRM r p :=
  Submodule.subset_span ⟨S, ⟨hS, hp⟩, rfl⟩

theorem one_mem_avoidRM (r : ℕ) (p : Fin m) :
    (1 : (Fin m → ZMod 2) → ZMod 2) ∈ avoidRM r p := by
  rw [← reedMullerMonomial_empty]
  exact reedMullerMonomial_mem_avoidRM (by simp) (by simp)

/-- `W_a(p) · W_b(p) ⊆ W_{a+b}(p)`. -/
theorem mul_mem_avoidRM {a b : ℕ} {p : Fin m} {f g : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ avoidRM a p) (hg : g ∈ avoidRM b p) : f * g ∈ avoidRM (a + b) p := by
  have hle : avoidRM a p * avoidRM b p ≤ avoidRM (a + b) p := by
    rw [avoidRM, avoidRM, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
    change reedMullerMonomial S * reedMullerMonomial T ∈ avoidRM (a + b) p
    rw [reedMullerMonomial_mul]
    exact reedMullerMonomial_mem_avoidRM
      ((Finset.card_union_le S T).trans (Nat.add_le_add hS.1 hT.1))
      (by simp [hS.2, hT.2])
  exact hle (Submodule.mul_mem_mul hf hg)

theorem avoidRM_mono {r r' : ℕ} (h : r ≤ r') (p : Fin m) : avoidRM r p ≤ avoidRM r' p := by
  refine Submodule.span_mono ?_
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S, ⟨hS.1.trans h, hS.2⟩, rfl⟩

/-- A change of variables sending every coordinate but `p` into `W_1(p)` preserves every
`W_r(p)`. -/
theorem comp_mem_avoidRM {N : (Fin m → ZMod 2) → (Fin m → ZMod 2)} {p : Fin m}
    (hN : ∀ i, i ≠ p → (fun v => N v i) ∈ avoidRM 1 p) {r : ℕ}
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ avoidRM r p) :
    (fun v => f (N v)) ∈ avoidRM r p := by
  have hS : ∀ S : Finset (Fin m), p ∉ S →
      (fun v : Fin m → ZMod 2 => ∏ i ∈ S, N v i) ∈ avoidRM #S p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, Finset.card_empty]
      exact one_mem_avoidRM 0 p
    | insert a S haS ih =>
      intro hp
      have hap : a ≠ p := fun h => hp (h ▸ Finset.mem_insert_self a S)
      have := mul_mem_avoidRM (hN a hap) (ih fun h => hp (Finset.mem_insert_of_mem h))
      rw [Finset.card_insert_of_notMem haS, add_comm]
      convert this using 1
      funext v
      simp [Finset.prod_insert haS]
  let φ : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) N
  have hle : avoidRM r p ≤ (avoidRM r p).comap φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, hSr, rfl⟩
    exact avoidRM_mono hSr.1 p (hS S hSr.2)
  exact hle hf

end Avoid

/-- The `X` stabilizers of the balanced code are `RM(2, 6)` plus the monomials of degree at most
`3` avoiding `x_1` (arXiv:2601.20927, Def. `def:balanced_64-4-8`, orbits 3 and 4). -/
theorem balancedCX_eq_sup_avoid :
    balancedCX = reedMuller 2 (2 + 4) ⊔ avoidRM 3 (0 : Fin (2 + 4)) := by
  rw [balancedCX, reedMuller, avoidRM, ← Submodule.span_union, ← Set.image_union]
  congr 2
  ext S
  simp only [balancedSets, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_union]
  by_cases h : (0 : Fin (2 + 4)) ∈ S <;> simp [h]
  omega

/-- Every coordinate but `x_1` of `diag(1, 1, M) v` is a linear form avoiding `x_1`. -/
theorem qrmBlock_coord_mem_avoidRM (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (i : Fin (2 + 4))
    (hi : i ≠ 0) : (fun v => (qrmBlock (a := 2) M *ᵥ v) i) ∈ avoidRM 1 (0 : Fin (2 + 4)) := by
  refine Fin.addCases (fun q hq => ?_) (fun j _ => ?_) i hi
  · have hq1 : q = 1 := by
      have : q ≠ 0 := fun h => hq (by rw [h]; rfl)
      omega
    subst hq1
    have : (fun v => (qrmBlock (a := 2) M *ᵥ v) (Fin.castAdd 4 1)) =
        reedMullerMonomial {Fin.castAdd 4 1} := by
      funext v
      rw [qrmBlock_mulVec_castAdd]
      simp
    rw [this]
    exact reedMullerMonomial_mem_avoidRM (by simp) (by decide)
  · have : (fun v => (qrmBlock (a := 2) M *ᵥ v) (Fin.natAdd 2 j)) =
        ∑ k, M j k • reedMullerMonomial {Fin.natAdd 2 k} := by
      funext v
      rw [qrmBlock_mulVec_natAdd]
      simp [Finset.sum_apply]
    rw [this]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    exact reedMullerMonomial_mem_avoidRM (by simp) (by simp [Fin.ext_iff]; omega)

/-- **The change of variables `diag(1, 1, M)` preserves the balanced `X` stabilizers**
(arXiv:2601.20927, Def. `def:balanced_64-4-8`: orbits 3 and 4 are unions of `GL(4, F₂)`
orbits). -/
theorem comp_qrmBlock_mem_balancedCX (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    {f : (Fin (2 + 4) → ZMod 2) → ZMod 2} (hf : f ∈ balancedCX) :
    (fun v => f (qrmBlock (a := 2) M *ᵥ v)) ∈ balancedCX := by
  let φ : ((Fin (2 + 4) → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin (2 + 4) → ZMod 2) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (qrmBlock (a := 2) M *ᵥ ·)
  have hle : balancedCX ≤ balancedCX.comap φ := by
    rw [balancedCX_eq_sup_avoid]
    refine sup_le (fun g hg => Submodule.mem_sup_left (comp_mulVec_mem_reedMuller _ hg))
      (fun g hg => Submodule.mem_sup_right ?_)
    exact comp_mem_avoidRM (qrmBlock_coord_mem_avoidRM M) hg
  exact hle hf

/-- The change of variables preserves `C_X + span{x_1 x_2 x_j}`. -/
theorem comp_qrmBlock_mem_balancedSup (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    {f : (Fin (2 + 4) → ZMod 2) → ZMod 2} (hf : f ∈ balancedCX ⊔ qrmRetainedSpan 2 4) :
    (fun v => f (qrmBlock (a := 2) M *ᵥ v)) ∈ balancedCX ⊔ qrmRetainedSpan 2 4 := by
  let φ : ((Fin (2 + 4) → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin (2 + 4) → ZMod 2) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (qrmBlock (a := 2) M *ᵥ ·)
  have hle : balancedCX ⊔ qrmRetainedSpan 2 4 ≤ (balancedCX ⊔ qrmRetainedSpan 2 4).comap φ := by
    refine sup_le (fun g hg => Submodule.mem_sup_left (comp_qrmBlock_mem_balancedCX M hg))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change (fun v => reedMullerMonomial (qrmRetained 2 4 j) (qrmBlock M *ᵥ v)) ∈
      balancedCX ⊔ qrmRetainedSpan 2 4
    rw [reedMullerMonomial_qrmRetained_comp]
    exact Submodule.mem_sup_right (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  exact hle hf

/-- No index set of a balanced monomial is the complement of a negated complement monomial
`Z̄_j`. -/
theorem not_complement_of_mem_balancedSets' (j : Fin 4) {S : Finset (Fin (2 + 4))}
    (hS : S ∈ balancedSets) : ¬ ∀ i, (i ∈ qrmComplement 2 4 j ↔ i ∉ S) := by
  revert S j
  decide

/-- **The CSS logical basis of the balanced code** (arXiv:2601.20927, Def.
`def:balanced_64-4-8`): `X̄_j = x_1 x_2 x_{j+3}` (orbit 1) and `Z̄_j` its negated complement
monomial. -/
theorem isLogicalBasis_balancedQRM64 :
    balancedQRM64.IsLogicalBasis (fun j : Fin 4 => reedMullerMonomial (qrmRetained 2 4 j))
      fun j => negMonomial (qrmComplement 2 4 j) :=
  .ofPairing
    (fun j => by
      rw [dual_C_Z_balancedQRM64]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
    (fun j => LinearCode.mem_dual.2 fun y hy => by
      rw [dotProduct_comm]
      change y ∈ balancedCX at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨S, hS, rfl⟩ := hy
        rw [negMonomial_dotProduct]
        exact ite_eq_right_iff.mpr fun h => absurd h (not_complement_of_mem_balancedSets' j hS)
      | zero => simp
      | add f g _ _ hf hg => rw [dotProduct_add, hf, hg, add_zero]
      | smul r f _ hf => rw [dotProduct_smul, hf, smul_zero])
    (fun l j => (isLogicalBasis_phantomQRM 2 4).lz_dotProduct_lx l j)
    (by rw [Fintype.card_fin, numLogical_balancedQRM64])

/-- **`GL(4, F₂)` acts by permutation automorphisms of the balanced code** (arXiv:2601.20927,
Def. `def:balanced_64-4-8`). -/
theorem isPermAut_balancedQRM64 (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (hM : M.det ≠ 0) :
    balancedQRM64.IsPermAut (qrmPerm M hM) := by
  have hsymm : ∀ f : (Fin (2 + 4) → ZMod 2) → ZMod 2,
      f ∘ (qrmPerm (a := 2) M hM).symm = fun v => f (qrmBlock M⁻¹ *ᵥ v) := fun f => by
    funext v
    exact congrArg f (qrmPerm_symm_apply M hM v)
  have hX : ∀ f : (Fin (2 + 4) → ZMod 2) → ZMod 2,
      f ∘ qrmPerm M hM ∈ balancedCX ↔ f ∈ balancedCX :=
    comp_mem_iff_of_forall (fun f hf => comp_qrmBlock_mem_balancedCX M hf)
      (fun f hf => by rw [hsymm]; exact comp_qrmBlock_mem_balancedCX _ hf)
  have hD : ∀ f : (Fin (2 + 4) → ZMod 2) → ZMod 2,
      f ∘ qrmPerm M hM ∈ balancedCX ⊔ qrmRetainedSpan 2 4 ↔
        f ∈ balancedCX ⊔ qrmRetainedSpan 2 4 :=
    comp_mem_iff_of_forall (fun f hf => comp_qrmBlock_mem_balancedSup M hf)
      (fun f hf => by rw [hsymm]; exact comp_qrmBlock_mem_balancedSup _ hf)
  exact ⟨hX, comp_mem_dual_iff hD⟩

/-- **The balanced code is phantom in the basis `isLogicalBasis_balancedQRM64`** (arXiv:2601.20927,
Def. `def:balanced_64-4-8`): every `M ∈ GL(4, F₂)` on the logical qubits is realized by a qubit
permutation. -/
theorem balancedQRM64_phantomIn : isLogicalBasis_balancedQRM64.PhantomIn :=
  isLogicalBasis_balancedQRM64.phantomIn_iff.2 fun M hM =>
    ⟨_, isPermAut_balancedQRM64 M hM, permXMatrix_phantomQRM (a := 2) M hM⟩

/-- **The balanced `[[64, 4, 8]]` code is phantom** (arXiv:2601.20927, Def.
`def:balanced_64-4-8`, "phantom qRM code"). -/
theorem balancedQRM64_isPhantom : balancedQRM64.IsPhantom :=
  ⟨_, _, _, _, balancedQRM64_phantomIn⟩

end CSSCode
