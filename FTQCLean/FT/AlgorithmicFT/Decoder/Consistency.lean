/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.Frame

/-!
# The consistency step and the basis of reliable logical Pauli products

Two linear-algebra ingredients of the decoding strategy for transversal logical circuits.

1. **Reliable logical Pauli products** (Cain et al., arXiv:2505.13587v2, Definition *reliable
   product* and Lemma *complete basis of measurements*). A product `v` of logical measurements is
   reliable when its back-propagation `B v` to the logical initializations lies in the span of the
   reliable initialization bases. When the frame variables of the circuit are the remaining
   initialization directions, the reliable products are exactly the reliable parities of the
   affine record model (`AFT.mem_reliable_iff_isReliable`). There is a full-rank change of basis
   whose columns are reliable products or jointly independent, uniformly random products
   (`AFT.RecordModel.exists_complete_basis`).
2. **The consistency step** (Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy*,
   step 2, and SI Lemma *logical_error_weight*). At stage `j` the decoder solves
   `(Λ g_l)_{1..j−1} = (b⁽¹⁾_j)_{1..j−1} ⊕ b_{j−1}` and commits `b_j = b⁽¹⁾_j ⊕ Λ g_l`, aborting
   when no solution exists (`AFT.commit`). If every partial decoding is correct up to a frame
   image on the measurements it interprets, no stage aborts, committed values are never changed,
   and the final committed outputs differ from the true ideal outputs by a frame image
   (`AFT.commit_spec`, `AFT.commit_eq_some_of_forall`).

**Scope restriction (non-adaptive circuits):** the stages decode a fixed non-adaptive circuit; the
feed-forward of the SI, which changes the circuit with the committed values, is not modelled. See
`docs/paper-gaps/zhou24_aft_adaptivity.tex`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

/-! ### Reliable logical Pauli products (arXiv:2505.13587v2) -/

section Reliable

variable {I Out : Type*} [Fintype I] [DecidableEq I] [Fintype Out]

/-- The span of the reliable initialization bases: the unit vectors `e_i` with `rel i`
(arXiv:2505.13587v2, the set `B`). -/
def reliableInitSpan (rel : I → Prop) [DecidablePred rel] : Submodule F2 (I → F2) :=
  Submodule.span F2 (Set.range fun i : {i // rel i} => (Pi.single (i : I) (1 : F2) : I → F2))

/-- **Cain et al., arXiv:2505.13587v2, Definition *reliable product*.** A product `v` of logical
measurements, with back-propagation matrix `B` to the logical initializations, is reliable when
`B v ∈ span B_rel`. -/
def IsReliableProduct (B : Matrix I Out F2) (rel : I → Prop) [DecidablePred rel]
    (v : Out → F2) : Prop :=
  B *ᵥ v ∈ reliableInitSpan rel

theorem mem_reliableInitSpan_iff (rel : I → Prop) [DecidablePred rel] (x : I → F2) :
    x ∈ reliableInitSpan rel ↔ ∀ i, ¬ rel i → x i = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => ∀ i, ¬ rel i → x i = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩ i hi
      have : (j : I) ≠ i := fun h => hi (h ▸ j.property)
      simp [this.symm]
    · intro i _; rfl
    · intro a b _ _ ha hb i hi
      simp [ha i hi, hb i hi]
    · intro r a _ ha i hi
      simp [ha i hi]
  · intro hx
    have hsum : x = ∑ j : {i // rel i}, x j • (Pi.single (j : I) (1 : F2) : I → F2) := by
      funext i
      by_cases hi : rel i
      · rw [Finset.sum_apply, Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro b _ hb
          have : (b : I) ≠ i := fun h => hb (Subtype.ext h)
          simp [this.symm]
        · simp
      · rw [hx i hi, Finset.sum_apply]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        have : (b : I) ≠ i := fun h => hi (h ▸ b.property)
        simp [this.symm]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Reliable products are reliable parities.** If the frame variables of an affine record model
are the initialization directions outside the reliable bases, flipping output `o` exactly when the
back-propagation of `o` meets them (`Λ o g = B (φ g) o`), then the reliable products of
arXiv:2505.13587v2 are exactly the reliable parities `cᵀ Λ = 0` of the record model. -/
theorem mem_reliable_iff_isReliable {Meas G Det ι : Type*} [Fintype Meas]
    [Fintype G] [DecidableEq G] [Fintype Det] [DecidableEq Out] [Fintype ι]
    (M : RecordModel Meas G Det Out ι) (B : Matrix I Out F2) (rel : I → Prop)
    [DecidablePred rel]
    (φ : G ≃ {i // ¬ rel i}) (hΛ : ∀ o g, M.frameLogical o g = B (φ g) o) (v : Out → F2) :
    v ∈ M.reliable ↔ IsReliableProduct B rel v := by
  rw [IsReliableProduct, mem_reliableInitSpan_iff, M.mem_reliable]
  have key : ∀ g, (v ᵥ* M.frameLogical) g = (B *ᵥ v) (φ g) := by
    intro g
    simp only [vecMul, mulVec, dotProduct, hΛ]
    exact Finset.sum_congr rfl fun o _ => mul_comm _ _
  constructor
  · intro hv i hi
    have := key (φ.symm ⟨i, hi⟩)
    rw [hv, Equiv.apply_symm_apply] at this
    exact this.symm
  · intro hv
    funext g
    rw [key]
    exact hv _ (φ g).property

end Reliable

/-! ### The complete basis of measurements -/

namespace RecordModel

variable {Meas G Det Out ι : Type*} [Fintype Meas] [Fintype G] [DecidableEq G] [Fintype Det]
  [Fintype Out] [DecidableEq Out] [Fintype ι] (M : RecordModel Meas G Det Out ι)

/-- The values of products `W` on the frame flips, as an additive map. -/
def productValues {r : ℕ} (W : Fin r → Out → F2) : (G → F2) →ₗ[F2] (Fin r → F2) where
  toFun g i := W i ⬝ᵥ (M.frameLogical *ᵥ g)
  map_add' g h := by funext i; simp [mulVec_add, dotProduct_add]
  map_smul' a g := by funext i; simp [mulVec_smul, dotProduct_smul]

/-- Products spanning a complement of the reliable parities have surjective joint frame flips. -/
theorem productValues_surjective {r : ℕ} (W : Fin r → Out → F2)
    (hdisj : ∀ a : Fin r → F2, ∑ i, a i • W i ∈ M.reliable → a = 0) :
    Function.Surjective (M.productValues W) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hle⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set a : Fin r → F2 := fun i => f (Pi.single i 1)
  have ha : a ≠ 0 := by
    intro ha
    apply hf0
    ext y
    exact congrFun ha y
  apply ha
  apply hdisj
  rw [mem_reliable_iff_const]
  intro g
  have hg : f (M.productValues W g) = 0 := hle ⟨g, rfl⟩
  rw [linearMap_eq_dotProduct] at hg
  have : (∑ i, a i • W i) ⬝ᵥ (M.frameLogical *ᵥ g) = 0 := by
    rw [← hg, sum_dotProduct]
    simp only [smul_eq_mul, dotProduct, productValues, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.smul_apply, Finset.mul_sum, mul_assoc]
    rfl
  rw [mulVec_add, dotProduct_add, mulVec_mulVec]
  change _ + (∑ i, a i • W i) ⬝ᵥ (M.frameLogical *ᵥ g) = _
  rw [this, add_zero]

/-- Fibres of a surjective linear map onto `Fin r → F₂` all have `|G → F₂| / 2^r` elements. -/
theorem card_fiber_mul_two_pow {r : ℕ} (φ : (G → F2) →ₗ[F2] (Fin r → F2))
    (hφ : Function.Surjective φ) (b : Fin r → F2) :
    #{g | φ g = b} * 2 ^ r = Fintype.card (G → F2) := by
  have hall : ∀ b', #{g | φ g = b'} = #{g | φ g = b} := fun b' =>
    AddMonoidHom.card_fiber_eq_of_mem_range φ.toAddMonoidHom (hφ b') (hφ b)
  have htot : Fintype.card (G → F2) = ∑ b' : Fin r → F2, #{g | φ g = b'} := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [htot, Finset.sum_congr rfl fun b' _ => hall b', Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Cain et al., arXiv:2505.13587v2, Lemma *complete basis of measurements*.** The reliable
parities have a complement `C` such that, for any basis `W` of `C`, the reliable parities together
with `W` span all products of logical outputs (`IsCompl`, the full rank of the matrix `V`), the
reliable parities are deterministic, and the values of the products `W` on the ideal outputs are
independent and uniformly random: every pattern `b` occurs for exactly a fraction `2^{-r}` of the
frame variables. -/
theorem exists_complete_basis :
    ∃ C : Submodule F2 (Out → F2), IsCompl M.reliable C ∧
      (∀ c ∈ M.reliable, ∀ g : G → F2,
        c ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ g)) = c ⬝ᵥ (M.out *ᵥ M.ref)) ∧
      ∀ {r : ℕ} (W : Module.Basis (Fin r) F2 C) (b : Fin r → F2),
        #{g : G → F2 | ∀ i, (W i : Out → F2) ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ g)) = b i} *
          2 ^ r = Fintype.card (G → F2) := by
  obtain ⟨C, hC⟩ := M.reliable.exists_isCompl
  refine ⟨C, hC, fun c hc g => (M.mem_reliable_iff_const c).1 hc g, ?_⟩
  intro r W b
  set Wv : Fin r → Out → F2 := fun i => (W i : Out → F2)
  have hWv : LinearIndependent F2 Wv :=
    W.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  have hdisj : ∀ a : Fin r → F2, ∑ i, a i • Wv i ∈ M.reliable → a = 0 := by
    intro a ha
    have hmemC : ∑ i, a i • Wv i ∈ C :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (W i).property
    have h0 : ∑ i, a i • Wv i = 0 := by
      have := hC.disjoint
      rw [Submodule.disjoint_def] at this
      exact this _ ha hmemC
    exact funext ((Fintype.linearIndependent_iff.1 hWv) a h0)
  have hsurj := M.productValues_surjective Wv hdisj
  set b' : Fin r → F2 := fun i => b i + Wv i ⬝ᵥ (M.out *ᵥ M.ref)
  have hset : (univ.filter fun g : G → F2 =>
      ∀ i, Wv i ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ g)) = b i) =
      univ.filter fun g => M.productValues Wv g = b' := by
    ext g
    simp only [mem_filter, mem_univ, true_and]
    have hval : ∀ i, Wv i ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ g)) =
        Wv i ⬝ᵥ (M.out *ᵥ M.ref) + M.productValues Wv g i := by
      intro i
      simp [productValues, mulVec_add, dotProduct_add, frameLogical, mulVec_mulVec]
    constructor
    · intro h
      funext i
      simp only [b']
      rw [← h i, hval]
      linear_combination -(F2.add_self (Wv i ⬝ᵥ (M.out *ᵥ M.ref)))
    · intro h i
      rw [hval, h]
      simp only [b']
      linear_combination F2.add_self (Wv i ⬝ᵥ (M.out *ᵥ M.ref))
  change #(univ.filter fun g : G → F2 =>
      ∀ i, Wv i ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ g)) = b i) * 2 ^ r = _
  rw [hset]
  exact card_fiber_mul_two_pow _ hsurj b'

end RecordModel

/-! ### The consistency step -/

section Consistency

variable {N : ℕ} {G : Type*} [Fintype G]

/-- `u` and `v` agree on the first `j` logical measurements. -/
def AgreeBelow (j : ℕ) (u v : Fin N → F2) : Prop :=
  ∀ i : Fin N, i.val < j → u i = v i

/-- **The consistency step** (Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy*,
step 2). Given the stage outputs `b1 j` (the partial decoding of stage `j`, all `N` logical
outputs), stage `j + 1` solves `(Λ g)_{<j} = (b1 (j+1) + b_j)_{<j}` and commits
`b_{j+1} = b1 (j+1) + Λ g`; `none` is a heralded failure (abort). -/
noncomputable def commit (Λ : Matrix (Fin N) G F2) (b1 : ℕ → Fin N → F2) :
    ℕ → Option (Fin N → F2)
  | 0 => some (b1 0)
  | j + 1 => (commit Λ b1 j).bind fun bj =>
      open Classical in
      if h : ∃ g, AgreeBelow j (Λ *ᵥ g) (b1 (j + 1) + bj) then
        some (b1 (j + 1) + Λ *ᵥ h.choose)
      else none

/-- **Zhou et al., arXiv:2406.17653v2, SI Lemma *logical_error_weight* (non-adaptive form).**
Let `o` be the true ideal outputs. If, for every stage `j ≤ n`, the partial decoding `b1 j` agrees
with `o` up to a frame image on the first `j` measurements, then no stage up to `n` aborts, the
committed outputs `b_n` agree with `o` up to a frame image on the first `n` measurements, and
committing stage `j + 1` does not change the values committed at stage `j`. -/
theorem commit_spec (Λ : Matrix (Fin N) G F2) (b1 : ℕ → Fin N → F2) (o : Fin N → F2) (n : ℕ)
    (hstage : ∀ j ≤ n, ∃ h, AgreeBelow j (b1 j) (o + Λ *ᵥ h)) :
    ∃ bn, commit Λ b1 n = some bn ∧ ∃ h, AgreeBelow n bn (o + Λ *ᵥ h) := by
  induction n with
  | zero =>
    obtain ⟨h, hh⟩ := hstage 0 le_rfl
    exact ⟨b1 0, rfl, h, hh⟩
  | succ n ih =>
    obtain ⟨bn, hbn, h', hh'⟩ := ih fun j hj => hstage j (by omega)
    obtain ⟨hj, hhj⟩ := hstage (n + 1) le_rfl
    have hsolv : ∃ g, AgreeBelow n (Λ *ᵥ g) (b1 (n + 1) + bn) := by
      refine ⟨hj + h', fun i hi => ?_⟩
      rw [Pi.add_apply, hhj i (by omega), hh' i hi, mulVec_add]
      simp only [Pi.add_apply]
      linear_combination -(F2.add_self (o i))
    classical
    refine ⟨b1 (n + 1) + Λ *ᵥ hsolv.choose, ?_, hj + hsolv.choose, fun i hi => ?_⟩
    · simp only [commit, hbn, Option.bind_some]
      simp [hsolv]
    · simp only [Pi.add_apply, mulVec_add]
      rw [hhj i hi]
      simp only [Pi.add_apply]
      ring

/-- Committing never changes values committed at an earlier stage: if stage `j + 1` does not
abort, its committed outputs agree with those of stage `j` on the first `j` measurements. -/
theorem commit_succ_agree (Λ : Matrix (Fin N) G F2) (b1 : ℕ → Fin N → F2) (j : ℕ)
    {bj bj' : Fin N → F2} (hj : commit Λ b1 j = some bj) (hj' : commit Λ b1 (j + 1) = some bj') :
    AgreeBelow j bj' bj := by
  classical
  simp only [commit, hj, Option.bind_some] at hj'
  split_ifs at hj' with hsolv
  · cases hj'
    intro i hi
    have := hsolv.choose_spec i hi
    simp only [Pi.add_apply] at this ⊢
    rw [this, ← add_assoc, F2.add_self, zero_add]

/-- If every stage `j ≤ N` is correct up to a frame image on its first `j` measurements, the
procedure does not abort and the final committed outputs are the true outputs plus a frame
image `Λ h` (on all `N` measurements). -/
theorem commit_eq_some_of_forall (Λ : Matrix (Fin N) G F2) (b1 : ℕ → Fin N → F2)
    (o : Fin N → F2) (hstage : ∀ j ≤ N, ∃ h, AgreeBelow j (b1 j) (o + Λ *ᵥ h)) :
    ∃ h, commit Λ b1 N = some (o + Λ *ᵥ h) := by
  obtain ⟨bN, hbN, h, hh⟩ := commit_spec Λ b1 o N hstage
  exact ⟨h, by rw [hbN]; congr 1; funext i; exact hh i i.isLt⟩

end Consistency

end AFT
