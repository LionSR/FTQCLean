/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryProbeMath
import FTQCLean.FT.AharonovBenOr.PrivateFlagControl

/-!
# Physical head of the five-block factory

All five resources come from the systematic native zero preparation.
The two transversal SUMs collect the second and fourth probe words.
The first and third blocks then undergo the literal weighted rotations.
-/

open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes
open scoped Kronecker

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

abbrev Spectators (R I : Type) (p : ℕ) := (R × Word I p) × Word I p
abbrev Head (R I : Type) (p : ℕ) := PrivateRejectionFlags.ControlInput (Spectators R I p) I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq (PrivateRejectionFlags.LiveData (Spectators R I p) I p) :=
  inferInstance
local instance : DecidableEq (Head R I p) := inferInstance

/-- Tensor product amplitudes in the physical order of the prepared
private flag control. The five arguments are in block number order. -/
def headTensor (ψ : R → ℂ) (a b c d e : Word I p → ℂ) (t : Head R I p) : ℂ :=
  ψ t.1.1.1.1.1 * a t.1.1.2 * b t.1.1.1.1.2 * c t.1.2 * d t.2 * e t.1.1.1.2

private def firstSecond : Head R I p ≃ (Word I p × Word I p) ×
    (((R × Word I p) × Word I p) × Word I p) where
  toFun
    | (((((r, b), e), a), c), d) => ((a, b), (((r, e), c), d))
  invFun
    | ((a, b), (((r, e), c), d)) => (((((r, b), e), a), c), d)
  left_inv _ := rfl
  right_inv _ := rfl

private def thirdFourth : Head R I p ≃ (Word I p × Word I p) ×
    (Spectators R I p × Word I p) where
  toFun
    | (((s, a), c), d) => ((c, d), (s, a))
  invFun
    | ((c, d), (s, a)) => (((s, a), c), d)
  left_inv _ := rfl
  right_inv _ := rfl

private def firstThird : Head R I p ≃ (Word I p × Word I p) ×
    (Spectators R I p × Word I p) where
  toFun
    | (((s, a), c), d) => ((a, c), (s, d))
  invFun
    | ((a, c), (s, d)) => (((s, a), c), d)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def sum12 : Matrix (Head R I p) (Head R I p) ℂ :=
  lift (pairSUM p) (firstSecond p) (firstSecond p)

noncomputable def sum34 : Matrix (Head R I p) (Head R I p) ℂ :=
  lift (pairSUM p) (thirdFourth p) (thirdFourth p)

noncomputable def rotate13 (c : I → (ZMod p)ˣ) : Matrix (Head R I p) (Head R I p) ℂ :=
  lift ((weightedFourierCircuit p c).op ⊗ₖ (weightedFourierCircuit p c).op)
    (firstThird p) (firstThird p)

variable [Fintype R]

theorem sum12_tensor (C : AddSubgroup (Word I p)) (ψ : R → ℂ)
    (a c d e : Word I p → ℂ) (ha : ∀ x ∉ C, a x = 0) :
    sum12 p *ᵥ headTensor p ψ a (syndromeTarget C) c d e =
      headTensor p ψ a (syndromeTarget C) c d e := by
  have hPair : pairSUM p *ᵥ (fun z => a z.1 * syndromeTarget C z.2) =
      fun z => a z.1 * syndromeTarget C z.2 := by
    simpa only [shifted_zero] using pairSUM_product p C 0 a ha
  have hProduct : headTensor p ψ a (syndromeTarget C) c d e =
      fun t => (a (firstSecond p t).1.1 * syndromeTarget C (firstSecond p t).1.2) *
        (ψ (firstSecond p t).2.1.1.1 * e (firstSecond p t).2.1.1.2 *
          c (firstSecond p t).2.1.2 * d (firstSecond p t).2.2) := by
    funext t
    dsimp [headTensor, firstSecond]
    ring
  rw [sum12, hProduct, lift_mulVec (pairSUM p) (firstSecond (R := R) p) (firstSecond p)
      (fun z => a z.1 * syndromeTarget C z.2)
    (fun z => ψ z.1.1.1 * e z.1.1.2 * c z.1.2 * d z.2), hPair]

/-- Fixing the actual second word after the first SUM leaves the
corresponding conditional first ket. The slices are summed coherently. -/
theorem sum12_tensor_slices (ψ : R → ℂ) (a β c d e : Word I p → ℂ) :
    sum12 p *ᵥ headTensor p ψ a β c d e =
      ∑ w : Word I p,
        headTensor p ψ (fun z => a z * β (w - z)) (Pi.single w 1) c d e := by
  have hProduct : headTensor p ψ a β c d e =
      fun t => (a (firstSecond p t).1.1 * β (firstSecond p t).1.2) *
        (ψ (firstSecond p t).2.1.1.1 * e (firstSecond p t).2.1.1.2 *
          c (firstSecond p t).2.1.2 * d (firstSecond p t).2.2) := by
    funext t
    dsimp [headTensor, firstSecond]
    ring
  rw [sum12, hProduct, lift_mulVec (pairSUM p) (firstSecond (R := R) p) (firstSecond p)
      (fun z => a z.1 * β z.2) (fun z => ψ z.1.1.1 * e z.1.1.2 * c z.1.2 * d z.2),
    pairSUM_eq, forwardMatrix_mulVec]
  funext ⟨⟨⟨⟨⟨r, b⟩, v⟩, x⟩, y⟩, w⟩
  change a x * β (b - x) * (ψ r * e v * c y * d w) =
    (∑ j : Word I p, headTensor p ψ (fun z => a z * β (j - z)) (Pi.single j 1) c d e)
      (((((r, b), v), x), y), w)
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp only [headTensor, Pi.single_eq_same, mul_one]
    ring
  · intro j _ hj
    simp [headTensor, Pi.single_eq_of_ne hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem sum34_tensor (C : AddSubgroup (Word I p)) (u : Word I p)
    (ψ : R → ℂ) (a b c e : Word I p → ℂ) (hc : ∀ x ∉ C, c x = 0) :
    sum34 p *ᵥ headTensor p ψ a b c (shifted p C u) e =
      headTensor p ψ a b c (shifted p C u) e := by
  have hProduct : headTensor p ψ a b c (shifted p C u) e =
      fun t => (c (thirdFourth p t).1.1 * shifted p C u (thirdFourth p t).1.2) *
        (ψ (thirdFourth p t).2.1.1.1 * b (thirdFourth p t).2.1.1.2 *
          e (thirdFourth p t).2.1.2 * a (thirdFourth p t).2.2) := by
    funext t
    dsimp [headTensor, thirdFourth]
    ring
  rw [sum34, hProduct, lift_mulVec (pairSUM p) (thirdFourth (R := R) p) (thirdFourth p)
      (fun z => c z.1 * shifted p C u z.2)
    (fun z => ψ z.1.1.1 * b z.1.1.2 * e z.1.2 * a z.2), pairSUM_product p C u c hc]

/-- Exact fourth-word slices after the native third-to-fourth SUM.
The slice is retained coherently as a basis vector of block four. -/
theorem sum34_tensor_slices (ψ : R → ℂ) (a b c β e : Word I p → ℂ) :
    sum34 p *ᵥ headTensor p ψ a b c β e =
      ∑ w : Word I p,
        headTensor p ψ a b (fun z => c z * β (w - z)) (Pi.single w 1) e := by
  have hProduct : headTensor p ψ a b c β e =
      fun t => (c (thirdFourth p t).1.1 * β (thirdFourth p t).1.2) *
        (ψ (thirdFourth p t).2.1.1.1 * b (thirdFourth p t).2.1.1.2 *
          e (thirdFourth p t).2.1.2 * a (thirdFourth p t).2.2) := by
    funext t
    dsimp [headTensor, thirdFourth]
    ring
  rw [sum34, hProduct, lift_mulVec (pairSUM p) (thirdFourth (R := R) p) (thirdFourth p)
      (fun z => c z.1 * β z.2)
      (fun z => ψ z.1.1.1 * b z.1.1.2 * e z.1.2 * a z.2),
    pairSUM_eq, forwardMatrix_mulVec]
  funext ⟨⟨⟨s, x⟩, y⟩, w⟩
  change c y * β (w - y) * (ψ s.1.1 * b s.1.2 * e s.2 * a x) =
    (∑ j : Word I p, headTensor p ψ a b (fun z => c z * β (j - z)) (Pi.single j 1) e)
      (((s, x), y), w)
  rw [Finset.sum_apply, Finset.sum_eq_single w]
  · simp only [headTensor, Pi.single_eq_same, mul_one]
    ring
  · intro j _ hj
    simp [headTensor, Pi.single_eq_of_ne hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem rotate13_tensor (w : I → (ZMod p)ˣ) (ψ : R → ℂ) (a b c d e : Word I p → ℂ) :
    rotate13 p w *ᵥ headTensor p ψ a b c d e =
      headTensor p ψ ((weightedFourierCircuit p w).op *ᵥ a) b
        ((weightedFourierCircuit p w).op *ᵥ c) d e := by
  have hProduct : headTensor p ψ a b c d e =
      fun t => (a (firstThird p t).1.1 * c (firstThird p t).1.2) *
        (ψ (firstThird p t).2.1.1.1 * b (firstThird p t).2.1.1.2 *
          e (firstThird p t).2.1.2 * d (firstThird p t).2.2) := by
    funext t
    dsimp [headTensor, firstThird]
    ring
  rw [rotate13, hProduct,
    lift_mulVec ((weightedFourierCircuit p w).op ⊗ₖ (weightedFourierCircuit p w).op)
      (firstThird (R := R) p) (firstThird p) (fun z => a z.1 * c z.2)
    (fun z => ψ z.1.1.1 * b z.1.1.2 * e z.1.2 * d z.2),
    show (fun z : Word I p × Word I p => a z.1 * c z.2) = Matrix.vecKronecker a c from rfl,
    Matrix.kronecker_mulVec_vecKronecker]
  funext t
  dsimp [firstThird, headTensor]
  ring

variable {d : ℕ}

/-- Attach four native resources and a physically supplied fourth ket.
The arbitrary reference is carried by the identity matrix. -/
noncomputable def attachHeadWithFourth (R : Type) [DecidableEq R] (α : Word I p)
    (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (b : Word I p → ℂ) :
    Matrix (Head R I p) R ℂ :=
  let a : Word I p → ℂ := fun x => FifthPreparation.preparationOp p α hα h₀ e x 0
  fun t r => headTensor p (fun s => if s = r then 1 else 0) a a a b a t

/-- The fourth resource has an optional late X word, applied after
native preparation and before the third-to-fourth SUM. -/
noncomputable def attachHead (R : Type) [DecidableEq R] (α : Word I p)
    (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (u : Word I p) :
    Matrix (Head R I p) R ℂ :=
  attachHeadWithFourth p R α hα h₀ e
    (forwardMatrix (Equiv.addRight u) *ᵥ fun x => FifthPreparation.preparationOp p α hα h₀ e x 0)

/-- Attaching a physical fourth ket is the identity on every live
reference amplitude and prepares the other four resources natively. -/
theorem attachHeadWithFourth_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (β : Word I p → ℂ) (ψ : R → ℂ) :
    attachHeadWithFourth p R α hα h₀ e β *ᵥ ψ =
      let a := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
      headTensor p ψ a a a β a := by
  have hket : (fun x => FifthPreparation.preparationOp p α hα h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero, polynomialLabelKet,
      show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]
  rw [attachHeadWithFourth, hket]
  funext t
  simp only [Matrix.mulVec, dotProduct, headTensor]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem attachHead_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (u : Word I p) (ψ : R → ℂ) :
    attachHead p R α hα h₀ e u *ᵥ ψ =
      let C := (zeroLabelCode α h₀ d).toAddSubgroup
      let a := syndromeTarget C
      headTensor p ψ a a a (shifted p C u) a := by
  have hket : (fun x => FifthPreparation.preparationOp p α hα h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero, polynomialLabelKet,
      show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  have hs : (fun x => syndromeTarget C ((Equiv.addRight u).symm x)) = shifted p C u := by
    funext x
    change syndromeTarget C ((Equiv.addRight u).symm x) = syndromeTarget C (x - u)
    rw [Equiv.addRight_symm_apply, sub_eq_add_neg]
  rw [attachHead, hket, attachHeadWithFourth_mulVec, forwardMatrix_mulVec, hs]

/-- Literal order of the four-register probe head, with the fifth block
carried as a spectator after its preparation. -/
noncomputable def nativeHead (R : Type) [Fintype R] [DecidableEq R] (α : Word I p)
    (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (u : Word I p) :
    Matrix (Head R I p) R ℂ :=
  rotate13 p (polynomialFourierWeights p α hα h₀) *
    (sum34 p * (sum12 p * attachHead p R α hα h₀ e u))

theorem nativeHead_mulVec_of_lt (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (u : Word I p) (ψ : R → ℂ) :
    nativeHead p R α hα h₀ e u *ᵥ ψ =
      let C := (zeroLabelCode α h₀ d).toAddSubgroup
      let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (shifted p C u) (syndromeTarget C) := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  have hs (x : Word I p) (hx : x ∉ C) : syndromeTarget C x = 0 := ite_eq_right hx
  have hFourier :
      (weightedFourierCircuit p (polynomialFourierWeights p α hα h₀)).op *ᵥ syndromeTarget C =
        syndromeTarget (reedSolomon α (Fintype.card I - d)).toAddSubgroup := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_target α hα h₀ hd
  rw [nativeHead, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    attachHead_mulVec, sum12_tensor p C _ _ _ _ _ hs, sum34_tensor p C _ _ _ _ _ _ hs,
    rotate13_tensor]
  rw [hFourier]

theorem nativeHead_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u : Word I p) (ψ : R → ℂ) :
    nativeHead p R α hα h₀ e u *ᵥ ψ =
      let C := (zeroLabelCode α h₀ d).toAddSubgroup
      let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (shifted p C u) (syndromeTarget C) := by
  have h := nativeHead_mulVec_of_lt p α hα h₀ e (by omega) u ψ
  rw [show Fintype.card I - d = 2 * d + 1 by omega] at h
  exact h

section ByCoordinate

local notation "Dit" => ZMod p
local notation "Pair" => Dit × Dit
local notation "Cell" => Pair × Pair
local notation "Word" => FactoryProbes.Word I p

/-- Group the four interacted block dits at each coordinate. The live
reference and spare fifth block stay in an independent register. -/
def headByCoordinate : Head R I p ≃ (I → Cell) × (R × Word) where
  toFun
    | (((((r, b), e), a), c), d) => (fun i => ((a i, b i), (c i, d i)), (r, e))
  invFun
    | (g, (r, e)) => (((((r, fun i => (g i).1.2), e), fun i => (g i).1.1),
        fun i => (g i).2.1), fun i => (g i).2.2)
  left_inv _ := rfl
  right_inv t := by
    obtain ⟨g, ⟨r, e⟩⟩ := t
    exact Prod.ext (funext fun i => by obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g i; rfl) rfl

/-- Act on the four active words in coordinate order, keeping the
reference and spare word fixed. -/
noncomputable def headCoordinateOp (A : Matrix (I → Cell) (I → Cell) ℂ) :
    Matrix (Head R I p) (Head R I p) ℂ :=
  lift A (headByCoordinate p) (headByCoordinate p)

theorem headCoordinateOp_mul (A B : Matrix (I → Cell) (I → Cell) ℂ) :
    headCoordinateOp p (R := R) (A * B) = headCoordinateOp p A * headCoordinateOp p B :=
  lift_mul A B (headByCoordinate p)

/-- The native computational SUM on the two dits of one coordinate. -/
noncomputable def ditSUM : Matrix Pair Pair ℂ :=
  Qudit.permMatrix (controlledAdd (id : Dit → Dit))

theorem ditSUM_unitary : ditSUM p ∈ Matrix.unitaryGroup Pair ℂ :=
  Qudit.permMatrix_mem_unitaryGroup _

private theorem pairSUM_entry_product (a b c e : Word) :
    pairSUM p (a, b) (c, e) = ∏ i, ditSUM p (a i, b i) (c i, e i) := by
  rw [pairSUM_eq, ditSUM]
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, Qudit.permMatrix_apply,
    controlledAdd_apply, id_eq, Prod.mk.injEq, Fintype.prod_boole]
  apply ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro h i
    exact ⟨congrFun h.1 i, congrFun h.2 i⟩
  · intro h
    exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩

private theorem identity_pair_entry {A B : Type} [DecidableEq A] [DecidableEq B]
    (a c : A) (b e : B) : (1 : Matrix (A × B) (A × B) ℂ) (a, b) (c, e) =
      (1 : Matrix A A ℂ) a c * (1 : Matrix B B ℂ) b e := by
  by_cases h₁ : a = c <;> by_cases h₂ : b = e <;> simp [Matrix.one_apply, h₁, h₂]

omit [DecidableEq I] [Fact p.Prime] in
private theorem identity_word_entry (a b : Word) :
    (1 : Matrix Word Word ℂ) a b = ∏ i, (1 : Matrix Dit Dit ℂ) (a i) (b i) := by
  rw [← Matrix.piKronecker_one]
  rfl

omit [Fintype R] in
/-- Exact regrouping of the original two-port native SUM layer. -/
theorem sum12_coordinate : sum12 p (R := R) = headCoordinateOp p
    (Matrix.piKronecker fun _ : I => ditSUM p ⊗ₖ (1 : Matrix Pair Pair ℂ)) := by
  ext ⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, c⟩, d⟩ ⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, c'⟩, d'⟩
  rw [sum12, headCoordinateOp]
  simp only [lift, Matrix.submatrix_apply, Matrix.kronecker_apply, firstSecond, headByCoordinate,
    Equiv.coe_fn_mk, Matrix.piKronecker_apply]
  rw [pairSUM_entry_product, identity_pair_entry, identity_pair_entry,
    identity_word_entry p c c', identity_word_entry p d d']
  simp only [identity_pair_entry, Finset.prod_mul_distrib]
  ring

omit [Fintype R] in
/-- Exact regrouping of the native SUM from block three to block four. -/
theorem sum34_coordinate : sum34 p (R := R) = headCoordinateOp p
    (Matrix.piKronecker fun _ : I => (1 : Matrix Pair Pair ℂ) ⊗ₖ ditSUM p) := by
  ext ⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, c⟩, d⟩ ⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, c'⟩, d'⟩
  rw [sum34, headCoordinateOp]
  simp only [lift, Matrix.submatrix_apply, Matrix.kronecker_apply, thirdFourth, headByCoordinate,
    Equiv.coe_fn_mk, Matrix.piKronecker_apply]
  rw [pairSUM_entry_product, identity_pair_entry, identity_pair_entry, identity_pair_entry,
    identity_word_entry p a a', identity_word_entry p b b']
  simp only [identity_pair_entry, Finset.prod_mul_distrib]
  ring

omit [Fintype R] in
/-- Exact regrouping of the two native rotations. Each factor acts on
its own dit and leaves the other two active block dits unchanged. -/
theorem rotate13_coordinate (c : I → (ZMod p)ˣ) : rotate13 (R := R) p c =
    headCoordinateOp p (Matrix.piKronecker fun i =>
      (weightedFourier p (c i) ⊗ₖ (1 : Matrix Dit Dit ℂ)) ⊗ₖ
        (weightedFourier p (c i) ⊗ₖ (1 : Matrix Dit Dit ℂ))) := by
  ext ⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, v⟩, d⟩ ⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, v'⟩, d'⟩
  rw [rotate13, headCoordinateOp]
  simp only [lift, Matrix.submatrix_apply, Matrix.kronecker_apply, firstThird, headByCoordinate,
    Equiv.coe_fn_mk, Matrix.piKronecker_apply]
  simp only [weightedFourierCircuit, QuantumCircuit.UnitaryCircuit.op_onsite]
  rw [identity_pair_entry, identity_pair_entry, identity_pair_entry,
    identity_word_entry p b b', identity_word_entry p d d']
  simp only [Matrix.piKronecker_apply, Finset.prod_mul_distrib, identity_pair_entry]
  ring

end ByCoordinate

end FTQCLean.AharonovBenOr.PreparedFactory
