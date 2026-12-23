/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabGates
import FTQCLean.FT.MFGeneral.KitEC
/-!
# The blocks of the gadgets of a stabilizer code (Sections 10.2 and 15.3.1)

Gottesman, Sections 10.2 and 15.3.1. A block of the gadgets of a stabilizer code with one logical
qubit consists of a data block and an ancilla block of the code, one cat qubit for every qubit of
these blocks, and one more ancilla. It is a code for one qubit: the syndrome register consists of
the syndromes of the two blocks, the logical value of the ancilla block and the values of the
other ancillas. The `r`-filter accepts the syndromes for which the operators of the table have
total weight at most `r`.

## Main statements

* `lay`: the code of a block; `lpass`: its filters.
* `wB`, `wA`: the wires of the blocks of a gadget and of one block.
* `ket_eq_encCol`, `ket_eq_enc1`: the encoded basis states of the gadgets are those of the code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.8, 10.10, 10.11, Section 15.3.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire KitCode

/-- The ancilla qubits of a block that are not in a block of the code. -/
abbrev Anc (ι : Type) : Type := (Fin 2 × ι) ⊕ Unit

/-- **The qubits of a block**: the data block and the ancilla block of the code, and the other
ancillas. -/
abbrev LA (ι : Type) : Type := (Fin 2 × ι) ⊕ Anc ι

/-- **The syndrome register of a block.** -/
abbrev LR (κ ι : Type) : Type := (Fin 2 → κ → F2) × F2 × (Anc ι → F2)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} (F : S.Frame Unit κ)
  (z₀ : F.toLogicalFrame.ZeroState)

/-- The entries of the encoder of a block. -/
noncomputable def lcol (ρ : LR κ ι) (q : LA ι → F2) (a : F2) : ℂ :=
  enc₁ F z₀ (ρ.1 0) (fun i => q (.inl (0, i))) a *
    (enc₁ F z₀ (ρ.1 1) (fun i => q (.inl (1, i))) ρ.2.1 *
      if (fun v => q (.inr v)) = ρ.2.2 then 1 else 0)

section Code

variable [Fintype κ] [DecidableEq κ]

/-- **The filters**: the operators of the table for the syndromes have total weight at most
`r`. -/
def lpass (r : ℕ) (ρ : LR κ ι) : Prop := (errC F ρ.1).weight ≤ r

/-- The filters are decidable. -/
instance (r : ℕ) (ρ : LR κ ι) : Decidable (lpass F r ρ) := Nat.decLe _ _

/-- The coordinates of the encoder. -/
abbrev LI (κ ι : Type) : Type :=
  ((Unit → F2) × (κ → F2)) × (((Unit → F2) × (κ → F2)) × (Anc ι → F2))

omit [DecidableEq κ] in
/-- The coordinates of the encoder have decidable equality. -/
instance instDecidableEqLI : DecidableEq (LI κ ι) := instDecidableEqProd

omit [DecidableEq κ] in
/-- The syndromes have decidable equality. -/
instance instDecidableEqLR : DecidableEq (LR κ ι) := instDecidableEqProd

omit [DecidableEq κ] in
/-- The coordinates of the decoder have decidable equality. -/
instance instDecidableEqLD : DecidableEq (F2 × LR κ ι) := instDecidableEqProd

/-- The coordinates of the decoder. -/
def lf : F2 × LR κ ι ≃ LI κ ι where
  toFun u := ((fun _ => u.1, u.2.1 0), ((fun _ => u.2.2.1, u.2.1 1), u.2.2.2))
  invFun v := (v.1.1 (), (![v.1.2, v.2.1.2], v.2.1.1 (), v.2.2))
  left_inv u := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- The coordinates of the qubits of a block. -/
def lg : (LA ι → F2) ≃ (ι → F2) × ((ι → F2) × (Anc ι → F2)) where
  toFun q := (fun i => q (.inl (0, i)), (fun i => q (.inl (1, i)), fun v => q (.inr v)))
  invFun v := Sum.elim (fun p => (![v.1, v.2.1] : Fin 2 → ι → F2) p.1 p.2) v.2.2
  left_inv q := by
    funext v
    rcases v with ⟨i, j⟩ | v
    · fin_cases i <;> rfl
    · rfl
  right_inv _ := rfl

/-- The encoder of a block as a tensor product. -/
noncomputable def lW : Matrix ((ι → F2) × ((ι → F2) × (Anc ι → F2))) (LI κ ι) ℂ :=
  F.embed z₀ ⊗ₖ (F.embed z₀ ⊗ₖ (1 : Matrix (Anc ι → F2) (Anc ι → F2) ℂ))

omit [DecidableEq κ] in
/-- The encoder is an isometry. -/
theorem lW_isometry : (lW F z₀)ᴴ * lW F z₀ = 1 := by
  rw [lW, conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, F.conjTranspose_embed_mul_embed, conjTranspose_one, Matrix.one_mul,
    one_kronecker_one, one_kronecker_one]

/-- The encoder is onto. -/
theorem lW_unitary : lW F z₀ * (lW F z₀)ᴴ = 1 := by
  rw [lW, conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, F.embed_mul_conjTranspose, conjTranspose_one, Matrix.one_mul,
    one_kronecker_one, one_kronecker_one]

/-- **The code of a block** (Gottesman, Definitions 10.8, 10.9). -/
noncomputable def lay : BlockCode (LA ι → F2) F2 (LR κ ι) where
  D := (lW F z₀)ᴴ.submatrix lf lg
  D_isometry := by
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose, submatrix_mul_equiv, lW_unitary,
      submatrix_one_equiv]
  D_unitary := by
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose, submatrix_mul_equiv, lW_isometry,
      submatrix_one_equiv]
  filt r := diagonal fun ρ => if lpass F r ρ then 1 else 0
  filt_isHermitian r := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1
    funext ρ
    rw [Pi.star_apply]
    split_ifs
    · exact star_one ℂ
    · exact star_zero ℂ
  filt_mono r r' h := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext ρ
    by_cases h1 : lpass F r ρ
    · have h2 : lpass F r' ρ := le_trans h1 h
      rw [ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right h1, mul_zero]
  zero := 0
  filt_zero r := by
    have h : lpass F r 0 := by
      have h1 : (errC F (0 : LR κ ι).1).weight = 0 := by
        rw [weight_errC]
        refine sum_eq_zero fun b _ => ?_
        change (F.dec 0).weight = 0
        rw [F.dec_zero, GenPauli.weight_one]
      exact h1.le.trans (Nat.zero_le r)
    funext ρ
    rw [mulVec_diagonal]
    by_cases h1 : ρ = 0
    · rw [h1, ite_eq_left h, one_mul]
    · rw [Pi.single_eq_of_ne h1, mul_zero]

/-- The entries of the decoder. -/
theorem lay_D_apply (a : F2) (ρ : LR κ ι) (q : LA ι → F2) :
    (lay F z₀).D (a, ρ) q = star (lcol F z₀ ρ q a) := by
  change star (F.embed z₀ _ _ * (F.embed z₀ _ _ * (1 : Matrix (Anc ι → F2) _ ℂ) _ _)) = _
  rw [Matrix.one_apply]
  rfl

end Code

/-! ### The wires -/

/-- **The wires of the blocks `e n` of a gadget**; the check ancilla is that of the block
`n₀`. -/
def wB {N B : Type} (e : N ↪ B) (n₀ : N) :
    ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ B × LA ι where
  toFun
    | .inl p => (e p.1.2, .inl (p.1.1, p.2))
    | .inr (.inl p) => (e p.1.2, .inr (.inl (p.1.1, p.2)))
    | .inr (.inr ()) => (e n₀, .inr (.inr ()))
  inj' x y h := by
    rcases x with ⟨⟨j, n⟩, i⟩ | ⟨⟨j, n⟩, i⟩ | ⟨⟩ <;>
      rcases y with ⟨⟨j', n'⟩, i'⟩ | ⟨⟨j', n'⟩, i'⟩ | ⟨⟩
    all_goals simp only [Prod.mk.injEq, reduceCtorEq, and_false, Sum.inl.injEq, Sum.inr.injEq,
      e.injective.eq_iff] at h ⊢
    all_goals exact ⟨⟨h.2.1, h.1⟩, h.2.2⟩

/-- **The wires of one block.** -/
def wA : ((Fin 2 × Unit) × ι) ⊕ ((Fin 2 × Unit) × ι) ⊕ Unit ↪ LA ι where
  toFun
    | .inl p => .inl (p.1.1, p.2)
    | .inr (.inl p) => .inr (.inl (p.1.1, p.2))
    | .inr (.inr ()) => .inr (.inr ())
  inj' x y h := by
    rcases x with ⟨⟨j, ⟨⟩⟩, i⟩ | ⟨⟨j, ⟨⟩⟩, i⟩ | ⟨⟩ <;>
      rcases y with ⟨⟨j', ⟨⟩⟩, i'⟩ | ⟨⟨j', ⟨⟩⟩, i'⟩ | ⟨⟩
    all_goals simp only [Prod.mk.injEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      and_true] at h ⊢
    all_goals exact h

/-! ### The encoded basis states -/

section Enc

/-- The data and the ancillas in a basis state, applied to the right of an encoder. -/
theorem mul_iot_apply {X N : Type} [Fintype N] [DecidableEq N]
    (G : Matrix X (Fin 2 × N → F2) ℂ) (x : N → F2) (q : X) (a : N → F2) :
    (G * iot x) q a = G q (pr a x) := by
  rw [Matrix.mul_apply, sum_eq_single (pr a x)]
  · rw [iot, of_apply, ite_eq_left rfl, mul_one]
  · intro c _ hc
    rw [iot, of_apply, ite_eq_right hc, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- The change of the labels of one qubit. -/
def tr₁ : Matrix (Unit → F2) F2 ℂ := Matrix.of fun a b => if a = fun _ => b then 1 else 0

/-- The product with the change of labels on the right. -/
theorem mul_tr₁ {X : Type} (G : Matrix X (Unit → F2) ℂ) (q : X) (b : F2) :
    (G * tr₁) q b = G q fun _ => b := by
  rw [Matrix.mul_apply, sum_eq_single fun _ => b]
  · rw [tr₁, of_apply, ite_eq_left rfl, mul_one]
  · intro c _ hc
    rw [tr₁, of_apply, ite_eq_right hc, mul_zero]
  · exact fun h => absurd (mem_univ _) h

variable [Fintype κ] [DecidableEq κ]

/-- **The encoded basis states of one block.** -/
theorem ket_eq_enc1 (y : LA ι → F2) (σ : Fin 2 × Unit → κ → F2) (x : Unit → F2) :
    ket (dW wA) y (encP F z₀ σ * (iot x * tr₁)) =
      enc1 (lay F z₀) (fun j => σ (j, ()), x (), fun v => y (.inr v)) := by
  classical
  ext q l
  rw [ket_apply, enc1, of_apply, lay_D_apply, star_star, ← Matrix.mul_assoc, mul_tr₁,
    mul_iot_apply]
  have h1 : (∀ v, v ∉ Set.range (dW (wA (ι := ι))) → q v = y v) ↔
      (fun v => q (.inr v)) = fun v => y (.inr v) := by
    constructor
    · exact fun h => funext fun v => h _ (by rintro ⟨p, hp⟩; exact absurd hp (by simp [dW, wA]))
    · rintro h (⟨j, i⟩ | v) hv
      · exact absurd ⟨((j, ()), i), rfl⟩ hv
      · exact congrFun h v
  by_cases h : (fun v => q (.inr v)) = fun v => y (.inr v)
  · rw [ite_eq_left (h1.2 h), lcol, ite_eq_left h, mul_one, encP, bk, of_apply,
      Fintype.prod_prod_type, Fin.prod_univ_two, univ_unique, prod_singleton, prod_singleton]
    rfl
  · rw [ite_eq_right (mt h1.1 h), lcol, ite_eq_right h, mul_zero, mul_zero]

variable {N B : Type} [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B] (e : N ≃ B) (n₀ : N)

omit [DecidableEq B] in
/-- **The encoded basis states of the blocks of a gadget.** -/
theorem ket_eq_encCol (y : B × LA ι → F2) (σ : Fin 2 × N → κ → F2) (x : N → F2) :
    ket (dW (wB e.toEmbedding n₀)) y (encP F z₀ σ * (iot x * tr e)) =
      encCol (lay F z₀) fun b =>
        (fun j => σ (j, e.symm b), x (e.symm b), fun v => y (b, .inr v)) := by
  classical
  ext q l
  rw [ket_apply, encCol, of_apply, decQ, star_prod, ← Matrix.mul_assoc, mul_tr, mul_iot_apply]
  simp only [lay_D_apply, star_star]
  have h1 : (∀ v, v ∉ Set.range (dW (wB (ι := ι) e.toEmbedding n₀)) → q v = y v) ↔
      ∀ b, (fun v => q (b, .inr v)) = fun v => y (b, .inr v) := by
    constructor
    · exact fun h b => funext fun v => h _ (by rintro ⟨p, hp⟩; exact absurd hp (by simp [dW, wB]))
    · rintro h ⟨b, ⟨j, i⟩ | v⟩ hv
      · refine absurd ⟨((j, e.symm b), i), ?_⟩ hv
        exact Prod.ext (e.apply_symm_apply b) rfl
      · exact congrFun (h b) v
  by_cases h : ∀ b, (fun v => q (b, .inr v)) = fun v => y (b, .inr v)
  · rw [ite_eq_left (h1.2 h), encP, bk, of_apply, Fintype.prod_prod_type, Fin.prod_univ_two,
      ← prod_mul_distrib, ← e.prod_comp]
    refine prod_congr rfl fun n _ => ?_
    rw [lcol, ite_eq_left (h (e n)), mul_one]
    simp only [e.symm_apply_apply]
    rfl
  · rw [ite_eq_right (mt h1.1 h)]
    obtain ⟨b, hb⟩ := not_forall.1 h
    exact (prod_eq_zero (mem_univ b) (by rw [lcol, ite_eq_right hb, mul_zero, mul_zero])).symm

end Enc

end StabKit

end HilbertMB
