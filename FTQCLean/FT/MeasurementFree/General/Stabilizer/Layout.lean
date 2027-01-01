/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Gates
import FTQCLean.FT.MeasurementFree.General.Kit.EC
import FTQCLean.FT.ExRec.StabBlockCode
/-!
# The blocks of the gadgets of a stabilizer code (Sections 10.2 and 15.3.1)

Gottesman, Sections 10.2 and 15.3.1. A block of the gadgets of a stabilizer code with the
logical qubits `lam` consists of a data block and an ancilla block of the code, one cat qubit for
every qubit of these blocks, and one more ancilla. It is a code for the qubits `lam`: the syndrome
register consists of the syndromes of the two blocks, the logical value of the ancilla block and
the values of the other ancillas. The logical values are read by a bijection `eL` with the
configurations of `lam`, so that a block with one logical qubit holds a bit. The `r`-filter accepts
the syndromes for which the operators of the table have total weight at most `r`.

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

/-- The ancilla qubits of a block that are not in a block of the code: a cat state for each block
of the code, and the qubits `U`, one of which is the ancilla of the parity checks. -/
abbrev Anc (ι : Type) (U : Type := Unit) : Type := (Fin 2 × ι) ⊕ U

/-- **The qubits of a block**: the data block and the ancilla block of the code, and the other
ancillas. -/
abbrev LA (ι : Type) (U : Type := Unit) : Type := (Fin 2 × ι) ⊕ Anc ι U

/-- **The syndrome register of a block.** -/
abbrev LR (κ ι lam : Type) (U : Type := Unit) : Type :=
  (Fin 2 → κ → F2) × (lam → F2) × (Anc ι U → F2)

/-- **The registers of a block**: `cl` gives the column of each qubit of the code, and `uc` the
register of each of the ancillas `U`. -/
def lcl {ι U Cl Uc : Type} (cl : ι → Cl) (uc : U → Uc) : LA ι U → LA Cl Uc :=
  Sum.map (Prod.map id cl) (Sum.map (Prod.map id cl) uc)

/-- One qubit in each register. -/
theorem lcl_id {ι U : Type} : (lcl id id : LA ι U → LA ι U) = id := by
  funext v
  rcases v with v | v | v <;> rfl

variable {ι κ lam Lb U : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype U] [DecidableEq U] {S : StabCode ι} {Cl : Type} [DecidableEq Cl] (cl : ι → Cl)
  (F : S.Frame lam κ) (z₀ : F.toLogicalFrame.ZeroState)

/-- The entries of the encoder of a block. -/
noncomputable def lcol (ρ : LR κ ι lam U) (q : LA ι U → F2) (a : lam → F2) : ℂ :=
  enc₁ F z₀ (ρ.1 0) (fun i => q (.inl (0, i))) a *
    (enc₁ F z₀ (ρ.1 1) (fun i => q (.inl (1, i))) ρ.2.1 *
      if (fun v => q (.inr v)) = ρ.2.2 then 1 else 0)

section Code

variable [Fintype κ] [DecidableEq κ] [Fintype Lb] [DecidableEq Lb] (eL : Lb ≃ (lam → F2))

/-- **The filters**: the operators of the table for the syndromes have total weight at most
`r` in columns. -/
def lpass (r : ℕ) (ρ : LR κ ι lam U) : Prop :=
  colWt (Prod.map id cl) (errC F ρ.1) ≤ r

/-- The filters are decidable. -/
instance (r : ℕ) (ρ : LR κ ι lam U) : Decidable (lpass cl F r ρ) := Nat.decLe _ _

omit [DecidableEq κ] in
/-- The syndromes have decidable equality. -/
instance instDecidableEqLR : DecidableEq (LR κ ι lam U) := instDecidableEqProd

/-- The qubits of a block as those of the data block, of the ancilla block and the other
ancillas. -/
def lY : (LA ι U → F2) ≃ ((ι → F2) × (ι → F2)) × (Anc ι U → F2) where
  toFun q := ((fun i => q (.inl (0, i)), fun i => q (.inl (1, i))), fun v => q (.inr v))
  invFun v := Sum.elim (fun p => (![v.1.1, v.1.2] : Fin 2 → ι → F2) p.1 p.2) v.2
  left_inv q := by
    funext v
    rcases v with ⟨i, j⟩ | v
    · fin_cases i <;> rfl
    · rfl
  right_inv _ := rfl

/-- The syndrome register of a block as the syndrome of the data block, the logical value and the
syndrome of the ancilla block, and the values of the other ancillas. -/
def lR : LR κ ι lam U ≃ ((κ → F2) × ((lam → F2) × (κ → F2))) × (Anc ι U → F2) where
  toFun ρ := ((ρ.1 0, (ρ.2.1, ρ.1 1)), ρ.2.2)
  invFun v := (![v.1.1, v.1.2.2], v.1.2.1, v.2)
  left_inv ρ := by
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- **The code of a block** (Gottesman, Definitions 10.8, 10.9): the block code
`Stab.blockCode F z₀` of the data block, next to an ancilla block of the same code and the other
ancillas, with the filters of the total weight of the table; `eL` reads the logical values. -/
noncomputable def lay : BlockCode (LA ι U → F2) Lb (LR κ ι lam U) :=
  ((((Stab.blockCode F z₀).withAncilla (Stab.blockCode F z₀) 0).envExt (Anc ι U → F2) 0).relabel lY
    eL lR).withPass (lpass cl F) (fun _ _ _ h h' => le_trans h' h) 0
      fun r => by
        have h1 : colWt (Prod.map id cl) (errC F (0 : LR κ ι lam U).1) = 0 := by
          rw [weight_errC]
          refine sum_eq_zero fun b _ => ?_
          change colWt cl (F.dec 0) = 0
          rw [F.dec_zero, colWt_one]
        exact h1.le.trans (Nat.zero_le r)

/-- The entries of the decoder. -/
theorem lay_D_apply (a : Lb) (ρ : LR κ ι lam U) (q : LA ι U → F2) :
    (lay cl F z₀ eL).D (a, ρ) q = star (lcol F z₀ ρ q (eL a)) := by
  change star (enc₁ F z₀ (ρ.1 0) (fun i => q (.inl (0, i))) (eL a)) *
    star (enc₁ F z₀ (ρ.1 1) (fun i => q (.inl (1, i))) ρ.2.1) *
      (1 : Matrix (Anc ι U → F2) (Anc ι U → F2) ℂ) ρ.2.2 (fun v => q (.inr v)) = _
  rw [lcol, star_mul', star_mul', mul_assoc, Matrix.one_apply]
  by_cases h : (fun v => q (.inr v)) = ρ.2.2
  · rw [ite_eq_left h, ite_eq_left h.symm, star_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

end Code

/-! ### The wires -/

/-- **The wires of the blocks `e n` of a gadget**; the check ancilla is the ancilla `n₀.2`
of the block `n₀.1`. -/
def wB {N B : Type} (e : N ↪ B) (n₀ : N × U) :
    ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ B × LA ι U where
  toFun
    | .inl p => (e p.1.2, .inl (p.1.1, p.2))
    | .inr (.inl p) => (e p.1.2, .inr (.inl (p.1.1, p.2)))
    | .inr (.inr ()) => (e n₀.1, .inr (.inr n₀.2))
  inj' x y h := by
    rcases x with ⟨⟨j, n⟩, i⟩ | ⟨⟨j, n⟩, i⟩ | ⟨⟩ <;>
      rcases y with ⟨⟨j', n'⟩, i'⟩ | ⟨⟨j', n'⟩, i'⟩ | ⟨⟩
    all_goals simp only [Prod.mk.injEq, reduceCtorEq, and_false, Sum.inl.injEq, Sum.inr.injEq,
      e.injective.eq_iff] at h ⊢
    all_goals exact ⟨⟨h.2.1, h.1⟩, h.2.2⟩

/-- **The wires of one block**, with the check ancilla `u₀`. -/
def wA (u₀ : U) : ((Fin 2 × Unit) × ι) ⊕ ((Fin 2 × Unit) × ι) ⊕ Unit ↪ LA ι U where
  toFun
    | .inl p => .inl (p.1.1, p.2)
    | .inr (.inl p) => .inr (.inl (p.1.1, p.2))
    | .inr (.inr ()) => .inr (.inr u₀)
  inj' x y h := by
    rcases x with ⟨⟨j, ⟨⟩⟩, i⟩ | ⟨⟨j, ⟨⟩⟩, i⟩ | ⟨⟩ <;>
      rcases y with ⟨⟨j', ⟨⟩⟩, i'⟩ | ⟨⟨j', ⟨⟩⟩, i'⟩ | ⟨⟩
    all_goals simp only [Prod.mk.injEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      and_true] at h ⊢
    all_goals exact h

omit [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] [DecidableEq Cl] in
/-- The registers of the wires of the blocks of a gadget. -/
theorem spaced_wB {N B Uc : Type} (e : N ↪ B) (n₀ : N × U) (uc : U → Uc) :
    Spaced (Prod.map id (lcl cl uc)) (Prod.map id cl) (wB (ι := ι) e n₀) := by
  have hv : ∀ x, Prod.map id (lcl cl uc) (wB (ι := ι) e n₀ x) = match x with
      | .inl p => (e p.1.2, .inl (p.1.1, cl p.2))
      | .inr (.inl p) => (e p.1.2, .inr (.inl (p.1.1, cl p.2)))
      | .inr (.inr _) => (e n₀.1, .inr (.inr (uc n₀.2))) := by
    rintro (_ | _ | _) <;> rfl
  intro x y h
  rw [hv, hv] at h
  rcases x with ⟨⟨j, n⟩, i⟩ | ⟨⟨j, n⟩, i⟩ | ⟨⟩ <;>
    rcases y with ⟨⟨j', n'⟩, i'⟩ | ⟨⟨j', n'⟩, i'⟩ | ⟨⟩
  all_goals simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
    e.injective.eq_iff] at h
  · obtain ⟨rfl, rfl, h⟩ := h
    simp [h]
  · obtain ⟨rfl, rfl, h⟩ := h
    simp [h]
  · rfl

omit [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] [DecidableEq Cl] in
/-- The registers of the wires of one block. -/
theorem spaced_wA {Uc : Type} (u₀ : U) (uc : U → Uc) :
    Spaced (lcl cl uc) (Prod.map id cl) (wA (ι := ι) u₀) := by
  have hv : ∀ x, lcl cl uc (wA (ι := ι) u₀ x) = match x with
      | .inl p => .inl (p.1.1, cl p.2)
      | .inr (.inl p) => .inr (.inl (p.1.1, cl p.2))
      | .inr (.inr _) => .inr (.inr (uc u₀)) := by
    rintro (_ | _ | _) <;> rfl
  intro x y h
  rw [hv, hv] at h
  rcases x with ⟨⟨j, ⟨⟩⟩, i⟩ | ⟨⟨j, ⟨⟩⟩, i⟩ | ⟨⟩ <;>
    rcases y with ⟨⟨j', ⟨⟩⟩, i'⟩ | ⟨⟨j', ⟨⟩⟩, i'⟩ | ⟨⟩
  all_goals simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, h⟩ := h
    simp [h]
  · obtain ⟨rfl, h⟩ := h
    simp [h]
  · rfl

/-! ### The encoded basis states -/

section Enc

/-- The data and the ancillas in a basis state, applied to the right of an encoder. -/
theorem mul_iot_apply {X N : Type} [Fintype N] [DecidableEq N]
    (G : Matrix X ((Fin 2 × N) × lam → F2) ℂ) (x : N × lam → F2) (q : X) (a : N × lam → F2) :
    (G * iot x) q a = G q (pr a x) := by
  rw [Matrix.mul_apply, sum_eq_single (pr a x)]
  · rw [iot, of_apply, ite_eq_left rfl, mul_one]
  · intro c _ hc
    rw [iot, of_apply, ite_eq_right hc, mul_zero]
  · exact fun h => absurd (mem_univ _) h

variable [Fintype Lb] [DecidableEq Lb] (eL : Lb ≃ (lam → F2))

/-- The change of the labels of the logical qubits of one block. -/
def tr₁ : Matrix (Unit × lam → F2) Lb ℂ :=
  Matrix.of fun a b => if a = fun p => eL b p.2 then 1 else 0

omit [Fintype Lb] [DecidableEq Lb] in
/-- The product with the change of labels on the right. -/
theorem mul_tr₁ {X : Type} (G : Matrix X (Unit × lam → F2) ℂ) (q : X) (b : Lb) :
    (G * tr₁ eL) q b = G q fun p => eL b p.2 := by
  rw [Matrix.mul_apply, sum_eq_single fun p => eL b p.2]
  · rw [tr₁, of_apply, ite_eq_left rfl, mul_one]
  · intro c _ hc
    rw [tr₁, of_apply, ite_eq_right hc, mul_zero]
  · exact fun h => absurd (mem_univ _) h

variable [Fintype κ] [DecidableEq κ]

/-- **The encoded basis states of one block.** -/
theorem ket_eq_enc1 (u₀ : U) (y : LA ι U → F2) (σ : Fin 2 × Unit → κ → F2) (x : Unit × lam → F2) :
    ket (dW (wA u₀)) y (encP F z₀ σ * (iot x * tr₁ eL)) =
      enc1 (lay cl F z₀ eL) (fun j => σ (j, ()), fun i => x ((), i), fun v => y (.inr v)) := by
  classical
  ext q l
  rw [ket_apply, enc1, of_apply, lay_D_apply, star_star, ← Matrix.mul_assoc, mul_tr₁,
    mul_iot_apply]
  have h1 : (∀ v, v ∉ Set.range (dW (wA (ι := ι) u₀)) → q v = y v) ↔
      (fun v => q (.inr v)) = fun v => y (.inr v) := by
    constructor
    · exact fun h => funext fun v => h _ (by rintro ⟨p, hp⟩; exact absurd hp (by simp [dW, wA]))
    · rintro h (⟨j, i⟩ | v) hv
      · exact absurd ⟨((j, ()), i), rfl⟩ hv
      · exact congrFun h v
  by_cases h : (fun v => q (.inr v)) = fun v => y (.inr v)
  · rw [ite_eq_left (h1.2 h), lcol, ite_eq_left h, mul_one, encP, copyKron, of_apply,
      Fintype.prod_prod_type, Fin.prod_univ_two, univ_unique, prod_singleton, prod_singleton]
    rfl
  · rw [ite_eq_right (mt h1.1 h), lcol, ite_eq_right h, mul_zero, mul_zero]

variable {N B : Type} [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B] (e : N ≃ B)
  (n₀ : N × U)

/-- **The change of the labels of the logical qubits of the blocks.** -/
def trB : Matrix (N × lam → F2) (B → Lb) ℂ :=
  Matrix.of fun a l => if a = fun p => eL (l (e p.1)) p.2 then 1 else 0

omit [Fintype Lb] [DecidableEq Lb] [Fintype B] [DecidableEq B] in
/-- The product with the change of labels on the right. -/
theorem mul_trB {X : Type} (G : Matrix X (N × lam → F2) ℂ) (q : X) (l : B → Lb) :
    (G * trB eL e) q l = G q fun p => eL (l (e p.1)) p.2 := by
  rw [Matrix.mul_apply, sum_eq_single fun p : N × lam => eL (l (e p.1)) p.2]
  · rw [trB, of_apply, ite_eq_left rfl, mul_one]
  · intro c _ hc
    rw [trB, of_apply, ite_eq_right hc, mul_zero]
  · exact fun h => absurd (mem_univ _) h

omit [DecidableEq B] in
/-- **The encoded basis states of the blocks of a gadget.** -/
theorem ket_eq_encCol (y : B × LA ι U → F2) (σ : Fin 2 × N → κ → F2)
    (x : N × lam → F2) :
    ket (dW (wB e.toEmbedding n₀)) y (encP F z₀ σ * (iot x * trB eL e)) =
      encCol (lay cl F z₀ eL) fun b =>
        (fun j => σ (j, e.symm b), fun i => x (e.symm b, i), fun v => y (b, .inr v)) := by
  classical
  ext q l
  rw [ket_apply, encCol, of_apply, decQ, star_prod, ← Matrix.mul_assoc, mul_trB, mul_iot_apply]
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
  · rw [ite_eq_left (h1.2 h), encP, copyKron, of_apply, Fintype.prod_prod_type, Fin.prod_univ_two,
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
