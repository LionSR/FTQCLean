/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitSteaneCode
import FTQCLean.FT.MFGeneral.BitRead
import FTQCLean.FT.MFGeneral.Agree
/-!
# The code of a qubit and the code of a bit on one block (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). The block of a wire has the qubits `A` of the block of
the fault-tolerant protocol and the bits `Bt` of the classical processing. A block that holds a
qubit carries the code `Cq` of the protocol, the bits belonging to the syndrome register. A
block that holds a bit carries a repetition code on the bits `cp i`: the encoded bit is the
majority of these copies, and the filter `r` accepts the values of the block for which at most
`r` copies are wrong.

## Main definitions

* `KitCode.qubitCode`, `KitCode.bitCode`: the two codes; `KitCode.kitCode`: the pair of them.
* `KitCode.wrongAt`: the number of copies that differ from a bit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definition 10.8.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip WRun

namespace KitCode

variable {A Bt P Rq : Type} [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt] [Fintype P]
  [Fintype Rq] [DecidableEq Rq]

/-- **The code of a block that holds a qubit**: the code `Cq` on the qubits, the values of the
bits belonging to the syndrome register. -/
noncomputable def qubitCode (Cq : BlockCode (A → F2) F2 Rq) :
    BlockCode (A ⊕ Bt → F2) F2 (Rq × (Bt → F2)) :=
  (Cq.envExt (Bt → F2) 0).reindexY (Equiv.sumArrowEquivProdArrow A Bt F2)

/-- The entries of the decoder of a block that holds a qubit. -/
theorem qubitCode_D_apply (Cq : BlockCode (A → F2) F2 Rq) (l : F2) (ρ : Rq × (Bt → F2))
    (σ : A ⊕ Bt → F2) : (qubitCode Cq).D (l, ρ) σ =
      if ρ.2 = σ ∘ Sum.inr then Cq.D (l, ρ.1) (σ ∘ Sum.inl) else 0 := by
  change Cq.D (l, ρ.1) (σ ∘ Sum.inl) * (1 : Matrix (Bt → F2) (Bt → F2) ℂ) ρ.2 (σ ∘ Sum.inr) = _
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- The filters of a block that holds a qubit are diagonal if those of the code are. -/
theorem qubitCode_filt {Cq : BlockCode (A → F2) F2 Rq} {pass : ℕ → Rq → Prop}
    [∀ r x, Decidable (pass r x)]
    (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0) (r : ℕ) :
    (qubitCode (Bt := Bt) Cq).filt r = diagonal fun ρ => if pass r ρ.1 then 1 else 0 := by
  change Cq.filt r ⊗ₖ (1 : Matrix (Bt → F2) (Bt → F2) ℂ) = _
  rw [hf, ← diagonal_one, diagonal_kronecker_diagonal]
  simp

/-- The number of qubits of a code and of its syndromes: the dimensions of the two sides of the
decoder agree. -/
theorem card_eq (Cq : BlockCode (A → F2) F2 Rq) :
    Fintype.card (F2 × Rq) = Fintype.card (A → F2) := by
  have h1 : (Fintype.card (F2 × Rq) : ℂ) = (Cq.D * Cq.Dᴴ).trace := by
    rw [Cq.D_unitary, trace_one]
  have h2 : (Fintype.card (A → F2) : ℂ) = (Cq.Dᴴ * Cq.D).trace := by
    rw [Cq.D_isometry, trace_one]
  rw [trace_mul_comm, ← h2] at h1
  exact_mod_cast h1

/-! ### The repetition code -/

variable (cp : P ↪ Bt)

/-- The copies of a value of the block. -/
def copies (σ : A ⊕ Bt → F2) (i : P) : F2 := σ (.inr (cp i))

/-- **The number of copies that differ from the bit `b`.** -/
def wrongAt (σ : A ⊕ Bt → F2) (b : F2) : ℕ :=
  (univ.filter fun i => copies cp σ i ≠ b).card

/-- The values of the block whose majority is `0`. -/
def ZeroVal (A : Type) : Type := {σ : A ⊕ Bt → F2 // maj (copies cp σ) = 0}

/-- There are finitely many values whose majority is `0`. -/
noncomputable instance : Fintype (ZeroVal cp A) :=
  inferInstanceAs (Fintype {σ : A ⊕ Bt → F2 // maj (copies cp σ) = 0})

omit [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt] in
/-- Flipping all bits flips the majority, for an odd number of copies. -/
theorem maj_add (hP : Odd (Fintype.card P)) (σ : A ⊕ Bt → F2) (l : F2) :
    maj (copies cp fun x => σ x + l) = maj (copies cp σ) + l := by
  rcases F2.eq_zero_or_eq_one l with rfl | rfl
  · simp
  · have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset P))
      fun p => copies cp σ p = 1
    rw [card_univ] at h1
    have h2 : (univ.filter fun p => copies cp (fun x => σ x + 1) p = 1) =
        univ.filter fun p => ¬ copies cp σ p = 1 := by
      refine filter_congr fun p _ => ?_
      change σ _ + 1 = 1 ↔ ¬ σ _ = 1
      generalize σ (.inr (cp p)) = x
      revert x
      decide
    obtain ⟨m, hm⟩ := hP
    unfold maj
    rw [h2]
    split_ifs with h3 h4 h4
    · omega
    · exact (zero_add _).symm
    · decide
    · omega

/-- **The values of a block that holds a bit**: the encoded bit is added to all the bits of a
value with majority `0`. -/
def bitEquiv (hP : Odd (Fintype.card P)) : F2 × ZeroVal cp A ≃ (A ⊕ Bt → F2) where
  toFun p x := p.2.val x + p.1
  invFun σ := (maj (copies cp σ), ⟨fun x => σ x + maj (copies cp σ), by
    rw [maj_add cp hP, F2.add_self]⟩)
  left_inv p := by
    have h : maj (copies cp fun x => p.2.val x + p.1) = p.1 := by
      rw [maj_add cp hP, p.2.property, zero_add]
    refine Prod.ext h (Subtype.ext (funext fun x => ?_))
    change p.2.val x + p.1 + maj (copies cp fun x => p.2.val x + p.1) = p.2.val x
    rw [h, add_assoc, F2.add_self, add_zero]
  right_inv σ := funext fun x => by
    change σ x + maj (copies cp σ) + maj (copies cp σ) = σ x
    rw [add_assoc, F2.add_self, add_zero]

omit [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt] in
/-- The number of wrong copies of a value of a block that holds the bit `l`. -/
theorem wrongAt_bitEquiv (hP : Odd (Fintype.card P)) (l : F2) (ρ : ZeroVal cp A) :
    wrongAt cp (bitEquiv cp hP (l, ρ)) l = wrongAt cp ρ.val 0 := by
  refine congrArg card (filter_congr fun i _ => not_congr ?_)
  change ρ.val _ + l = l ↔ ρ.val _ = 0
  exact add_eq_right

omit [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt] in
/-- A value with few wrong copies holds the bit. -/
theorem maj_of_wrongAt {σ : A ⊕ Bt → F2} {b : F2}
    (h : 2 * wrongAt cp σ b < Fintype.card P) : maj (copies cp σ) = b :=
  maj_eq h

/-- The syndromes of a block that holds a qubit and the values with majority `0` of a block that
holds a bit are equally many. -/
theorem card_zeroVal (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq) :
    Fintype.card (Rq × (Bt → F2)) = Fintype.card (ZeroVal cp A) := by
  have h1 := Fintype.card_congr (bitEquiv (A := A) cp hP)
  have h2 := card_eq Cq
  have h3 := Fintype.card_congr (Equiv.sumArrowEquivProdArrow A Bt F2)
  rw [Fintype.card_prod] at h1 h2 h3 ⊢
  rw [h3, ← h2, mul_assoc] at h1
  exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos h1).symm

/-- The syndromes of a block that holds a bit. -/
noncomputable def synEquiv (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq) :
    Rq × (Bt → F2) ≃ ZeroVal cp A :=
  Fintype.equivOfCardEq (card_zeroVal cp hP Cq)

/-- **The value of a block that holds a bit** with the encoded bit `l` and the syndrome `ρ`. -/
noncomputable def bitVal (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq) :
    F2 × (Rq × (Bt → F2)) ≃ (A ⊕ Bt → F2) :=
  ((Equiv.refl F2).prodCongr (synEquiv cp hP Cq)).trans (bitEquiv cp hP)

/-- The number of wrong copies of the values with the syndrome `ρ`. -/
noncomputable def synWt (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq)
    (ρ : Rq × (Bt → F2)) : ℕ :=
  wrongAt cp (bitVal cp hP Cq (0, ρ)) 0

/-- The number of wrong copies depends on the syndrome only. -/
theorem wrongAt_bitVal (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq) (l : F2)
    (ρ : Rq × (Bt → F2)) : wrongAt cp (bitVal cp hP Cq (l, ρ)) l = synWt cp hP Cq ρ :=
  (wrongAt_bitEquiv cp hP l _).trans (wrongAt_bitEquiv cp hP 0 _).symm

/-- The majority of the copies is the encoded bit. -/
theorem maj_bitVal (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq) (l : F2)
    (ρ : Rq × (Bt → F2)) : maj (copies cp (bitVal cp hP Cq (l, ρ))) = l :=
  congrArg Prod.fst ((bitEquiv cp hP).symm_apply_apply (l, synEquiv cp hP Cq ρ))

/-- The value `0` of a block has majority `0`. -/
def zeroVal (hP : Odd (Fintype.card P)) : ZeroVal cp A :=
  ⟨fun _ => 0, maj_eq (by simpa [copies] using hP.pos)⟩

/-- **The code of a block that holds a bit** (Gottesman, Section 15.3.1): the majority of the
copies `cp i`; the filter `r` accepts at most `r` wrong copies. -/
noncomputable def bitCode (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq) :
    BlockCode (A ⊕ Bt → F2) F2 (Rq × (Bt → F2)) where
  D := (1 : Matrix (A ⊕ Bt → F2) (A ⊕ Bt → F2) ℂ).submatrix (bitVal cp hP Cq) (Equiv.refl _)
  D_isometry := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_one, Matrix.one_mul,
      submatrix_one_equiv]
  D_unitary := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_one, Matrix.one_mul,
      submatrix_one_equiv]
  filt r := diagonal fun ρ => if synWt cp hP Cq ρ ≤ r then 1 else 0
  filt_isHermitian r := by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext ρ
    simp only [Pi.star_apply]
    split_ifs <;> simp
  filt_mono r r' h := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext ρ
    split_ifs <;> first | omega | simp
  zero := (synEquiv cp hP Cq).symm (zeroVal cp hP)
  filt_zero r := by
    rw [mulVec_single_one]
    funext ρ
    rw [col_apply, diagonal_apply, Pi.single_apply]
    split_ifs with h1
    · rfl
    · refine absurd ?_ ‹¬_›
      rw [h1]
      refine (Nat.le_of_eq ?_).trans (Nat.zero_le r)
      refine (wrongAt_bitEquiv cp hP 0 _).trans (card_eq_zero.2 (filter_eq_empty_iff.2 ?_))
      intro i _ hi
      exact hi (congrFun (congrArg (fun ρ : ZeroVal cp A => copies cp ρ.val)
        (Equiv.apply_symm_apply (synEquiv cp hP Cq) (zeroVal cp hP))) i)
    · rfl

/-- The entries of the decoder of a block that holds a bit. -/
theorem bitCode_D_apply (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq) (l : F2)
    (ρ : Rq × (Bt → F2)) (σ : A ⊕ Bt → F2) :
    (bitCode cp hP Cq).D (l, ρ) σ = if bitVal cp hP Cq (l, ρ) = σ then 1 else 0 :=
  Matrix.one_apply

/-- **The codes of the blocks of a kit** (Gottesman, Section 15.3.1): the code of the protocol
for the qubits, a repetition code for the bits. -/
noncomputable def kitCode (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq) :
    BCode (A ⊕ Bt) (Rq × (Bt → F2)) where
  code b := if b then bitCode cp hP Cq else qubitCode Cq
  rd σ := maj (copies cp σ)
  reads l ρ σ h := by
    change (bitCode cp hP Cq).D (l, ρ) σ ≠ 0 at h
    rw [bitCode_D_apply] at h
    rw [← (ite_ne_right_iff.1 h).1, maj_bitVal]

end KitCode

end HilbertMB
