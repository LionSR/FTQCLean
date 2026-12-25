/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.VerifiableSharingTwoBasis

/-!
# Verifiable quantum secret sharing: decodability after both checks

Gottesman's book, Chapter 21 (verifiable quantum secret sharing; the chapter text lists section
titles only), after Crépeau, Gottesman and Smith (STOC 2002).
`FTQCLean.Crypto.VerifiableSharingRounds` bounds the weight that fails the two checks of the
verification, bit frame and Fourier frame (`VQSS.average_afterRounds_bad_or_fourierBad_le`). This
file proves that passing both checks is enough: a state that is consistent in both frames on the
honest sites is **binding**. Every decoder that corrects errors on the cheaters' sites reads the
same secret from it, whatever the cheaters do afterwards.

## Model

The sites are `ι` and the alphabet is a finite field `F` with a nontrivial character `ψ`; `H` is
the set of honest sites. A CSS code `(C_X, C_Z)` with `C_Z^⊥ ⊆ C_X` has the bit-frame projector
`Π_X = diagProj (· ∈ C_X)` and the Fourier-frame projector `Π_Z = W† diagProj (· ∈ C_Z) W`.
The **consistency projectors** `Π_X^H` and `Π_Z^H` (`diagProj (AgreesOn C_X H)` and
`fourierPassProj ψ C_Z H`) accept the words that agree with a codeword on the honest sites. The
cheaters act through the generalised Paulis `X^a Z^b` with `a, b` vanishing on `H` (`offSet H`),
and through any channel whose Kraus operators are supported on `Hᶜ`.

## Main results

* `VQSS.sum_pauliOp_conj_codeProj` (**twirl**): averaging `X^a Z^b Π_X Π_Z (X^a Z^b)†` over the
  cheaters' Paulis gives `m_X m_Z · Π_X^H Π_Z^H`.
* `VQSS.diagProj_mul_fourierDiag_comm` and `VQSS.Encoder.mul_conjTranspose_eq_codeProj`: for a
  CSS code `Π_X` and `Π_Z` commute, and every encoder `U` has `U U† = Π_X Π_Z`.
* `VQSS.consistentProj_comm`, `VQSS.consistentProj_mul_self`: `Π_X^H` and `Π_Z^H` commute, and
  their product is a projector.
* `VQSS.map_map_eq_map_of_consistent` (**binding**): if `Y` is fixed on both sides by
  `Π_X^H Π_Z^H` and `D` decodes all errors supported on `Hᶜ`, then `D (M Y) = D Y` for every
  channel `M` of the cheaters. `VQSS.map_map_eq_map_of_posSemidef` is the version for states
  fixed by both projectors, and `VQSS.map_map_conj_eq_map_conj` the version for the post-selected
  state `Π σ Π`.
* `VQSS.map_eq_map_of_consistent`: two such decoders agree on a consistent state, so the
  reconstructed secret is well defined.
* `VQSS.re_trace_consistentProj_ge`: the projective consistency measurement passes with weight
  at least `tr σ - ε_X - ε_Z`, where `ε_X` and `ε_Z` are the weights failing each frame. These
  are the quantities the two checks bound.

## Restrictions

* "Close to code space plus cheater errors" is stated projectively: exact binding of the
  post-selected state, with the failing weight bounded separately. The trace-distance bound on
  the unconditioned state is in `FTQCLean.Crypto.VerifiableSharingGentle`.
* The decoder is abstract (it corrects errors on `Hᶜ`). That the decoder of the doubled code has
  this property is `QCode.exists_decoder_doubled_binding`, in the same later file. The full
  Crépeau-Gottesman-Smith round schedule and simulation-based security are not treated here.
-/

open Matrix Finset
open scoped ComplexOrder Kronecker

namespace VQSS

/-! ### Pauli operators on the cheaters' sites -/

section Pauli

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- The (generalized) **Pauli `X` operator** `|x⟩ ↦ |x + a⟩` on the shares. -/
def shiftOp (a : ι → F) : Matrix (ι → F) (ι → F) ℂ :=
  of fun y x => if y = x + a then 1 else 0

/-- The (generalized) **Pauli `Z` operator** `|x⟩ ↦ ψ (b · x) |x⟩` on the shares. -/
noncomputable def phaseOp (ψ : AddChar F ℂ) (b : ι → F) : Matrix (ι → F) (ι → F) ℂ :=
  diagonal fun x => ψ (b ⬝ᵥ x)

/-- The vectors vanishing on the honest sites `H`: the Pauli operators supported on the
cheaters' sites. -/
def offSet (H : Finset ι) : Finset (ι → F) :=
  univ.filter fun a => ∀ i ∈ H, a i = 0

theorem mem_offSet {H : Finset ι} {a : ι → F} : a ∈ offSet H ↔ ∀ i ∈ H, a i = 0 := by
  simp [offSet]

theorem shiftOp_mul_apply (a : ι → F) (M : Matrix (ι → F) (ι → F) ℂ) (y x : ι → F) :
    (shiftOp a * M) y x = M (y - a) x := by
  have h : ∀ z, (y = z + a) ↔ (y - a = z) := fun z => by
    constructor
    · rintro rfl
      exact add_sub_cancel_right z a
    · rintro rfl
      exact (sub_add_cancel y a).symm
  simp only [shiftOp, Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul, h]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]

theorem mul_shiftOp_apply (a : ι → F) (M : Matrix (ι → F) (ι → F) ℂ) (y x : ι → F) :
    (M * shiftOp a) y x = M y (x + a) := by
  simp only [shiftOp, Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (mem_univ _)]

omit [Fintype F] [DecidableEq ι] in
theorem conjTranspose_shiftOp (a : ι → F) : (shiftOp a)ᴴ = shiftOp (-a) := by
  ext y x
  simp only [conjTranspose_apply, shiftOp, of_apply, apply_ite star, star_one, star_zero]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, add_neg_cancel_right]
  · rw [h, neg_add_cancel_right]

theorem shiftOp_mul_conjTranspose (a : ι → F) : shiftOp a * (shiftOp a)ᴴ = 1 := by
  ext y x
  rw [shiftOp_mul_apply, conjTranspose_shiftOp, shiftOp, of_apply, Matrix.one_apply, sub_eq_add_neg]
  exact if_congr (add_left_inj _) rfl rfl

theorem conjTranspose_shiftOp_mul (a : ι → F) : (shiftOp a)ᴴ * shiftOp a = 1 := by
  rw [conjTranspose_shiftOp]
  have h := shiftOp_mul_conjTranspose (-a)
  rwa [conjTranspose_shiftOp, neg_neg] at h

theorem phaseOp_mul_conjTranspose (ψ : AddChar F ℂ) (b : ι → F) :
    phaseOp ψ b * (phaseOp ψ b)ᴴ = 1 := by
  rw [phaseOp, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply, star_addChar, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

theorem conjTranspose_phaseOp_mul (ψ : AddChar F ℂ) (b : ι → F) :
    (phaseOp ψ b)ᴴ * phaseOp ψ b = 1 := by
  rw [phaseOp, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply, star_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one]

/-- The Fourier transform turns the Pauli `X` operator into a diagonal operator. -/
theorem fourierMat_mul_shiftOp (ψ : AddChar F ℂ) (a : ι → F) :
    fourierMat ψ * shiftOp a = diagonal (fun y => ψ (y ⬝ᵥ a)) * fourierMat ψ := by
  ext y x
  rw [mul_shiftOp_apply, diagonal_mul]
  simp only [fourierMat, dotProduct_add, AddChar.map_add_eq_mul]
  ring

/-- The Fourier transform turns the Pauli `Z` operator into a Pauli `X` operator. -/
theorem fourierMat_mul_phaseOp (ψ : AddChar F ℂ) (b : ι → F) :
    fourierMat ψ * phaseOp ψ b = shiftOp (-b) * fourierMat ψ := by
  ext y x
  rw [phaseOp, mul_diagonal, shiftOp_mul_apply]
  simp only [fourierMat, sub_neg_eq_add, add_dotProduct, AddChar.map_add_eq_mul,
    dotProduct_comm b x]
  ring

/-- Conjugating a computational-basis projector by the Pauli `X` operator shifts it. -/
theorem shiftOp_mul_diagProj_mul (a : ι → F) (P : (ι → F) → Prop) [DecidablePred P] :
    shiftOp a * diagProj P * (shiftOp a)ᴴ = diagProj fun x => P (x - a) := by
  ext y x
  rw [conjTranspose_shiftOp, mul_shiftOp_apply, shiftOp_mul_apply, diagProj, diagProj,
    diagonal_apply, diagonal_apply]
  have h : (y - a = x + -a) ↔ (y = x) := by rw [← sub_eq_add_neg, sub_left_inj]
  simp only [h]

theorem phaseOp_mul_diagProj (ψ : AddChar F ℂ) (b : ι → F) (P : (ι → F) → Prop)
    [DecidablePred P] : phaseOp ψ b * diagProj P = diagProj P * phaseOp ψ b := by
  rw [phaseOp, diagProj, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  ring

/-- The projector onto the Fourier-basis states satisfying `P`. -/
noncomputable def fourierDiag (ψ : AddChar F ℂ) (P : (ι → F) → Prop) [DecidablePred P] :
    Matrix (ι → F) (ι → F) ℂ :=
  (fourierMat ψ)ᴴ * diagProj P * fourierMat ψ

variable {ψ : AddChar F ℂ}

omit [DecidableEq F] in
theorem fourierMat_mul_conjTranspose_mul (hψ : ψ ≠ 1) (X : Matrix (ι → F) (ι → F) ℂ) :
    fourierMat ψ * ((fourierMat ψ)ᴴ * X) = X := by
  classical
  rw [← Matrix.mul_assoc, fourierMat_mul_conjTranspose hψ, Matrix.one_mul]

theorem shiftOp_eq_fourier (hψ : ψ ≠ 1) (a : ι → F) :
    shiftOp a = (fourierMat ψ)ᴴ * diagonal (fun y => ψ (y ⬝ᵥ a)) * fourierMat ψ := by
  rw [Matrix.mul_assoc, ← fourierMat_mul_shiftOp, ← Matrix.mul_assoc,
    conjTranspose_fourierMat_mul hψ, Matrix.one_mul]

theorem phaseOp_eq_fourier (hψ : ψ ≠ 1) (b : ι → F) :
    phaseOp ψ b = (fourierMat ψ)ᴴ * shiftOp (-b) * fourierMat ψ := by
  rw [Matrix.mul_assoc, ← fourierMat_mul_phaseOp, ← Matrix.mul_assoc,
    conjTranspose_fourierMat_mul hψ, Matrix.one_mul]

/-- The Pauli `X` operators commute with the Fourier-basis projectors. -/
theorem shiftOp_mul_fourierDiag (hψ : ψ ≠ 1) (a : ι → F) (P : (ι → F) → Prop)
    [DecidablePred P] : shiftOp a * fourierDiag ψ P = fourierDiag ψ P * shiftOp a := by
  rw [shiftOp_eq_fourier hψ a, fourierDiag]
  simp only [Matrix.mul_assoc, fourierMat_mul_conjTranspose_mul hψ]
  rw [diagProj, ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal,
    ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
  congr 3
  funext y
  ring

/-- Conjugating a Fourier-basis projector by the Pauli `Z` operator shifts it in the Fourier
basis. -/
theorem phaseOp_mul_fourierDiag_mul (hψ : ψ ≠ 1) (b : ι → F) (P : (ι → F) → Prop)
    [DecidablePred P] :
    phaseOp ψ b * fourierDiag ψ P * (phaseOp ψ b)ᴴ = fourierDiag ψ fun y => P (y - -b) := by
  rw [phaseOp_eq_fourier hψ b, fourierDiag, fourierDiag, ← shiftOp_mul_diagProj_mul]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    fourierMat_mul_conjTranspose_mul hψ]

end Pauli

/-! ### The twirl over the cheaters' Pauli operators -/

section Twirl

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {ψ : AddChar F ℂ}

open Classical in
/-- **Counting the shifts**: the number of Pauli shifts `a` on the cheaters' sites taking `x`
into `C` is the number of codewords vanishing on the honest sites if `x` agrees with a codeword
on the honest sites, and `0` otherwise. -/
theorem card_offSet_filter_sub_mem (C : Submodule F (ι → F)) (H : Finset ι) (x : ι → F) :
    #((offSet H).filter fun a => x - a ∈ C) =
      if AgreesOn C H x then #((offSet H).filter fun a => a ∈ C) else 0 := by
  split_ifs with hx
  · obtain ⟨c, hc, hcx⟩ := hx
    refine Finset.card_nbij' (fun a => x - a - c) (fun d => x - c - d) (fun a ha => ?_)
      (fun d hd => ?_) (fun a _ => ?_) (fun d _ => ?_)
    · rw [mem_coe, mem_filter, mem_offSet] at ha ⊢
      refine ⟨fun i hi => ?_, C.sub_mem ha.2 hc⟩
      simp [ha.1 i hi, hcx i hi]
    · rw [mem_coe, mem_filter, mem_offSet] at hd ⊢
      refine ⟨fun i hi => ?_, ?_⟩
      · simp [hd.1 i hi, hcx i hi]
      · rw [show x - (x - c - d) = c + d by funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring]
        exact C.add_mem hc hd.2
    · funext i
      simp only [Pi.sub_apply]
      ring
    · funext i
      simp only [Pi.sub_apply]
      ring
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha h => hx ?_)
    refine ⟨x - a, h, fun i hi => ?_⟩
    simp [mem_offSet.1 ha i hi]

open Classical in
/-- **Twirling a codeword projector over the cheaters' Pauli `X` shifts** gives a multiple of
the projector onto the words agreeing with a codeword on the honest sites. -/
theorem sum_diagProj_sub_mem (C : Submodule F (ι → F)) (H : Finset ι) :
    ∑ a ∈ offSet H, diagProj (fun x => x - a ∈ C) =
      ((#((offSet H).filter fun a => a ∈ C) : ℕ) : ℂ) • diagProj (AgreesOn C H) := by
  ext y x
  rw [Matrix.sum_apply, Matrix.smul_apply]
  simp only [diagProj, diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true]
    rw [Finset.sum_boole, card_offSet_filter_sub_mem]
    split_ifs <;> simp
  · simp [hyx]

/-- The Pauli operators on the cheaters' sites. -/
noncomputable def pauliOp (ψ : AddChar F ℂ) (a b : ι → F) : Matrix (ι → F) (ι → F) ℂ :=
  shiftOp a * phaseOp ψ b

open Classical in
/-- One term of the twirl: conjugating `Π_X Π_Z` by the Pauli operator `X^a Z^b` shifts the
computational-basis projector by `a` and the Fourier-basis projector by `-b`. -/
theorem pauliOp_conj_codeProj (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (a b : ι → F) :
    pauliOp ψ a b * (diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ)) *
        (pauliOp ψ a b)ᴴ =
      diagProj (fun x => x - a ∈ CX) * fourierDiag ψ (fun y => y - -b ∈ CZ) := by
  have hZ : phaseOp ψ b * (diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ)) *
      (phaseOp ψ b)ᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y - -b ∈ CZ) := by
    rw [← phaseOp_mul_fourierDiag_mul hψ b (fun y => y ∈ CZ), ← Matrix.mul_assoc,
      phaseOp_mul_diagProj]
    simp only [Matrix.mul_assoc]
  have hX : shiftOp a * (diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y - -b ∈ CZ)) *
      (shiftOp a)ᴴ = diagProj (fun x => x - a ∈ CX) * fourierDiag ψ (fun y => y - -b ∈ CZ) := by
    rw [← shiftOp_mul_diagProj_mul a (fun x => x ∈ CX)]
    simp only [Matrix.mul_assoc]
    rw [conjTranspose_shiftOp, ← shiftOp_mul_fourierDiag hψ (-a)]
  rw [pauliOp, conjTranspose_mul, ← hX, ← hZ]
  simp only [Matrix.mul_assoc]

open Classical in
/-- **The twirl identity** (the quantum core of the decodability of VQSS): summing the
conjugates of the code projector `Π_X Π_Z` (`Π_X` onto `C_X` in the computational basis, `Π_Z`
onto `C_Z` in the Fourier basis) over all Pauli operators `X^a Z^b` supported on the cheaters'
sites gives a multiple of the product of the two **consistency projectors**: the projector onto
the words agreeing with `C_X` on the honest sites `H`, and the projector onto the Fourier-basis
words agreeing with `C_Z` on `H` (`VQSS.fourierPassProj`). -/
theorem sum_pauliOp_conj_codeProj (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι) :
    ∑ a ∈ offSet H, ∑ b ∈ offSet H, pauliOp ψ a b *
        (diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ)) * (pauliOp ψ a b)ᴴ =
      ((#((offSet H).filter fun a => a ∈ CX) * #((offSet H).filter fun a => a ∈ CZ) : ℕ) : ℂ) •
        (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H) := by
  simp only [pauliOp_conj_codeProj hψ]
  rw [← Finset.sum_mul_sum, sum_diagProj_sub_mem]
  have hb : ∑ b ∈ offSet H, fourierDiag ψ (fun y => y - -b ∈ CZ) =
      (fourierMat ψ)ᴴ * (∑ b ∈ offSet H, diagProj (fun y => y - b ∈ CZ)) * fourierMat ψ := by
    rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_nbij' (fun b => -b) (fun b => -b) (fun b hb => ?_) (fun b hb => ?_)
      (fun b _ => neg_neg b) (fun b _ => neg_neg b) fun b _ => rfl
    · rw [mem_offSet] at hb ⊢
      exact fun i hi => by simp [hb i hi]
    · rw [mem_offSet] at hb ⊢
      exact fun i hi => by simp [hb i hi]
  rw [hb, sum_diagProj_sub_mem]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Nat.cast_mul, fourierPassProj,
    Matrix.mul_assoc, mul_comm]

end Twirl

/-! ### The code projector of a CSS code -/

section CSS

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {ψ : AddChar F ℂ}

omit [DecidableEq F] in
open Classical in
/-- **Character sums over a subspace**: `∑_{y ∈ C} ψ (y · u) = 0` unless `u` is orthogonal to
`C`. -/
theorem sum_filter_mem_addChar_eq_zero (hψ : ψ ≠ 1) (C : Submodule F (ι → F)) {u : ι → F}
    (hu : ∃ y ∈ C, y ⬝ᵥ u ≠ 0) : ∑ y ∈ univ.filter (fun y => y ∈ C), ψ (y ⬝ᵥ u) = 0 := by
  obtain ⟨y₁, hy₁, hu₁⟩ := hu
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
  set y₀ := (c / (y₁ ⬝ᵥ u)) • y₁
  have hy₀ : y₀ ∈ C := C.smul_mem _ hy₁
  have hy₀u : y₀ ⬝ᵥ u = c := by rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hu₁]
  have h1 : ∑ y ∈ univ.filter (fun y => y ∈ C), ψ ((y + y₀) ⬝ᵥ u) =
      ∑ y ∈ univ.filter (fun y => y ∈ C), ψ (y ⬝ᵥ u) :=
    Finset.sum_nbij' (· + y₀) (· - y₀)
      (fun y hy => by simpa using C.add_mem (by simpa using hy) hy₀)
      (fun y hy => by simpa using C.sub_mem (by simpa using hy) hy₀)
      (fun y _ => add_sub_cancel_right y y₀) (fun y _ => sub_add_cancel y y₀) fun _ _ => rfl
  simp only [add_dotProduct, hy₀u, AddChar.map_add_eq_mul, ← Finset.sum_mul] at h1
  have h2 : (ψ c - 1) * ∑ y ∈ univ.filter (fun y => y ∈ C), ψ (y ⬝ᵥ u) = 0 := by
    rw [sub_mul, one_mul, mul_comm, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc)

open Classical in
/-- The entries of the Fourier-basis projector onto `C` vanish between words whose difference
is not orthogonal to `C`. -/
theorem fourierDiag_apply_eq_zero (hψ : ψ ≠ 1) (C : Submodule F (ι → F)) {x x' : ι → F}
    (h : ∃ y ∈ C, y ⬝ᵥ (x' - x) ≠ 0) : fourierDiag ψ (fun y => y ∈ C) x x' = 0 := by
  rw [fourierDiag, Matrix.mul_apply]
  simp only [diagProj, mul_diagonal, conjTranspose_apply, fourierMat, star_mul',
    BellPair.star_amp, star_addChar]
  have hterm : ∀ y : ι → F, BellPair.amp (ι → F) * ψ (-(y ⬝ᵥ x)) * (if y ∈ C then 1 else 0) *
      (BellPair.amp (ι → F) * ψ (y ⬝ᵥ x')) = BellPair.amp (ι → F) * BellPair.amp (ι → F) *
        (if y ∈ C then ψ (y ⬝ᵥ (x' - x)) else 0) := fun y => by
    split_ifs
    · rw [dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    · ring
  simp only [hterm, ← Finset.mul_sum, ← Finset.sum_filter, sum_filter_mem_addChar_eq_zero hψ C h,
    mul_zero]

open Classical in
/-- **The two projectors of a CSS code commute** when `C_Z^⊥ ⊆ C_X`. -/
theorem diagProj_mul_fourierDiag_comm (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F))
    (hcss : ∀ u : ι → F, (∀ y ∈ CZ, y ⬝ᵥ u = 0) → u ∈ CX) :
    diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ) =
      fourierDiag ψ (fun y => y ∈ CZ) * diagProj (fun x => x ∈ CX) := by
  ext x x'
  rw [diagProj, diagonal_mul, mul_diagonal]
  by_cases h : ∃ y ∈ CZ, y ⬝ᵥ (x' - x) ≠ 0
  · rw [fourierDiag_apply_eq_zero hψ CZ h, mul_zero, zero_mul]
  · push Not at h
    have hmem : x' - x ∈ CX := hcss _ h
    have hiff : x ∈ CX ↔ x' ∈ CX := ⟨fun hx => by simpa using CX.add_mem hmem hx,
      fun hx' => by simpa using CX.sub_mem hx' hmem⟩
    simp only [hiff]
    ring

open Classical in
theorem fourierDiag_mul_self (hψ : ψ ≠ 1) (P : (ι → F) → Prop) :
    fourierDiag ψ P * fourierDiag ψ P = fourierDiag ψ P := by
  rw [fourierDiag]
  simp only [Matrix.mul_assoc, fourierMat_mul_conjTranspose_mul hψ]
  rw [← Matrix.mul_assoc (diagProj P) (diagProj P), diagProj_mul_self]

open Classical in
theorem conjTranspose_fourierDiag (P : (ι → F) → Prop) :
    (fourierDiag ψ P)ᴴ = fourierDiag ψ P := by
  rw [fourierDiag, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_diagProj, Matrix.mul_assoc]

open Classical in
/-- The code space of the CSS code `(C_X, C_Z)`: the states supported on `C_X` in the
computational basis and on `C_Z` in the Fourier basis. -/
noncomputable def cssSpace (ψ : AddChar F ℂ) (CX CZ : Submodule F (ι → F)) : QCode (ι → F) where
  carrier := {v | diagProj (fun x => x ∈ CX) *ᵥ v = v ∧ fourierDiag ψ (fun y => y ∈ CZ) *ᵥ v = v}
  add_mem' := fun ha hb => ⟨by rw [mulVec_add, ha.1, hb.1], by rw [mulVec_add, ha.2, hb.2]⟩
  zero_mem' := ⟨mulVec_zero _, mulVec_zero _⟩
  smul_mem' := fun c v hv => ⟨by rw [mulVec_smul, hv.1], by rw [mulVec_smul, hv.2]⟩

/-- **An isometry onto the common fixed space of two commuting orthogonal projectors** has
`U U† = P_X P_Z`. -/
theorem mul_conjTranspose_eq_of_range {n K : Type} [Fintype n] [Fintype K]
    [DecidableEq K] {PX PZ : Matrix n n ℂ} (hX : PX * PX = PX) (hZ : PZ * PZ = PZ)
    (hXH : PXᴴ = PX) (hZH : PZᴴ = PZ) (hcomm : PX * PZ = PZ * PX) {U : Matrix n K ℂ}
    (hU : Uᴴ * U = 1) (hrange : ∀ v, (PX *ᵥ v = v ∧ PZ *ᵥ v = v) ↔ ∃ φ, U *ᵥ φ = v) :
    U * Uᴴ = PX * PZ := by
  classical
  have hfix : ∀ v, PX *ᵥ v = v → PZ *ᵥ v = v → (PX * PZ) *ᵥ v = v := fun v h1 h2 => by
    rw [← mulVec_mulVec, h2, h1]
  have hP : ∀ φ, (U * Uᴴ) *ᵥ (U *ᵥ φ) = U *ᵥ φ := fun φ => by
    rw [mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]
  have h1 : PX * PZ * (U * Uᴴ) = U * Uᴴ := by
    refine Matrix.mulVecLin_injective (LinearMap.ext fun w => ?_)
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec]
    obtain ⟨h1, h2⟩ := (hrange _).2 ⟨Uᴴ *ᵥ w, by rw [mulVec_mulVec]⟩
    exact hfix _ h1 h2
  have h2 : U * Uᴴ * (PX * PZ) = PX * PZ := by
    refine Matrix.mulVecLin_injective (LinearMap.ext fun w => ?_)
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec]
    obtain ⟨φ, hφ⟩ := (hrange ((PX * PZ) *ᵥ w)).1 ⟨by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hX], by
      rw [mulVec_mulVec, hcomm, ← Matrix.mul_assoc, hZ]⟩
    rw [← hφ, hP]
  have hPH : (U * Uᴴ)ᴴ = U * Uᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hQH : (PX * PZ)ᴴ = PX * PZ := by
    rw [conjTranspose_mul, hXH, hZH, hcomm]
  calc U * Uᴴ = (U * Uᴴ)ᴴ := hPH.symm
    _ = (PX * PZ * (U * Uᴴ))ᴴ := by rw [h1]
    _ = U * Uᴴ * (PX * PZ) := by rw [conjTranspose_mul, hPH, hQH]
    _ = PX * PZ := h2

open Classical in
/-- **The encoder of a CSS code realizes its projector**: for every encoder `U` of the code space
of the CSS code `(C_X, C_Z)` with `C_Z^⊥ ⊆ C_X`, `U U† = Π_X Π_Z`. -/
theorem Encoder.mul_conjTranspose_eq_codeProj (hψ : ψ ≠ 1) {CX CZ : Submodule F (ι → F)}
    (hcss : ∀ u : ι → F, (∀ y ∈ CZ, y ⬝ᵥ u = 0) → u ∈ CX) {K : Type} [Fintype K]
    [DecidableEq K] (U : Encoder (cssSpace ψ CX CZ) K) :
    U.toMatrix * U.toMatrixᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ) := by
  refine mul_conjTranspose_eq_of_range (diagProj_mul_self _) (fourierDiag_mul_self hψ _)
    (conjTranspose_diagProj _) (conjTranspose_fourierDiag _)
    (diagProj_mul_fourierDiag_comm hψ CX CZ hcss) U.isometry fun v => ?_
  have h := (SetLike.ext_iff.1 U.range_eq v).symm
  rw [LinearMap.mem_range] at h
  exact h

end CSS

/-! ### Binding: the decoded state is fixed once the sharing is consistent -/

section Binding

variable {N K : Type} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]

/-- **A decoder acting by scalars on two operators**: if `D_l G = a_l 1` and `D_l G' = a'_l 1`
for every Kraus operator of the channel `D`, then `D (G X G'†) = (G'† G) X`. -/
theorem map_mul_mul_conjTranspose_of_scalar {D : KrausFamily N K} (hD : D.IsTP)
    {G G' : Matrix N K ℂ} {a a' : D.Index → ℂ} (ha : ∀ l, D.op l * G = a l • 1)
    (ha' : ∀ l, D.op l * G' = a' l • 1) (X : Matrix K K ℂ) :
    D.map (G * X * G'ᴴ) = (G'ᴴ * G) * X := by
  have hsum := hD.conjTranspose_mul_mul_eq_sum G' G (1 : Matrix K K ℂ) (1 : Matrix K K ℂ)
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ha, ha'] at hsum
  rw [hsum, KrausFamily.map_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : D.op l * (G * X * G'ᴴ) * (D.op l)ᴴ = (D.op l * G) * X * (D.op l * G')ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, ha, ha']
  simp [conjTranspose_smul, smul_smul, mul_comm]

/-- The decoder applied to a sum of the blocks `W_p (W_p† Y W_{p'}) W_{p'}†`, where every `W_p`
is decoded to a scalar. -/
theorem map_sum_conj_eq {J : Type} (S : Finset J) (W : J → Matrix N K ℂ) {D : KrausFamily N K}
    (hD : D.IsTP) (hdec : ∀ p ∈ S, ∀ l, ∃ a : ℂ, D.op l * W p = a • 1) (Y : Matrix N N ℂ) :
    D.map (∑ p ∈ S, ∑ p' ∈ S, W p * ((W p)ᴴ * Y * W p') * (W p')ᴴ) =
      ∑ p ∈ S, ∑ p' ∈ S, ((W p')ᴴ * W p) * ((W p)ᴴ * Y * W p') := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => ?_
  choose a ha using hdec p hp
  choose a' ha' using hdec p' hp'
  exact map_mul_mul_conjTranspose_of_scalar hD ha ha' _

/-- The same after a channel `N` whose Kraus operators keep every `W_p` decodable to a
scalar: the channel does not change the decoded state. -/
theorem map_map_sum_conj_eq {J : Type} (S : Finset J) (W : J → Matrix N K ℂ)
    {D : KrausFamily N K} (hD : D.IsTP) {M : KrausFamily N N} (hM : M.IsTP)
    (hdec : ∀ i, ∀ p ∈ S, ∀ l, ∃ a : ℂ, D.op l * (M.op i * W p) = a • 1) (Y : Matrix N N ℂ) :
    D.map (M.map (∑ p ∈ S, ∑ p' ∈ S, W p * ((W p)ᴴ * Y * W p') * (W p')ᴴ)) =
      ∑ p ∈ S, ∑ p' ∈ S, ((W p')ᴴ * W p) * ((W p)ᴴ * Y * W p') := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => ?_
  rw [KrausFamily.map_apply M, map_sum]
  have hterm : ∀ i, D.map (M.op i * (W p * ((W p)ᴴ * Y * W p') * (W p')ᴴ) * (M.op i)ᴴ) =
      ((M.op i * W p')ᴴ * (M.op i * W p)) * ((W p)ᴴ * Y * W p') := fun i => by
    choose a ha using hdec i p hp
    choose a' ha' using hdec i p' hp'
    rw [← map_mul_mul_conjTranspose_of_scalar hD ha ha']
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [hterm, ← Finset.sum_mul]
  have hsum := hM.conjTranspose_mul_mul_eq_sum (1 : Matrix N N ℂ) 1 (W p') (W p)
  simp only [conjTranspose_one, Matrix.mul_one] at hsum
  rw [← hsum]

end Binding

/-! ### Decodability and binding of a consistent sharing -/

section Decoding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {ψ : AddChar F ℂ}

theorem isSupportedOn_shiftOp {H : Finset ι} {a : ι → F} (ha : a ∈ offSet H) :
    ManyBody.IsSupportedOn (shiftOp a) Hᶜ := by
  rw [mem_offSet] at ha
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · simp only [shiftOp, of_apply]
    refine ite_eq_right_iff.2 fun h => absurd ?_ hne
    rw [h, Pi.add_apply, ha v (by simpa using hv), add_zero]
  · simp only [shiftOp, of_apply]
    refine if_congr ⟨fun h => funext fun v => ?_, fun h => funext fun v => ?_⟩ rfl rfl
    · by_cases hv : v ∈ Hᶜ
      · rw [Pi.add_apply, ← h1 v hv, ← h2 v hv, h, Pi.add_apply]
      · rw [h4 v hv, Pi.add_apply, ha v (by simpa using hv), add_zero]
    · by_cases hv : v ∈ Hᶜ
      · rw [Pi.add_apply, h1 v hv, h2 v hv, h, Pi.add_apply]
      · rw [h3 v hv, Pi.add_apply, ha v (by simpa using hv), add_zero]

theorem isSupportedOn_phaseOp {H : Finset ι} {b : ι → F} (hb : b ∈ offSet H) :
    ManyBody.IsSupportedOn (phaseOp ψ b) Hᶜ := by
  rw [mem_offSet] at hb
  refine ⟨fun σ τ ⟨v, _, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · exact diagonal_apply_ne _ fun h => hne (h ▸ rfl)
  · have hiff : σ = τ ↔ σ' = τ' := ⟨fun h => funext fun v => ?_, fun h => funext fun v => ?_⟩
    · rw [phaseOp, diagonal_apply, diagonal_apply]
      by_cases h : σ = τ
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ Hᶜ
        · rw [h1 v hv]
        · rw [hb v (by simpa using hv), zero_mul, zero_mul]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h')]
    · by_cases hv : v ∈ Hᶜ
      · rw [← h1 v hv, ← h2 v hv, h]
      · exact h4 v hv
    · by_cases hv : v ∈ Hᶜ
      · rw [h1 v hv, h2 v hv, h]
      · exact h3 v hv

open Classical in
theorem isSupportedOn_pauliOp {H : Finset ι} {p : (ι → F) × (ι → F)}
    (hp : p ∈ offSet H ×ˢ offSet H) : ManyBody.IsSupportedOn (pauliOp ψ p.1 p.2) Hᶜ := by
  rw [mem_product] at hp
  exact (isSupportedOn_shiftOp hp.1).mul (isSupportedOn_phaseOp hp.2)

open Classical in
theorem natCast_card_mul_card_ne_zero (CX CZ : Submodule F (ι → F)) (H : Finset ι) :
    ((#((offSet H).filter fun a => a ∈ CX) * #((offSet H).filter fun a => a ∈ CZ) : ℕ) : ℂ) ≠
      0 := by
  have h0 : ∀ C : Submodule F (ι → F), (0 : ι → F) ∈ (offSet H).filter fun a => a ∈ C :=
    fun C => mem_filter.2 ⟨mem_offSet.2 fun _ _ => rfl, C.zero_mem⟩
  exact Nat.cast_ne_zero.2 (mul_ne_zero (card_ne_zero_of_mem (h0 CX))
    (card_ne_zero_of_mem (h0 CZ)))

open Classical in
/-- **The consistency projector is an average of conjugated code projectors**: with an isometry
`V` onto the code space of the CSS code (`V V† = Π_X Π_Z`), the product of the two consistency
projectors is `c⁻¹ ∑_{a, b} (X^a Z^b V)(X^a Z^b V)†` over the Pauli operators on the cheaters'
sites. -/
theorem consistentProj_eq_sum (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {K : Type} [Fintype K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ)) :
    diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H =
      ((#((offSet H).filter fun a => a ∈ CX) * #((offSet H).filter fun a => a ∈ CZ) : ℕ) :
          ℂ)⁻¹ •
        ∑ p ∈ offSet H ×ˢ offSet H, (pauliOp ψ p.1 p.2 * V) * (pauliOp ψ p.1 p.2 * V)ᴴ := by
  have h := sum_pauliOp_conj_codeProj hψ CX CZ H
  rw [← hV] at h
  have hterm : ∀ a b, pauliOp ψ a b * (V * Vᴴ) * (pauliOp ψ a b)ᴴ =
      (pauliOp ψ a b * V) * (pauliOp ψ a b * V)ᴴ := fun a b => by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [hterm] at h
  rw [Finset.sum_product, h, smul_smul, inv_mul_cancel₀ (natCast_card_mul_card_ne_zero CX CZ H),
    one_smul]

open Classical in
/-- **The two consistency projectors commute** (for a CSS code with an isometry onto its code
space): their product is Hermitian by the twirl identity. -/
theorem consistentProj_comm (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {K : Type} [Fintype K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ)) :
    diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H =
      fourierPassProj ψ CZ H * diagProj (AgreesOn CX H) := by
  have h := consistentProj_eq_sum hψ CX CZ H hV
  have hH : (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H)ᴴ =
      diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H := by
    rw [h, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← hH, conjTranspose_mul, conjTranspose_diagProj, conjTranspose_fourierPassProj]

open Classical in
/-- **Binding of a consistent sharing** (the decodability of verifiable quantum secret sharing,
Crépeau-Gottesman-Smith 2002). Let `(C_X, C_Z)` be a CSS code over `F` with an isometry `V` onto
its code space (`V V† = Π_X Π_Z`, e.g. any encoder, `VQSS.Encoder.mul_conjTranspose_eq_codeProj`)
and let `D` be a channel decoding every error supported on the cheaters' sites `Hᶜ`. If an
operator `Y` (a state, or a block of a state with an environment) is **consistent in both
frames**: fixed on both sides by the projector onto the words agreeing with `C_X` on the honest
sites and by the Fourier-basis projector onto the words agreeing with `C_Z` on the honest sites
(what the two checks of the VQSS verification certify,
`VQSS.average_afterRounds_bad_or_fourierBad_le`), then **any channel `M` of the cheaters**
(Kraus operators supported on `Hᶜ`) leaves the decoded state unchanged: `D (M Y) = D Y`. The
secret is fixed at the end of the sharing phase. -/
theorem map_map_eq_map_of_consistent (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {K : Type} [Fintype K] [DecidableEq K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    {D : KrausFamily (ι → F) K} (hD : D.IsTP)
    (hdec : ∀ E : Matrix (ι → F) (ι → F) ℂ, ManyBody.IsSupportedOn E Hᶜ → ∀ l, ∃ a : ℂ,
      D.op l * E * V = a • 1)
    {M : KrausFamily (ι → F) (ι → F)} (hM : M.IsTP) (hMs : ∀ i, ManyBody.IsSupportedOn (M.op i) Hᶜ)
    {Y : Matrix (ι → F) (ι → F) ℂ}
    (hY : diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H * Y *
      (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H) = Y) :
    D.map (M.map Y) = D.map Y := by
  rw [consistentProj_eq_sum hψ CX CZ H hV] at hY
  set c := ((#((offSet H).filter fun a => a ∈ CX) * #((offSet H).filter fun a => a ∈ CZ) : ℕ) :
    ℂ)
  set S : Finset ((ι → F) × (ι → F)) := offSet H ×ˢ offSet H
  set W : (ι → F) × (ι → F) → Matrix (ι → F) K ℂ := fun p => pauliOp ψ p.1 p.2 * V
  have hexpand : (c⁻¹ • ∑ p ∈ S, W p * (W p)ᴴ) * Y * (c⁻¹ • ∑ p ∈ S, W p * (W p)ᴴ) =
      (c⁻¹ * c⁻¹) • ∑ p ∈ S, ∑ p' ∈ S, W p * ((W p)ᴴ * Y * W p') * (W p')ᴴ := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul,
      Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp only [Matrix.mul_assoc]
  have hW : ∀ p ∈ S, ∀ l, ∃ a : ℂ, D.op l * W p = a • 1 := fun p hp l => by
    obtain ⟨a, ha⟩ := hdec _ (isSupportedOn_pauliOp (ψ := ψ) hp) l
    exact ⟨a, by rw [← ha, Matrix.mul_assoc]⟩
  have hMW : ∀ i, ∀ p ∈ S, ∀ l, ∃ a : ℂ, D.op l * (M.op i * W p) = a • 1 := fun i p hp l => by
    obtain ⟨a, ha⟩ := hdec _ ((hMs i).mul (isSupportedOn_pauliOp (ψ := ψ) hp)) l
    exact ⟨a, by rw [← ha]; simp only [W, Matrix.mul_assoc]⟩
  rw [← hY, hexpand, map_smul, map_smul, map_smul, map_map_sum_conj_eq S W hD hM hMW,
    map_sum_conj_eq S W hD hW]

open Classical in
/-- **The decoded secret does not depend on the decoder**: two channels that both decode the
errors on the cheaters' sites give the same output on a consistent sharing. -/
theorem map_eq_map_of_consistent (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {K : Type} [Fintype K] [DecidableEq K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    {D D' : KrausFamily (ι → F) K} (hD : D.IsTP) (hD' : D'.IsTP)
    (hdec : ∀ E : Matrix (ι → F) (ι → F) ℂ, ManyBody.IsSupportedOn E Hᶜ → ∀ l, ∃ a : ℂ,
      D.op l * E * V = a • 1)
    (hdec' : ∀ E : Matrix (ι → F) (ι → F) ℂ, ManyBody.IsSupportedOn E Hᶜ → ∀ l, ∃ a : ℂ,
      D'.op l * E * V = a • 1)
    {Y : Matrix (ι → F) (ι → F) ℂ}
    (hY : diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H * Y *
      (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H) = Y) :
    D.map Y = D'.map Y := by
  rw [consistentProj_eq_sum hψ CX CZ H hV] at hY
  set S : Finset ((ι → F) × (ι → F)) := offSet H ×ˢ offSet H
  set W : (ι → F) × (ι → F) → Matrix (ι → F) K ℂ := fun p => pauliOp ψ p.1 p.2 * V
  set c := ((#((offSet H).filter fun a => a ∈ CX) * #((offSet H).filter fun a => a ∈ CZ) : ℕ) :
    ℂ)
  have hexpand : (c⁻¹ • ∑ p ∈ S, W p * (W p)ᴴ) * Y * (c⁻¹ • ∑ p ∈ S, W p * (W p)ᴴ) =
      (c⁻¹ * c⁻¹) • ∑ p ∈ S, ∑ p' ∈ S, W p * ((W p)ᴴ * Y * W p') * (W p')ᴴ := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul,
      Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp only [Matrix.mul_assoc]
  have hW : ∀ (D₀ : KrausFamily (ι → F) K), (∀ E : Matrix (ι → F) (ι → F) ℂ,
      ManyBody.IsSupportedOn E Hᶜ → ∀ l, ∃ a : ℂ, D₀.op l * E * V = a • 1) →
      ∀ p ∈ S, ∀ l, ∃ a : ℂ, D₀.op l * W p = a • 1 := fun D₀ h p hp l => by
    obtain ⟨a, ha⟩ := h _ (isSupportedOn_pauliOp (ψ := ψ) hp) l
    exact ⟨a, by rw [← ha, Matrix.mul_assoc]⟩
  rw [← hY, hexpand, map_smul, map_smul, map_sum_conj_eq S W hD (hW D hdec),
    map_sum_conj_eq S W hD' (hW D' hdec')]

open Classical in
/-- **Binding for states**: for a positive semidefinite `σ` it suffices that both consistency
projectors fix `σ` from the left (the passing outcome of the two checks has probability one). -/
theorem map_map_eq_map_of_posSemidef (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F))
    (H : Finset ι) {K : Type} [Fintype K] [DecidableEq K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    {D : KrausFamily (ι → F) K} (hD : D.IsTP)
    (hdec : ∀ E : Matrix (ι → F) (ι → F) ℂ, ManyBody.IsSupportedOn E Hᶜ → ∀ l, ∃ a : ℂ,
      D.op l * E * V = a • 1)
    {M : KrausFamily (ι → F) (ι → F)} (hM : M.IsTP) (hMs : ∀ i, ManyBody.IsSupportedOn (M.op i) Hᶜ)
    {σ : Matrix (ι → F) (ι → F) ℂ} (hσ : σ.PosSemidef)
    (hX : diagProj (AgreesOn CX H) * σ = σ) (hZ : fourierPassProj ψ CZ H * σ = σ) :
    D.map (M.map σ) = D.map σ := by
  refine map_map_eq_map_of_consistent hψ CX CZ H hV hD hdec hM hMs ?_
  have hX' : σ * diagProj (AgreesOn CX H) = σ := by
    have h := congrArg conjTranspose hX
    rwa [conjTranspose_mul, conjTranspose_diagProj, hσ.isHermitian.eq] at h
  have hZ' : σ * fourierPassProj ψ CZ H = σ := by
    have h := congrArg conjTranspose hZ
    rwa [conjTranspose_mul, conjTranspose_fourierPassProj, hσ.isHermitian.eq] at h
  rw [Matrix.mul_assoc _ _ σ, hZ, hX, ← Matrix.mul_assoc, hX', hZ']

open Classical in
/-- The product of the two consistency projectors is a projector. -/
theorem consistentProj_mul_self (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {K : Type} [Fintype K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ)) :
    diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H *
        (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H) =
      diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H := by
  calc _ = diagProj (AgreesOn CX H) * (fourierPassProj ψ CZ H * diagProj (AgreesOn CX H)) *
        fourierPassProj ψ CZ H := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← consistentProj_comm hψ CX CZ H hV, ← Matrix.mul_assoc, diagProj_mul_self,
        Matrix.mul_assoc, fourierPassProj_mul_self hψ]

open Classical in
/-- **Binding after the consistency measurement**: the state `Π σ Π` post-selected on the
passing outcome of the projective consistency measurement `Π = Π_X^H Π_Z^H` is consistent, so
the cheaters cannot change its decoded state. -/
theorem map_map_conj_eq_map_conj (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {K : Type} [Fintype K] [DecidableEq K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    {D : KrausFamily (ι → F) K} (hD : D.IsTP)
    (hdec : ∀ E : Matrix (ι → F) (ι → F) ℂ, ManyBody.IsSupportedOn E Hᶜ → ∀ l, ∃ a : ℂ,
      D.op l * E * V = a • 1)
    {M : KrausFamily (ι → F) (ι → F)} (hM : M.IsTP) (hMs : ∀ i, ManyBody.IsSupportedOn (M.op i) Hᶜ)
    (σ : Matrix (ι → F) (ι → F) ℂ) :
    D.map (M.map (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H * σ *
        (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H))) =
      D.map (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H * σ *
        (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H)) := by
  refine map_map_eq_map_of_consistent hψ CX CZ H hV hD hdec hM hMs ?_
  have h := consistentProj_mul_self hψ CX CZ H hV
  calc _ = (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H *
        (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H)) * σ *
        ((diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H) *
          (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

/-- **The weight outside two commuting projectors** is at most the sum of the weights outside
each: `tr σ - tr (P Q σ) ≤ tr ((1 - P) σ) + tr ((1 - Q) σ)` for commuting orthogonal projectors
and `σ ≥ 0`. -/
theorem re_trace_sub_re_trace_mul_mul_le {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P Q σ : Matrix Ω Ω ℂ} (hP : Pᴴ = P) (hPP : P * P = P) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hPQ : P * Q = Q * P) (hσ : σ.PosSemidef) :
    σ.trace.re - (P * Q * σ).trace.re ≤ ((1 - P) * σ).trace.re + ((1 - Q) * σ).trace.re := by
  have hQ' : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQ]
  have hQQ' : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self, sub_zero]
  have hc : (1 - Q) * P = P * (1 - Q) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPQ]
  have hle := re_trace_mul_conj_proj_le hQ' hQQ' hP hPP hc hσ
  have hsplit : σ.trace - (P * Q * σ).trace =
      ((1 - P) * σ).trace + (P * (1 - Q) * σ).trace := by
    rw [← trace_sub, ← trace_add]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hmid : (P * (1 - Q) * σ).trace = ((1 - Q) * (P * σ * P)).trace := by
    calc (P * (1 - Q) * σ).trace = (P * P * (1 - Q) * σ).trace := by rw [hPP]
      _ = (P * ((1 - Q) * P) * σ).trace := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = ((1 - Q) * P * σ * P).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm]
      _ = ((1 - Q) * (P * σ * P)).trace := by simp only [Matrix.mul_assoc]
  have h := congrArg Complex.re hsplit
  rw [Complex.sub_re, Complex.add_re, hmid] at h
  linarith

open Classical in
/-- **Consistency in both frames up to `ε`**: if `σ ≥ 0` fails the bit-frame consistency with
weight `ε_X` and the phase-frame consistency with weight `ε_Z`, then the projective consistency
measurement `Π = Π_X^H Π_Z^H` passes with weight at least `tr σ - ε_X - ε_Z`; the post-selected
state is binding (`VQSS.map_map_conj_eq_map_conj`). The two weights are the quantities bounded
by the two checks of the verification (`VQSS.average_afterRounds_bad_or_fourierBad_le`). -/
theorem re_trace_consistentProj_ge (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {K : Type} [Fintype K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    {σ : Matrix (ι → F) (ι → F) ℂ} (hσ : σ.PosSemidef) :
    σ.trace.re - (diagProj (fun x => ¬ AgreesOn CX H x) * σ).trace.re -
        ((fourierMat ψ)ᴴ * diagProj (fun y => ¬ AgreesOn CZ H y) * fourierMat ψ * σ).trace.re ≤
      (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H * σ).trace.re := by
  have h1 : 1 - diagProj (AgreesOn CX H) = diagProj (fun x => ¬ AgreesOn CX H x) := by
    rw [← diagProj_true, diagProj, diagProj, diagProj, diagonal_sub]
    congr 1
    funext x
    split_ifs <;> simp_all
  have h2 : 1 - fourierPassProj ψ CZ H =
      (fourierMat ψ)ᴴ * diagProj (fun y => ¬ AgreesOn CZ H y) * fourierMat ψ := by
    have h1' : diagProj (fun y => ¬ AgreesOn CZ H y) = 1 - diagProj (AgreesOn CZ H) := by
      rw [← diagProj_true, diagProj, diagProj, diagProj, diagonal_sub]
      congr 1
      funext x
      split_ifs <;> simp_all
    rw [h1', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, conjTranspose_fourierMat_mul hψ,
      fourierPassProj]
  have h := re_trace_sub_re_trace_mul_mul_le (conjTranspose_diagProj _) (diagProj_mul_self _)
    (conjTranspose_fourierPassProj ψ CZ H) (fourierPassProj_mul_self hψ CZ H)
    (consistentProj_comm hψ CX CZ H hV) hσ
  rw [h1, h2] at h
  linarith

end Decoding

end VQSS
