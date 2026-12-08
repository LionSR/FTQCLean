/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCorrect
import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# Correctness implies correctness for \*-decoding (Proposition 14.3)

Gottesman's Proposition 14.3 states that a rectangle or exRec that is correct (the ideal decoder
after it equals the ideal gate after the ideal decoder) is correct for \*-decoding (the syndrome
register is kept, and on it acts some map `ℰ`, possibly interacting with a memory held by the
adversary). The proof purifies both sides, uses the Choi–Jamiołkowski isomorphism to turn the
equality of the syndrome-traced CP maps into an equality of reduced states, and invokes the
unitary freedom of purifications (eq. (14.25)). This file formalizes that argument.

## The model

The left-hand side is a CP map with Kraus operators `K b` into `L' × R'` (logical output,
syndrome), the right-hand side a CP map with Kraus operators `J c` into `L × R` followed by the
ideal gate `G` on `L`. Their purifications are the Stinespring isometries; the adversary holds
the purifying registers `B` and `C` (the Kraus indices). Reshaped as matrices from
`L × input` to `syndrome × adversary` (`HilbertExRec.stineMat`), their Gram matrices are the
Choi matrices of the syndrome-traced CP maps (`partialTraceRight_kraus_apply`).

## Main statements

* `HilbertExRec.exists_unitary_of_partialTraceRight_eq` (**eq. (14.25)**): two purifications of
  the same state differ by a unitary on the purifying register.
* `HilbertExRec.exists_isometry_mul_eq_of_conjTranspose_mul_eq`: the same with different
  purifying registers, through an isometry.
* `HilbertExRec.partialTraceRight_kraus_eq_iff`: equality of syndrome-traced CP maps is equality
  of Choi matrices.
* `HilbertExRec.exists_starIsometry_of_partialTraceRight_eq` (**Proposition 14.3**): if the
  syndrome-traced CP maps agree, an isometry of syndrome and adversary register turns the
  right-hand side into the left-hand side Kraus operator by Kraus operator.
* `HilbertExRec.partialTraceRight_eq_of_starIsometry`: the converse (discarding the syndrome).
* `Gadget.exRec_exists_starIsometry_of_good` (**Corollary 14.4**, via Proposition 14.3): a good
  one-block exRec is correct for \*-decoding.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.8, Proposition 14.3 (eqs. (14.24)–(14.25)), Corollary 14.4.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertExRec

section Freedom

variable {S E₁ E₂ : Type*} [Finite S] [Fintype E₁] [Fintype E₂] [DecidableEq E₂]

/-- **Freedom in the choice of a purification, with different purifying registers.** Two
matrices `A : E₁ × S` and `B : E₂ × S` with the same Gram matrix, `A† A = B† B`, are related by
`A = W B` where `W : E₂ → E₁` is the first block of an isometry `(W, Y) : E₂ → E₁ ⊕ E₂`
(`W† W + Y† Y = 1`) whose second block annihilates `B`. -/
theorem exists_isometry_mul_eq_of_conjTranspose_mul_eq (A : Matrix E₁ S ℂ) (B : Matrix E₂ S ℂ)
    (h : Aᴴ * A = Bᴴ * B) :
    ∃ (W : Matrix E₁ E₂ ℂ) (Y : Matrix E₂ E₂ ℂ), Wᴴ * W + Yᴴ * Y = 1 ∧ A = W * B ∧ Y * B = 0 := by
  classical
  set A' : Matrix (E₁ ⊕ E₂) S ℂ := Matrix.of fun e s => Sum.elim (fun e₁ => A e₁ s) (fun _ => 0) e
  set B' : Matrix (E₁ ⊕ E₂) S ℂ := Matrix.of fun e s => Sum.elim (fun _ => 0) (fun e₂ => B e₂ s) e
  have hGram : A'ᴴ * A' = B'ᴴ * B' := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type] at this ⊢
    simpa [A', B'] using this
  obtain ⟨U, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq A' B' hGram
  have hUU : (U : Matrix (E₁ ⊕ E₂) (E₁ ⊕ E₂) ℂ)ᴴ * (U : Matrix _ _ ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  set Um : Matrix (E₁ ⊕ E₂) (E₁ ⊕ E₂) ℂ := (U : Matrix (E₁ ⊕ E₂) (E₁ ⊕ E₂) ℂ)
  refine ⟨Matrix.of fun e₁ e₂ => Um (Sum.inl e₁) (Sum.inr e₂),
    Matrix.of fun e₂ e₂' => Um (Sum.inr e₂) (Sum.inr e₂'), ?_, ?_, ?_⟩
  · ext a b
    have := congrFun (congrFun hUU (.inr a)) (.inr b)
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Matrix.one_apply,
      Sum.inr.injEq] at this
    simpa [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply] using this
  · ext e₁ s
    have := congrFun (congrFun hU (.inl e₁)) s
    simpa [A', B', Matrix.mul_apply, Fintype.sum_sum_type] using this
  · ext e₂ s
    have := congrFun (congrFun hU (.inr e₂)) s
    simpa [A', B', Matrix.mul_apply, Fintype.sum_sum_type, eq_comm] using this

end Freedom

section Purification

variable {Sys Env : Type*} [Fintype Sys] [DecidableEq Sys] [Fintype Env] [DecidableEq Env]

/-- **Unitary freedom of purifications** (Gottesman, Proposition 14.3, proof, eq. (14.25)). Two
pure states `ψ₁`, `ψ₂` of `Sys ⊗ Env` with the same reduced state on `Sys` differ by a unitary
`U` acting on `Env` alone: `ψ₁ = (1 ⊗ U) ψ₂`. -/
theorem exists_unitary_of_partialTraceRight_eq (ψ₁ ψ₂ : Sys × Env → ℂ)
    (h : partialTraceRight (vecMulVec ψ₁ (star ψ₁)) =
      partialTraceRight (vecMulVec ψ₂ (star ψ₂))) :
    ∃ U ∈ Matrix.unitaryGroup Env ℂ, ψ₁ = ((1 : Matrix Sys Sys ℂ) ⊗ₖ U) *ᵥ ψ₂ := by
  set M₁ : Matrix Env Sys ℂ := Matrix.of fun e s => ψ₁ (s, e)
  set M₂ : Matrix Env Sys ℂ := Matrix.of fun e s => ψ₂ (s, e)
  have hGram : M₁ᴴ * M₁ = M₂ᴴ * M₂ := by
    ext s s'
    have := congrFun (congrFun h s') s
    simp only [partialTraceRight_apply, vecMulVec_apply, Pi.star_apply] at this
    simp only [Matrix.mul_apply, conjTranspose_apply, M₁, M₂, Matrix.of_apply]
    simpa only [mul_comm] using this
  obtain ⟨U, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq M₁ M₂ hGram
  refine ⟨U, U.2, funext fun p => ?_⟩
  have := congrFun (congrFun hU p.2) p.1
  simp only [M₁, M₂, Matrix.mul_apply, Matrix.of_apply] at this
  rw [this, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single p.1 (fun s _ hs => by simp [one_apply, Ne.symm hs]) (by simp)]
  simp [one_apply]

end Purification

/-! ### Proposition 14.3: correct implies correct for \*-decoding -/

section StarCorrect

variable {L L' R R' X B C : Type*}

/-- Reordering a fourfold sum. -/
theorem sum_comm4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The Stinespring isometry of a Kraus family, reshaped: its entries are those of the Kraus
operators `K b`, with the syndrome `r` and the Kraus index `b` (the adversary's register) as the
row and the logical output and the input as the column. Its Gram matrix is the Choi matrix of
the CP map with the syndrome register traced out (`partialTraceRight_kraus_apply`). -/
def stineMat (K : B → Matrix (L × R) X ℂ) : Matrix (R × B) (L × X) ℂ :=
  Matrix.of fun e p => K e.2 (p.1, e.1) p.2

/-- The CP map with Kraus operators `K b`, with the syndrome register traced out, in terms of the
Gram matrix of `stineMat K`. -/
theorem partialTraceRight_kraus_apply [Fintype R] [Fintype X] [Fintype B]
    (K : B → Matrix (L × R) X ℂ) (ρ : Matrix X X ℂ) (l l' : L) :
    partialTraceRight (∑ b, K b * ρ * (K b)ᴴ) l l' =
      ∑ x, ∑ x', ρ x x' * ((stineMat K)ᴴ * stineMat K) (l', x') (l, x) := by
  simp only [partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    stineMat, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm4]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Equality of syndrome-traced CP maps is equality of Choi matrices.** Two Kraus families with
the same logical output and input (possibly different syndrome registers and Kraus indices) give
the same CP map once the syndrome register is traced out exactly when the Gram matrices of their
reshaped Stinespring isometries agree; these are the Choi matrices `tr_S ρ_L`, `tr_S ρ_R` of the
proof of Proposition 14.3. -/
theorem partialTraceRight_kraus_eq_iff [Fintype R] [Fintype X] [Fintype B] {R₂ B₂ : Type*}
    [Fintype R₂] [Fintype B₂]
    (K : B → Matrix (L × R) X ℂ) (J : B₂ → Matrix (L × R₂) X ℂ) :
    (∀ ρ : Matrix X X ℂ, partialTraceRight (∑ b, K b * ρ * (K b)ᴴ) =
        partialTraceRight (∑ c, J c * ρ * (J c)ᴴ)) ↔
      (stineMat K)ᴴ * stineMat K = (stineMat J)ᴴ * stineMat J := by
  constructor
  · intro h
    classical
    ext ⟨l', x'⟩ ⟨l, x⟩
    have := congrFun (congrFun (h (Matrix.single x x' 1)) l) l'
    simp only [partialTraceRight_kraus_apply, Matrix.single_apply] at this
    simpa [ite_and] using this
  · intro h ρ
    ext l l'
    rw [partialTraceRight_kraus_apply, partialTraceRight_kraus_apply, h]

/-- Applying an operator `G` to the logical output of a Kraus family commutes with tracing out
the syndrome register. -/
theorem partialTraceRight_kronecker_one_kraus [Fintype L] [Fintype R] [DecidableEq R] [Fintype X]
    [Fintype C] (G : Matrix L' L ℂ)
    (J : C → Matrix (L × R) X ℂ) (ρ : Matrix X X ℂ) :
    partialTraceRight (∑ c, ((G ⊗ₖ (1 : Matrix R R ℂ)) * J c) * ρ *
        ((G ⊗ₖ (1 : Matrix R R ℂ)) * J c)ᴴ) =
      G * partialTraceRight (∑ c, J c * ρ * (J c)ᴴ) * Gᴴ := by
  rw [partialTraceRight_sum, partialTraceRight_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← partialTraceRight_kronecker_conj_of_right_isometry G (1 : Matrix R R ℂ) (by simp)]
  congr 1
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- An entry of `(G ⊗ 1) J`. -/
theorem kronecker_one_mul_apply {Z : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    (G : Matrix L' L ℂ) (J : Matrix (L × R) Z ℂ) (l' : L') (r : R) (x : Z) :
    ((G ⊗ₖ (1 : Matrix R R ℂ)) * J) (l', r) x = ∑ l, G l' l * J (l, r) x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [one_apply, Ne.symm hr']) (by simp)]
  simp [one_apply]

/-- The block `W b c` of a matrix on (syndrome × adversary register): from the input syndrome and
the input adversary register `c` to the output syndrome and the output register `b`. -/
def blockOf (W : Matrix (R' × B) (R × C) ℂ) (b : B) (c : C) : Matrix R' R ℂ :=
  Matrix.of fun r' r => W (r', b) (r, c)

/-- The blocks of the Stinespring isometry of `∑ c (G ⊗ W b c) J c`. -/
theorem stineMat_sum_kronecker [Fintype L] [Fintype R] [DecidableEq R] [Fintype C]
    (G : Matrix L' L ℂ)
    (W : Matrix (R' × B) (R × C) ℂ) (J : C → Matrix (L × R) X ℂ) :
    stineMat (fun b => ∑ c, (G ⊗ₖ blockOf W b c) * J c) =
      W * stineMat (fun c => (G ⊗ₖ (1 : Matrix R R ℂ)) * J c) := by
  ext ⟨r', b⟩ ⟨l', x⟩
  conv_rhs => rw [Matrix.mul_apply]
  simp only [stineMat, blockOf, Matrix.of_apply, Matrix.sum_apply, kronecker_one_mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.of_apply,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The block `Y c` of a matrix from (syndrome × adversary register) to a register `Z`. -/
def blockY {Z : Type*} (Y : Matrix Z (R × C) ℂ) (c : C) : Matrix Z R ℂ :=
  Matrix.of fun z r => Y z (r, c)

theorem sum_kronecker_blockY_apply {Z : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    [Fintype C] (G : Matrix L' L ℂ) (Y : Matrix Z (R × C) ℂ) (J : C → Matrix (L × R) X ℂ)
    (l' : L') (z : Z) (x : X) :
    (∑ c, (G ⊗ₖ blockY Y c) * J c) (l', z) x =
      (Y * stineMat (fun c => (G ⊗ₖ (1 : Matrix R R ℂ)) * J c)) z (l', x) := by
  conv_rhs => rw [Matrix.mul_apply]
  simp only [stineMat, blockY, Matrix.of_apply, Matrix.sum_apply, kronecker_one_mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.of_apply,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The isometry condition `W† W + Y† Y = 1` on (syndrome × adversary register), block by block
in the adversary register. -/
theorem isometry_iff_blocks {Z : Type*} [Fintype Z] [Fintype R'] [Fintype B] [DecidableEq R]
    [DecidableEq C] (W : Matrix (R' × B) (R × C) ℂ) (Y : Matrix Z (R × C) ℂ) :
    Wᴴ * W + Yᴴ * Y = 1 ↔ ∀ c c', ∑ b, (blockOf W b c)ᴴ * blockOf W b c' +
      (blockY Y c)ᴴ * blockY Y c' = if c = c' then 1 else 0 := by
  have key : ∀ r c r' c', (Wᴴ * W + Yᴴ * Y) (r, c) (r', c') =
      (∑ b, (blockOf W b c)ᴴ * blockOf W b c' + (blockY Y c)ᴴ * blockY Y c') r r' := by
    intro r c r' c'
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply,
      blockOf, blockY, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  constructor
  · intro h c c'
    ext r r'
    rw [← key, h]
    by_cases hc : c = c' <;> simp [one_apply, hc]
  · intro h
    ext ⟨r, c⟩ ⟨r', c'⟩
    rw [key, h]
    by_cases hc : c = c' <;> simp [one_apply, hc]

/-- **Proposition 14.3: a correct rectangle is correct for \*-decoding** (Gottesman,
Proposition 14.3, eqs. (14.24)–(14.25)). Let `K b` be the Kraus operators of the \*-decoded
left-hand side (rectangle after the leading gadget, followed by the \*-decoder; logical output
`L'`, syndrome `R'`) and `J c` those of the \*-decoded right-hand side before the ideal gate `G`
(logical `L`, syndrome `R`). Suppose the rectangle is correct: after tracing out the syndrome
registers, the two sides agree as CP maps, `tr_{R'} K(ρ) = G tr_R J(ρ) G†` for every input `ρ`.
Then there is an isometry of the syndrome register together with the adversary's register, with
blocks `W b c : R → R'` and `Y c : R → R × C` (`∑_b W_bc† W_bc' + Y_c† Y_c' = δ_cc'`), such that
every Kraus operator of the left-hand side is `G ⊗ ℰ` applied to the right-hand side,
`K b = ∑_c (G ⊗ W b c) J c`, the branch `Y` never firing on the right-hand side,
`∑_c (G ⊗ Y c) J c = 0`. Here the adversary holds the Kraus indices `C` and `B`: this is the
interaction "with a persistent memory held by the adversary" of Definition 14.8. -/
theorem exists_starIsometry_of_partialTraceRight_eq [Fintype L] [Finite L'] [Fintype R]
    [DecidableEq R] [Fintype R'] [Fintype X] [Fintype B] [Fintype C] [DecidableEq C]
    (K : B → Matrix (L' × R') X ℂ) (J : C → Matrix (L × R) X ℂ) (G : Matrix L' L ℂ)
    (h : ∀ ρ : Matrix X X ℂ, partialTraceRight (∑ b, K b * ρ * (K b)ᴴ) =
      G * partialTraceRight (∑ c, J c * ρ * (J c)ᴴ) * Gᴴ) :
    ∃ (W : B → C → Matrix R' R ℂ) (Y : C → Matrix (R × C) R ℂ),
      (∀ c c', ∑ b, (W b c)ᴴ * W b c' + (Y c)ᴴ * Y c' = if c = c' then 1 else 0) ∧
      (∀ b, K b = ∑ c, (G ⊗ₖ W b c) * J c) ∧ ∑ c, (G ⊗ₖ Y c) * J c = 0 := by
  set J' : C → Matrix (L' × R) X ℂ := fun c => (G ⊗ₖ (1 : Matrix R R ℂ)) * J c
  have h' : ∀ ρ : Matrix X X ℂ, partialTraceRight (∑ b, K b * ρ * (K b)ᴴ) =
      partialTraceRight (∑ c, J' c * ρ * (J' c)ᴴ) := fun ρ => by
    rw [h ρ, partialTraceRight_kronecker_one_kraus]
  have hGram := (partialTraceRight_kraus_eq_iff K J').1 h'
  obtain ⟨W, Y, hWY, hK, hY⟩ := exists_isometry_mul_eq_of_conjTranspose_mul_eq _ _ hGram
  refine ⟨blockOf W, blockY Y, (isometry_iff_blocks W Y).1 hWY, fun b => ?_, ?_⟩
  · ext ⟨l', r'⟩ x
    have := congrFun (congrFun (stineMat_sum_kronecker G W J) (r', b)) (l', x)
    rw [← hK] at this
    exact this.symm
  · ext ⟨l', z⟩ x
    rw [sum_kronecker_blockY_apply, hY]
    rfl

/-- **Converse of Proposition 14.3: correct for \*-decoding implies correct** (Gottesman,
Section 14.4.2, p. 257: "we can simply discard the syndrome information on both sides"). If every
Kraus operator of the left-hand side is `G ⊗ ℰ` applied to the right-hand side for an isometry
`ℰ` of the syndrome register and the adversary's register, as in
`exists_starIsometry_of_partialTraceRight_eq`, the two sides agree as CP maps after the syndrome
registers are traced out. -/
theorem partialTraceRight_eq_of_starIsometry [Fintype L] [Fintype R]
    [DecidableEq R] [Fintype R'] [Fintype X] [Fintype B] [Fintype C] [DecidableEq C]
    (K : B → Matrix (L' × R') X ℂ) (J : C → Matrix (L × R) X ℂ) (G : Matrix L' L ℂ)
    (W : B → C → Matrix R' R ℂ) (Y : C → Matrix (R × C) R ℂ)
    (hWY : ∀ c c', ∑ b, (W b c)ᴴ * W b c' + (Y c)ᴴ * Y c' = if c = c' then 1 else 0)
    (hK : ∀ b, K b = ∑ c, (G ⊗ₖ W b c) * J c) (hY : ∑ c, (G ⊗ₖ Y c) * J c = 0)
    (ρ : Matrix X X ℂ) :
    partialTraceRight (∑ b, K b * ρ * (K b)ᴴ) =
      G * partialTraceRight (∑ c, J c * ρ * (J c)ᴴ) * Gᴴ := by
  set J' : C → Matrix (L' × R) X ℂ := fun c => (G ⊗ₖ (1 : Matrix R R ℂ)) * J c
  set W' : Matrix (R' × B) (R × C) ℂ := Matrix.of fun e f => W e.2 f.2 e.1 f.1
  set Y' : Matrix (R × C) (R × C) ℂ := Matrix.of fun z f => Y f.2 z f.1
  have hW : blockOf W' = W := rfl
  have hYb : blockY Y' = Y := rfl
  have hiso : W'ᴴ * W' + Y'ᴴ * Y' = 1 := (isometry_iff_blocks W' Y').2 (by rwa [hW, hYb])
  have hKW : stineMat K = W' * stineMat J' := by
    rw [← stineMat_sum_kronecker, hW]
    congr 1
    funext b
    exact hK b
  have hYΨ : Y' * stineMat J' = 0 := by
    ext z ⟨l', x⟩
    rw [← sum_kronecker_blockY_apply, hYb, hY]
    rfl
  have hGram : (stineMat K)ᴴ * stineMat K = (stineMat J')ᴴ * stineMat J' := by
    rw [hKW, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W'ᴴ,
      eq_sub_of_add_eq hiso, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hYΨ,
      Matrix.mul_zero, sub_zero]
  rw [(partialTraceRight_kraus_eq_iff K J').2 hGram ρ, partialTraceRight_kronecker_one_kraus]

end StarCorrect

end HilbertExRec

namespace Gadget

open HilbertExRec

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

/-- **Corollary 14.4 through Proposition 14.3: a good exRec is correct for \*-decoding**
(Gottesman, Corollary 14.4, proved as in the book). Under the hypotheses of
`Gadget.exRec_partialTraceRight_eq` (Theorem 14.1 as an equality of CP maps), there is an
isometry of the syndrome register and the adversary's register, with blocks `W p c` and `Y c`,
such that every Kraus operator of the \*-decoded exRec (indexed by the Kraus indices `p` of the
leading EC gadget and of the rectangle) is `U_L ⊗ W p c` applied to the \*-decoded leading EC
gadget, summed over the adversary's register `c`. -/
theorem exRec_exists_starIsometry_of_good {B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq C] [Nonempty lam] {t s₁ : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : U_Lᴴ * U_L = 1) (rect : B → Matrix (ι → F2) (ι → F2) ℂ)
    (hTP : ∑ b, (rect b)ᴴ * rect b = 1) (op₂ op₃ : B → Matrix (ι → F2) (ι → F2) ℂ)
    (s₂ s₃ : B → ℕ) (hrect : ∀ b, rect b = op₃ b * op₂ b)
    (h₂ : ∀ b, IsGa F z t U_L (op₂ b) (s₂ b)) (h₃ : ∀ b, IsEC F z t (op₃ b) (s₃ b))
    (hs : ∀ b, s₁ + s₂ b + s₃ b ≤ t) (lead : C → Matrix (ι → F2) (ι → F2) ℂ)
    (hlead : ∀ c ψ, lead c *ᵥ ψ ∈ S.errorSpace s₁) :
    ∃ (W : C × B → C → Matrix (κ → F2) (κ → F2) ℂ) (Y : C → Matrix ((κ → F2) × C) (κ → F2) ℂ),
      (∀ c c', ∑ p, (W p c)ᴴ * W p c' + (Y c)ᴴ * Y c' = if c = c' then 1 else 0) ∧
      (∀ p : C × B, (F.embed z)ᴴ * rect p.2 * lead p.1 =
        ∑ c, (U_L ⊗ₖ W p c) * ((F.embed z)ᴴ * lead c)) ∧
      ∑ c, (U_L ⊗ₖ Y c) * ((F.embed z)ᴴ * lead c) = 0 := by
  have hcp : ∀ ρ : Matrix (ι → F2) (ι → F2) ℂ,
      partialTraceRight (∑ p : C × B, ((F.embed z)ᴴ * rect p.2 * lead p.1) * ρ *
        ((F.embed z)ᴴ * rect p.2 * lead p.1)ᴴ) =
      U_L * partialTraceRight (∑ c, ((F.embed z)ᴴ * lead c) * ρ * ((F.embed z)ᴴ * lead c)ᴴ) *
        U_Lᴴ := fun ρ => by
    rw [Fintype.sum_prod_type]
    exact exRec_partialTraceRight_eq F z hU rect hTP op₂ op₃ s₂ s₃ hrect h₂ h₃ hs lead hlead ρ
  obtain ⟨W, Y, h₁, h₂, h₃⟩ := exists_starIsometry_of_partialTraceRight_eq
    (fun p : C × B => (F.embed z)ᴴ * rect p.2 * lead p.1) (fun c => (F.embed z)ᴴ * lead c) U_L hcp
  exact ⟨W, Y, h₁, h₂, h₃⟩

end Gadget
