/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BraidGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Fibonacci anyons and their representation of the braid group

The Fibonacci anyon `τ` is the simplest particle whose exchanges are universal for quantum
computation. Two of them have the total charge `1` (the vacuum) or `τ`: `τ × τ = 1 + τ`. The states
of `n` anyons in a line with the total charge `a` have a basis of *fusion paths*, the sequences of
the total charges of the first `j` anyons, `j = 0, …, n`: the path starts with the charge `1`, and
two consecutive charges are never both `1`. Without its last charge, a path to `1` is a path of
`n - 1` anyons to `τ`, and a path to `τ` is a path of `n - 1` anyons to either charge. This is the
definition of `FusionPath`; the dimensions are the Fibonacci numbers.

The exchange of two neighbours multiplies the state by `R₁ = exp (-4πi/5)` if the pair has the total
charge `1`, and by `R_τ = exp (3πi/5)` if it has the total charge `τ`. The matrix `F` changes
between the total charge of the pair and the total charge of the first two of three anyons. So the
exchange changes the charge between two charges `τ` of the path by `B = F R F`, and it is a phase
otherwise.

The proof of the braid relations uses the projector `C Cᴴ` on the pairs with the charge `1`, where
the isometry `C` inserts such a pair (`cup`). For neighbouring pairs `Cᴴ C' = φ⁻¹`, so the
projectors satisfy the Temperley–Lieb relations.

## Main definitions

* `Fibonacci.Charge`, `Fibonacci.FusionPath`: the charges and the fusion paths.
* `Fibonacci.fibF`, `Fibonacci.fibR`, `Fibonacci.fibB`: the matrices `F`, `R` and `B = F R F`.
* `Fibonacci.ext`: an operator on `n` anyons as an operator on `n + 1` anyons.
* `Fibonacci.braidLast`, `Fibonacci.braidMat`: the exchanges of two neighbours.
* `Fibonacci.fibRep`: the representation of the braid group on the fusion spaces.

## Main statements

* `Fibonacci.fibF_mul_fibF`, `Fibonacci.hexagon`: `F² = 1` and the hexagon equation.
* `Fibonacci.card_fusionPath`: the dimensions are Fibonacci numbers.
* `Fibonacci.braidLast_vac`, `Fibonacci.braidLast_tau`: the exchange of the last two anyons in the
  basis of fusion paths, with the matrix `B`.
* `Fibonacci.braidMat_braid`, `Fibonacci.braidMat_comm`: the braid relations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
introduction of Chapter 17, which cites that some topologically ordered systems allow universal
quantum computation by moving their excitations; the instance is that of M. H. Freedman, M. Larsen
and Z. Wang, *A modular functor which is universal for quantum computation*, Commun. Math. Phys. 227
(2002). The values of `F` and `R` are those of C. Nayak et al., Rev. Mod. Phys. 80 (2008).
-/

open Matrix
open scoped goldenRatio ComplexConjugate

namespace Fibonacci

/-! ### Charges and fusion paths -/

/-- The charges of the Fibonacci model: the vacuum and the anyon `τ`. -/
inductive Charge
  /-- The charge of the vacuum. -/
  | vac
  /-- The charge of one anyon. -/
  | tau
  deriving DecidableEq, Fintype

/-- **The fusion paths of `n` Fibonacci anyons with the total charge `a`.** A path to the vacuum
comes from the charge `τ`; a path to `τ` comes from the vacuum (`Sum.inl`) or from `τ`
(`Sum.inr`). -/
def FusionPath : ℕ → Charge → Type
  | 0, .vac => Unit
  | 0, .tau => Empty
  | n + 1, .vac => FusionPath n .tau
  | n + 1, .tau => FusionPath n .vac ⊕ FusionPath n .tau

instance instDecidableEqFusionPath : ∀ n a, DecidableEq (FusionPath n a)
  | 0, .vac => inferInstanceAs (DecidableEq Unit)
  | 0, .tau => inferInstanceAs (DecidableEq Empty)
  | n + 1, .vac => instDecidableEqFusionPath n .tau
  | n + 1, .tau =>
    have := instDecidableEqFusionPath n .vac
    have := instDecidableEqFusionPath n .tau
    inferInstanceAs (DecidableEq (FusionPath n .vac ⊕ FusionPath n .tau))

instance instFintypeFusionPath : ∀ n a, Fintype (FusionPath n a)
  | 0, .vac => inferInstanceAs (Fintype Unit)
  | 0, .tau => inferInstanceAs (Fintype Empty)
  | n + 1, .vac => instFintypeFusionPath n .tau
  | n + 1, .tau =>
    have := instFintypeFusionPath n .vac
    have := instFintypeFusionPath n .tau
    inferInstanceAs (Fintype (FusionPath n .vac ⊕ FusionPath n .tau))

/-- **The dimensions of the fusion spaces are Fibonacci numbers**: `n + 1` anyons have `F_n` states
with the charge of the vacuum and `F_{n+1}` states with the charge `τ`. -/
theorem card_fusionPath : ∀ n, Fintype.card (FusionPath (n + 1) .vac) = n.fib ∧
    Fintype.card (FusionPath (n + 1) .tau) = (n + 1).fib
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h₁, h₂⟩ := card_fusionPath n
    refine ⟨h₂, ?_⟩
    have h : Fintype.card (FusionPath (n + 2) .tau) =
        Fintype.card (FusionPath (n + 1) .vac) + Fintype.card (FusionPath (n + 1) .tau) :=
      Fintype.card_sum
    rw [h, h₁, h₂, Nat.fib_add_two]

/-! ### The constants -/

/-- `φ⁻¹`, the inverse of the golden ratio, as a complex number. -/
noncomputable def gi : ℂ := ((φ⁻¹ : ℝ) : ℂ)

/-- `φ^(-1/2)` as a complex number. -/
noncomputable def gs : ℂ := ((√φ⁻¹ : ℝ) : ℂ)

theorem inv_sq_add_inv : (φ⁻¹) ^ 2 + φ⁻¹ = 1 := by
  rw [Real.inv_goldenRatio]
  linear_combination Real.goldenConj_sq

theorem gi_sq_add_gi : gi ^ 2 + gi = 1 := by
  unfold gi
  exact_mod_cast inv_sq_add_inv

theorem gs_mul_gs : gs * gs = gi := by
  unfold gs gi
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 Real.goldenRatio_pos.le)]

theorem gi_ne_zero : gi ≠ 0 :=
  Complex.ofReal_ne_zero.2 (inv_ne_zero Real.goldenRatio_ne_zero)

theorem gs_ne_zero : gs ≠ 0 := fun h => gi_ne_zero (by rw [← gs_mul_gs, h, zero_mul])

@[simp] theorem star_gi : star gi = gi := Complex.conj_ofReal _

@[simp] theorem star_gs : star gs = gs := Complex.conj_ofReal _

/-- `R₁ = exp (-4πi/5)`, the phase of the exchange of two anyons with the total charge `1`. -/
noncomputable def rVac : ℂ := Complex.exp ((-(4 * Real.pi / 5) : ℝ) * Complex.I)

/-- `R_τ = exp (3πi/5)`, the phase of the exchange of two anyons with the total charge `τ`. -/
noncomputable def rTau : ℂ := Complex.exp ((3 * Real.pi / 5 : ℝ) * Complex.I)

theorem norm_rVac : ‖rVac‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_rTau : ‖rTau‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rTau_mul_star : rTau * star rTau = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_rTau]
  norm_num

/-- `R₁` is the square of `R_τ`. -/
theorem rVac_eq : rVac = rTau ^ 2 := by
  rw [rVac, rTau, ← Complex.exp_natCast_mul]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
  push_cast
  ring

theorem two_mul_cos : 2 * Real.cos (3 * Real.pi / 5) = -φ⁻¹ := by
  have h : 3 * Real.pi / 5 = Real.pi - 2 * (Real.pi / 5) := by ring
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h, Real.cos_pi_sub, Real.cos_two_mul, Real.cos_pi_div_five, Real.inv_goldenRatio,
    Real.goldenConj]
  linear_combination (-1 / 4 : ℝ) * h5

theorem rTau_add_star : rTau + star rTau = -gi := by
  rw [Complex.star_def, Complex.add_conj, rTau, Complex.exp_ofReal_mul_I_re, two_mul_cos, gi]
  push_cast
  ring

/-- The equation of `R_τ`, from which all relations of the model follow. -/
theorem rTau_sq : rTau ^ 2 = -gi * rTau - 1 := by
  linear_combination rTau * rTau_add_star - rTau_mul_star

theorem star_rTau : star rTau = -gi - rTau := by
  linear_combination rTau_add_star

theorem star_rVac : star rVac = star rTau ^ 2 := by
  rw [rVac_eq, star_pow]

theorem rVac_mul_star : rVac * star rVac = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_rVac]
  norm_num

/-- The relation of the phases that gives the braid relations. -/
theorem rTau_mul_rVac_add : rTau * rVac + gi ^ 2 * (rVac - rTau) ^ 2 = 0 := by
  have h := rTau_sq
  have hg := gi_sq_add_gi
  rw [rVac_eq]
  linear_combination gi ^ 2 * rTau ^ 2 * h + rTau ^ 3 * (-gi - 1) * hg

/-! ### The matrices `F`, `R` and `B` -/

/-- **The matrix `F`** of three anyons with the total charge `τ`, between the bases of the total
charge of the first two and of the last two. The index `0` is the charge `1`, and `1` is `τ`. -/
noncomputable def fibF : Matrix (Fin 2) (Fin 2) ℂ := !![gi, gs; gs, -gi]

/-- **The matrix `R`** of the exchange of two anyons, in the basis of their total charge. -/
noncomputable def fibR : Matrix (Fin 2) (Fin 2) ℂ := !![rVac, 0; 0, rTau]

/-- **The matrix `B = F R F`** of the exchange of the last two of three anyons, in the basis of the
total charge of the first two. -/
noncomputable def fibB : Matrix (Fin 2) (Fin 2) ℂ := fibF * fibR * fibF

theorem fibF_mul_fibF : fibF * fibF = 1 := by
  have h := gi_sq_add_gi
  have h' := gs_mul_gs
  rw [fibF, mul_fin_two, one_fin_two, show gi * gi + gs * gs = 1 by linear_combination h + h',
    show gi * gs + gs * -gi = 0 by ring, show gs * gi + -gi * gs = 0 by ring,
    show gs * gs + -gi * -gi = 1 by linear_combination h + h']

theorem fibF_conjTranspose : fibFᴴ = fibF := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fibF, conjTranspose_apply, -Complex.star_def]

/-- **The hexagon equation** of the Fibonacci model, `R F R = F diag(1, R_τ) F`: the exchange of one
anyon with two others, one after the other, is the exchange with the pair. A pair with the charge
`1` is passed freely. -/
theorem hexagon : fibR * fibF * fibR = fibF * !![1, 0; 0, rTau] * fibF := by
  have h := rTau_sq
  have hg := gi_sq_add_gi
  have h' := gs_mul_gs
  have h₀ : rTau ^ 2 * gs * rTau = gi * gs - gs * rTau * gi := by
    linear_combination gs * ((rTau - gi) * h + rTau * hg)
  rw [fibF, fibR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, rVac_eq]
  · linear_combination gi * (rTau ^ 2 - gi * rTau + gi ^ 2 - 1) * h +
      gi * (-(gi - 1) * rTau - 1) * hg - rTau * h'
  · linear_combination h₀
  · linear_combination h₀
  · linear_combination -gi * h - h'

/-- The entries of `B`: the exchange is `R_τ`, plus `R₁ - R_τ` on the pairs with the charge `1`. -/
theorem fibB_eq : fibB = !![rTau + (rVac - rTau) * (gi * gi), (rVac - rTau) * (gi * gs);
    (rVac - rTau) * (gs * gi), rTau + (rVac - rTau) * (gs * gs)] := by
  have h := gi_sq_add_gi
  have h' := gs_mul_gs
  rw [fibB, fibF, fibR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination rTau * h + rTau * h'
  · ring
  · ring
  · linear_combination rTau * h + rTau * h'

/-! ### Operators on the fusion spaces -/

/-- The linear maps from the states of `m` anyons to the states of `n` anyons that conserve the
total charge, by their matrices for the two charges. -/
abbrev Op (n m : ℕ) : Type := ∀ a, Matrix (FusionPath n a) (FusionPath m a) ℂ

/-- **An operator on the first anyons as an operator on one anyon more.** It acts on the path
without its last charge. -/
def ext {n m : ℕ} (X : Op n m) : Op (n + 1) (m + 1)
  | .vac => X .tau
  | .tau => fromBlocks (X .vac) 0 0 (X .tau)

theorem ext_mul {n m l : ℕ} (X : Op n m) (Y : Op m l) (a : Charge) :
    ext (fun a => X a * Y a) a = ext X a * ext Y a := by
  have h {A B A' B' C D : Type} [Fintype A'] [Fintype B'] (X : Matrix A A' ℂ) (Y : Matrix A' C ℂ)
      (X' : Matrix B B' ℂ) (Y' : Matrix B' D ℂ) : fromBlocks (X * Y) 0 0 (X' * Y') =
        fromBlocks X 0 0 X' * fromBlocks Y 0 0 Y' := by
    simp [fromBlocks_multiply]
  cases a
  · rfl
  · exact h _ _ _ _

theorem ext_one (n : ℕ) : ext (1 : Op n n) = 1 := by
  funext a
  cases a
  · rfl
  · exact fromBlocks_one

theorem ext_conjTranspose {n m : ℕ} (X : Op n m) (a : Charge) :
    ext (fun a => (X a)ᴴ) a = (ext X a)ᴴ := by
  have h {A B A' B' : Type} (X : Matrix A A' ℂ) (X' : Matrix B B' ℂ) :
      fromBlocks Xᴴ 0 0 X'ᴴ = (fromBlocks X 0 0 X')ᴴ := by
    simp [fromBlocks_conjTranspose]
  cases a
  · rfl
  · exact h _ _

theorem ext_smul {n m : ℕ} (c : ℂ) (X : Op n m) (a : Charge) :
    ext (fun a => c • X a) a = c • ext X a := by
  have h {A B A' B' : Type} (X : Matrix A A' ℂ) (X' : Matrix B B' ℂ) :
      fromBlocks (c • X) 0 0 (c • X') = c • fromBlocks X 0 0 X' := by
    simp [fromBlocks_smul]
  cases a
  · rfl
  · exact h _ _

theorem ext_add {n m : ℕ} (X Y : Op n m) (a : Charge) :
    ext (fun a => X a + Y a) a = ext X a + ext Y a := by
  have h {A B A' B' : Type} (X Y : Matrix A A' ℂ) (X' Y' : Matrix B B' ℂ) :
      fromBlocks (X + Y) 0 0 (X' + Y') = fromBlocks X 0 0 X' + fromBlocks Y 0 0 Y' := by
    simp [fromBlocks_add]
  cases a
  · rfl
  · exact h _ _ _ _

/-- **The insertion of a pair with the total charge `1`** after `n` anyons. After the charge `1`,
the first anyon of the pair changes the charge to `τ`, and the second changes it back. After the
charge `τ`, the charge between the two is in the superposition of the first column of `F`. -/
noncomputable def cup (n : ℕ) : Op (n + 2) n
  | .vac => fromRows (1 : Matrix (FusionPath n .vac) (FusionPath n .vac) ℂ)
      (0 : Matrix (FusionPath n .tau) (FusionPath n .vac) ℂ)
  | .tau => fromRows (gi • (1 : Matrix (FusionPath n .tau) (FusionPath n .tau) ℂ))
      (fromRows (0 : Matrix (FusionPath n .vac) (FusionPath n .tau) ℂ)
        (gs • (1 : Matrix (FusionPath n .tau) (FusionPath n .tau) ℂ)))

/-- The insertion of a pair is an isometry. -/
theorem cup_conjTranspose_mul_cup (n : ℕ) (a : Charge) : (cup n a)ᴴ * cup n a = 1 := by
  have h₁ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] :
      (fromRows (1 : Matrix A A ℂ) (0 : Matrix B A ℂ))ᴴ *
        fromRows (1 : Matrix A A ℂ) (0 : Matrix B A ℂ) = 1 := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have h₂ {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] :
      (fromRows (gi • (1 : Matrix B B ℂ)) (fromRows (0 : Matrix A B ℂ)
          (gs • (1 : Matrix B B ℂ))))ᴴ *
        fromRows (gi • (1 : Matrix B B ℂ)) (fromRows (0 : Matrix A B ℂ)
          (gs • (1 : Matrix B B ℂ))) = 1 := by
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_smul, conjTranspose_one, star_gi, star_gs, conjTranspose_zero,
      smul_mul_smul_comm, mul_one]
    rw [gs_mul_gs, ← sq, Matrix.zero_mul, zero_add, ← add_smul, gi_sq_add_gi, one_smul]
  cases a
  · exact h₁
  · exact h₂

/-- The insertion of a pair commutes with the operators on the anyons before it. -/
theorem ext_ext_mul_cup {n m : ℕ} (X : Op n m) (a : Charge) :
    ext (ext X) a * cup m a = cup n a * X a := by
  have h₁ {A B C D : Type} [Fintype A] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq C]
      (X : Matrix A C ℂ) (Y : Matrix B D ℂ) :
      fromBlocks X 0 0 Y * fromRows (1 : Matrix C C ℂ) 0 = fromRows (1 : Matrix A A ℂ) 0 * X := by
    simp [fromBlocks_mul_fromRows, fromRows_mul]
  have h₂ {A B C D : Type} [Fintype B] [Fintype C] [Fintype D] [DecidableEq B] [DecidableEq D]
      (X : Matrix A C ℂ) (Y : Matrix B D ℂ) :
      fromBlocks Y 0 0 (fromBlocks X 0 0 Y) *
          fromRows (gi • (1 : Matrix D D ℂ)) (fromRows 0 (gs • 1)) =
        fromRows (gi • (1 : Matrix B B ℂ)) (fromRows 0 (gs • 1)) * Y := by
    simp [fromBlocks_mul_fromRows, fromRows_mul]
  cases a
  · exact h₁ (X .vac) (X .tau)
  · exact h₂ (X .vac) (X .tau)

/-- **The zigzag relation**: two pairs that share an anyon have the overlap `φ⁻¹`. -/
theorem cup_conjTranspose_mul_ext_cup (n : ℕ) (a : Charge) :
    (cup (n + 1) a)ᴴ * ext (cup n) a = gi • 1 := by
  have h₁ {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (X : Matrix A B ℂ) :
      (fromRows (1 : Matrix B B ℂ) (0 : Matrix A B ℂ))ᴴ *
        fromRows (gi • (1 : Matrix B B ℂ)) X = gi • (1 : Matrix B B ℂ) := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have h₂ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
      (fromRows (gi • (1 : Matrix (A ⊕ B) (A ⊕ B) ℂ))
          (fromRows (0 : Matrix B (A ⊕ B) ℂ) (gs • (1 : Matrix (A ⊕ B) (A ⊕ B) ℂ))))ᴴ *
        fromBlocks (fromRows (1 : Matrix A A ℂ) (0 : Matrix B A ℂ)) 0 0
          (fromRows (gi • (1 : Matrix B B ℂ)) (fromRows (0 : Matrix A B ℂ) (gs • 1))) =
        gi • (1 : Matrix (A ⊕ B) (A ⊕ B) ℂ) := by
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, conjTranspose_smul, conjTranspose_one, star_gi, star_gs,
      conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
      Matrix.one_mul]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, gs_mul_gs]
  cases a
  · exact h₁ _
  · exact h₂

/-! ### The exchanges of two neighbours -/

/-- **The exchange of the last two of `n + 2` anyons**: the phase `R₁` on the pairs with the total
charge `1`, and the phase `R_τ` on the pairs with the total charge `τ`. -/
noncomputable def braidLast (n : ℕ) : Op (n + 2) (n + 2) := fun a =>
  rTau • 1 + (rVac - rTau) • (cup n a * (cup n a)ᴴ)

/-- The exchange of the last two anyons if the total charge of all is `1`: the charge before the
pair is the charge of the pair. -/
theorem braidLast_vac (n : ℕ) : braidLast n .vac =
    fromBlocks (rVac • (1 : Matrix (FusionPath n .vac) (FusionPath n .vac) ℂ)) 0 0
      (rTau • (1 : Matrix (FusionPath n .tau) (FusionPath n .tau) ℂ)) := by
  have h {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] :
      rTau • (1 : Matrix (A ⊕ B) (A ⊕ B) ℂ) + (rVac - rTau) •
          (fromRows (1 : Matrix A A ℂ) (0 : Matrix B A ℂ) * (fromRows 1 0)ᴴ) =
        fromBlocks (rVac • 1) 0 0 (rTau • 1) := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    split_ifs <;> ring
  exact h

/-- **The exchange of the last two anyons if the total charge of all is `τ`**: the matrix `B` acts
on the charge between two charges `τ`, and the exchange is the phase `R_τ` after the charge `1`. -/
theorem braidLast_tau (n : ℕ) : braidLast n .tau =
    fromBlocks (fibB 0 0 • (1 : Matrix (FusionPath n .tau) (FusionPath n .tau) ℂ))
      (fromCols (0 : Matrix (FusionPath n .tau) (FusionPath n .vac) ℂ) (fibB 0 1 • 1))
      (fromRows (0 : Matrix (FusionPath n .vac) (FusionPath n .tau) ℂ) (fibB 1 0 • 1))
      (fromBlocks (rTau • 1) 0 0 (fibB 1 1 • 1)) := by
  have h {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B] :
      rTau • (1 : Matrix (B ⊕ (A ⊕ B)) (B ⊕ (A ⊕ B)) ℂ) + (rVac - rTau) •
          (fromRows (gi • (1 : Matrix B B ℂ)) (fromRows (0 : Matrix A B ℂ) (gs • 1)) *
            (fromRows (gi • (1 : Matrix B B ℂ)) (fromRows (0 : Matrix A B ℂ) (gs • 1)))ᴴ) =
        fromBlocks (fibB 0 0 • 1) (fromCols 0 (fibB 0 1 • 1)) (fromRows 0 (fibB 1 0 • 1))
          (fromBlocks (rTau • 1) 0 0 (fibB 1 1 • 1)) := by
    rw [fibB_eq]
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_smul, conjTranspose_one, star_gi, star_gs, conjTranspose_zero,
      Matrix.zero_mul, fromRows_mul]
    ext (i | i | i) (j | j | j) <;> simp [Matrix.one_apply]
    · split_ifs <;> ring
    · split_ifs <;> ring
  exact h

section Algebra

variable {N : Type*} [Fintype N] [DecidableEq N] {P Q : Matrix N N ℂ}

theorem smul_one_add_mul (hP : P * P = P) (a b c d : ℂ) :
    (a • 1 + b • P) * (c • 1 + d • P) = (a * c) • 1 + (a * d + b * c + b * d) • P := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hP]
  module

/-- The braid relation from the Temperley–Lieb relations of two projectors. -/
theorem braid_of_temperleyLieb {a b g : ℂ} (h : (a + b) * a + g ^ 2 * b ^ 2 = 0)
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : P * Q * P = g ^ 2 • P) (hQP : Q * P * Q = g ^ 2 • Q) :
    (a • 1 + b • P) * (a • 1 + b • Q) * (a • 1 + b • P) =
      (a • 1 + b • Q) * (a • 1 + b • P) * (a • 1 + b • Q) := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hP, hQ, hPQ, hQP, smul_smul]
  match_scalars
  all_goals first | ring1 | linear_combination b * h | linear_combination -b * h

end Algebra

theorem cup_proj_mul_proj (n : ℕ) (a : Charge) :
    cup n a * (cup n a)ᴴ * (cup n a * (cup n a)ᴴ) = cup n a * (cup n a)ᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ᴴ, cup_conjTranspose_mul_cup, Matrix.one_mul]

/-- The exchange of the last two anyons is unitary. -/
theorem braidLast_mem (n : ℕ) (a : Charge) :
    braidLast n a ∈ unitaryGroup (FusionPath (n + 2) a) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, braidLast, conjTranspose_add,
    conjTranspose_smul, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, smul_one_add_mul (cup_proj_mul_proj n a), rTau_mul_star]
  rw [show rTau * star (rVac - rTau) + (rVac - rTau) * star rTau +
      (rVac - rTau) * star (rVac - rTau) = 0 by
    rw [star_sub]
    linear_combination rVac_mul_star - rTau_mul_star, one_smul, zero_smul, add_zero]

/-- The exchange of the last two anyons commutes with the maps on the anyons before them. The maps
can change the number of these anyons. -/
theorem braidLast_mul_ext_ext {n m : ℕ} (X : Op n m) (a : Charge) :
    braidLast n a * ext (ext X) a = ext (ext X) a * braidLast m a := by
  have h₁ := ext_ext_mul_cup X a
  have h₂ : (cup n a)ᴴ * ext (ext X) a = X a * (cup m a)ᴴ := by
    have h := congrArg conjTranspose (ext_ext_mul_cup (fun a => (X a)ᴴ) a)
    have h' : ext (ext fun a => (X a)ᴴ) a = (ext (ext X) a)ᴴ := by
      rw [← ext_conjTranspose, funext (ext_conjTranspose X)]
    simpa only [h', conjTranspose_mul, conjTranspose_conjTranspose] using h
  rw [braidLast, braidLast, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h₂,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁]

/-- The exchange of two anyons in terms of the insertion of a pair, with one more anyon. -/
theorem ext_braidLast (n : ℕ) (a : Charge) : ext (braidLast n) a =
    rTau • 1 + (rVac - rTau) • (ext (cup n) a * (ext (cup n) a)ᴴ) := by
  refine (ext_add (fun a => rTau • (1 : Op (n + 2) (n + 2)) a)
    (fun a => (rVac - rTau) • (cup n a * (cup n a)ᴴ)) a).trans ?_
  rw [ext_smul, ext_smul, ext_one, ext_mul, ext_conjTranspose]
  rfl

/-- **The braid relation** of the exchanges of three anyons at the end. -/
theorem braidLast_braid (n : ℕ) :
    ext (braidLast n) * braidLast (n + 1) * ext (braidLast n) =
      braidLast (n + 1) * ext (braidLast n) * braidLast (n + 1) := by
  funext a
  have h₁ := cup_conjTranspose_mul_ext_cup n a
  have h₂ : (ext (cup n) a)ᴴ * cup (n + 1) a = gi • 1 := by
    have h := congrArg conjTranspose h₁
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, star_gi,
      conjTranspose_one] using h
  have h₃ : (ext (cup n) a)ᴴ * ext (cup n) a = 1 := by
    rw [← ext_conjTranspose, ← ext_mul, funext (cup_conjTranspose_mul_cup n)]
    exact congrFun (ext_one n) a
  have h₄ := cup_conjTranspose_mul_cup (n + 1) a
  change ext (braidLast n) a * braidLast (n + 1) a * ext (braidLast n) a =
    braidLast (n + 1) a * ext (braidLast n) a * braidLast (n + 1) a
  rw [ext_braidLast, braidLast]
  have key {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {C D : Matrix A B ℂ} {g : ℂ}
      (hC : Cᴴ * C = 1) (hCD : Cᴴ * D = g • 1) (hDC : Dᴴ * C = g • 1) :
      C * Cᴴ * (C * Cᴴ) = C * Cᴴ ∧ C * Cᴴ * (D * Dᴴ) * (C * Cᴴ) = g ^ 2 • (C * Cᴴ) := by
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ᴴ, hC, Matrix.one_mul]
    · calc C * Cᴴ * (D * Dᴴ) * (C * Cᴴ) = C * (Cᴴ * D) * (Dᴴ * C) * Cᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hCD, hDC, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one,
              smul_smul, Matrix.smul_mul, sq]
  obtain ⟨hP, hPQ⟩ := key h₃ h₂ h₁
  obtain ⟨hQ, hQP⟩ := key h₄ h₁ h₂
  refine braid_of_temperleyLieb (g := gi) ?_ hP hQ hPQ hQP
  linear_combination rTau_mul_rVac_add

/-- **The exchange of the anyons `i` and `i + 1`** among `n` anyons `0, …, n - 1`. -/
noncomputable def braidMat : ∀ n : ℕ, ℕ → Op n n
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, i => if i = n then braidLast n else ext (braidMat (n + 1) i)

theorem braidMat_last (n : ℕ) : braidMat (n + 2) n = braidLast n := by
  rw [braidMat, ite_eq_left rfl]

theorem braidMat_succ {n i : ℕ} (h : i + 1 < n) : braidMat (n + 1) i = ext (braidMat n i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [braidMat, ite_eq_right (by omega)]

theorem ext_mem {n : ℕ} {X : Op n n} (h : ∀ a, X a ∈ unitaryGroup (FusionPath n a) ℂ)
    (a : Charge) : ext X a ∈ unitaryGroup (FusionPath (n + 1) a) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← ext_conjTranspose, ← ext_mul]
  have : (fun a => X a * (X a)ᴴ) = 1 := funext fun a => mem_unitaryGroup_iff.1 (h a)
  rw [this, ext_one]
  rfl

/-- The exchanges are unitary. -/
theorem braidMat_mem : ∀ n i a, braidMat n i a ∈ unitaryGroup (FusionPath n a) ℂ
  | 0, _, _ => one_mem _
  | 1, _, _ => one_mem _
  | n + 2, i, a => by
    rw [braidMat]
    split_ifs
    · exact braidLast_mem n a
    · exact ext_mem (braidMat_mem (n + 1) i) a

theorem ext_mul' {n : ℕ} (X Y : Op n n) : ext (X * Y) = ext X * ext Y := funext (ext_mul X Y)

/-- **The first braid relation** of the exchanges of Fibonacci anyons. -/
theorem braidMat_braid : ∀ {n i : ℕ}, i + 2 < n →
    braidMat n i * braidMat n (i + 1) * braidMat n i =
      braidMat n (i + 1) * braidMat n i * braidMat n (i + 1)
  | n + 1, i, h => by
    rcases Nat.lt_or_ge (i + 2) n with h' | h'
    · rw [braidMat_succ (by omega), braidMat_succ (by omega), ← ext_mul', ← ext_mul',
        braidMat_braid h', ext_mul', ext_mul']
    · obtain rfl : n = i + 2 := by omega
      rw [braidMat_last (i + 1), braidMat_succ (by omega), braidMat_last]
      exact braidLast_braid i

/-- **The second braid relation** of the exchanges of Fibonacci anyons. -/
theorem braidMat_comm : ∀ {n i j : ℕ}, i + 2 ≤ j → j + 1 < n →
    braidMat n i * braidMat n j = braidMat n j * braidMat n i
  | n + 1, i, j, h, hj => by
    rcases Nat.lt_or_ge (j + 1) n with h' | h'
    · rw [braidMat_succ (by omega), braidMat_succ h', ← ext_mul', braidMat_comm h h', ext_mul']
    · obtain rfl : n = j + 1 := by omega
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [braidMat_last, braidMat_succ (by omega), braidMat_succ (by omega)]
      exact funext fun a => (braidLast_mul_ext_ext _ a).symm

/-! ### The representation -/

/-- The operators that `n` anyons with either total charge can undergo. -/
abbrev FusionGroup (n : ℕ) : Type := ∀ a, unitaryGroup (FusionPath n a) ℂ

/-- **The representation of the braid group on the fusion spaces of `n` Fibonacci anyons.** -/
noncomputable def fibRep (n : ℕ) : BraidGroup n →* FusionGroup n :=
  BraidGroup.lift (fun i a => ⟨braidMat n i a, braidMat_mem n i a⟩)
    (fun i j h => funext fun a => Subtype.ext (by
      have := congrFun (braidMat_braid (n := n) (i := i) (by omega)) a
      rw [h] at this
      exact this))
    (fun i j h => funext fun a => Subtype.ext
      (congrFun (braidMat_comm (n := n) h (by omega)) a))

@[simp] theorem fibRep_σ (n : ℕ) (i : Fin (n - 1)) (a : Charge) :
    (fibRep n (BraidGroup.σ i) a : Matrix (FusionPath n a) (FusionPath n a) ℂ) =
      braidMat n i a := by
  rw [fibRep, BraidGroup.lift_σ]

end Fibonacci
