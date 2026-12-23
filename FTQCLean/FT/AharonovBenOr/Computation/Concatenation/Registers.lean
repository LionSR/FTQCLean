/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.DeepRecovery

/-!
# Registers of concatenated blocks

A register of `A` blocks of the concatenated code can be encoded block
by block, or all letters can be encoded together level by level. The two
orders of the sites differ by an explicit bijection.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X : Ports} {r : ℕ}

/-- The same operator on every row of a register. -/
def rows (A : Ports) (T : Act Q F C) : Act Q (grid A F) (grid A C) :=
  (bank fun _ : A => (show Mat (words F Q) (words C Q) from T)).submatrix
    (collect A F Q) (collect A C Q)

theorem rows_mul (T : Act Q F C) (U : Act Q C D) : rows A T * rows A U = rows A (T * U) := by
  rw [rows, rows, Matrix.submatrix_mul_equiv, bank_mul]
  rfl

theorem rows_apply (T : Act Q F C) (x : Wire (grid A F) Q) (y : Wire (grid A C) Q) :
    rows A T x y = ∏ a, T (fun f => x (a, f)) fun d => y (a, d) := rfl

/-- The sites of the blocks over a register `B ≃ A × C`, sorted by `A`. -/
def splitSites (S : Ports) {B A C : Ports} (f : B ≃ grid A C) : grid B S ≃ grid A (grid C S) where
  toFun x := ((f x.1).1, ((f x.1).2, x.2))
  invFun x := (f.symm (x.1, x.2.1), x.2.2)
  left_inv x := Prod.ext (f.symm_apply_apply x.1) rfl
  right_inv x := by
    have h : f (f.symm (x.1, x.2.1)) = (x.1, x.2.1) := f.apply_symm_apply _
    refine Prod.ext (?_ : (f (f.symm (x.1, x.2.1))).1 = x.1)
      (Prod.ext (?_ : (f (f.symm (x.1, x.2.1))).2 = x.2.1) rfl)
    · exact congrArg Prod.fst h
    exact congrArg Prod.snd h

/-- The blocks of level `r` over a register `B ≃ A × C`, sorted by `A`. -/
def splitRegion (S : Ports) : (r : ℕ) → (B A C : Ports) → (B ≃ grid A C) →
    (region S r B ≃ grid A (region S r C))
  | 0, _, _, _, f => f
  | r + 1, B, A, C, f => splitRegion S r (grid B S) A (grid C S) (splitSites S f)

namespace ComputationCode

theorem root_split (r : ℕ) (f : B ≃ grid A C) (x : region S r B) :
    f (root S r B x) =
      ((splitRegion S r B A C f x).1, root S r C (splitRegion S r B A C f x).2) := by
  induction r generalizing B C with
  | zero => rfl
  | succ r ih =>
    have h := ih (splitSites S f) x
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun z => (Prod.snd z).1) h
    exact Prod.ext h₁ h₂

theorem columns_split (c : Code Q S) (f : B ≃ grid A C) :
    c.columns B = rename (splitSites S f) f (rows A (c.columns C)) := by
  ext x y
  change ∏ b, outputBlock c.embed (fun s => x (b, s)) (y b) = ∏ a, ∏ d,
    outputBlock c.embed (fun s => x (f.symm (a, d), s)) (y (f.symm (a, d)))
  rw [← Fintype.prod_prod_type' (fun a d =>
    outputBlock c.embed (fun s => x (f.symm (a, d), s)) (y (f.symm (a, d))))]
  exact (Equiv.prod_comp f.symm fun b => outputBlock c.embed (fun s => x (b, s)) (y b)).symm

theorem deep_split (c : Code Q S) (r : ℕ) (f : B ≃ grid A C) :
    c.deep r B = rename (splitRegion S r B A C f) f (rows A (c.deep r C)) := by
  induction r generalizing B C with
  | zero =>
    change (1 : Act Q B B) = rename f f (rows A (1 : Act Q C C))
    have h : rows A (1 : Act Q C C) = 1 := by
      rw [rows, show (fun _ : A => (show Mat (words C Q) (words C Q) from (1 : Act Q C C))) =
        fun _ => 1 from rfl, bank_one, Matrix.submatrix_one_equiv]
    rw [h, rename, Matrix.submatrix_one_equiv]
  | succ r ih =>
    let f' : grid B S ≃ grid A (grid C S) := splitSites S f
    change c.deep r (grid B S) * c.columns B = rename (splitRegion S r (grid B S) A (grid C S) f') f
      (rows A (c.deep r (grid C S) * c.columns C))
    rw [ih f', columns_split c f, rename_mul, rows_mul]

/-- The sites of one block with `r + 1` levels over a register `B`. -/
abbrev block (S : Ports) (r : ℕ) : Ports := region S (r + 1) one

theorem region_card (S : Ports) (r : ℕ) (A : Ports) :
    Fintype.card (region S r A) = Fintype.card A * Fintype.card S ^ r := by
  induction r generalizing A with
  | zero => exact (Nat.mul_one _).symm
  | succ r ih =>
    refine (ih (grid A S)).trans ?_
    rw [show Fintype.card (grid A S) = Fintype.card A * Fintype.card S from Fintype.card_prod A S,
      mul_assoc, pow_succ']

/-- The code with `r + 1` levels, every site of which is encoded `t` more times. -/
def Code.tower (c : Code Q S) (t r : ℕ) : Code Q (region S t (block S r)) where
  longer := by
    rw [region_card, region_card, show Fintype.card one = 1 from Fintype.card_unit, one_mul,
      ← pow_add]
    exact Nat.one_lt_pow (by omega) c.longer
  embed := c.deep t (block S r) * c.deep (r + 1) one
  gram := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (c.deep t _),
      c.deep_gram, Matrix.one_mul, c.deep_gram]

def withOne (A : Ports) : A ≃ grid A one where
  toFun a := (a, ())
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sites of a register of blocks of the tower, block by block. -/
def towerSites (S : Ports) (t r : ℕ) (A : Ports) :
    region S t (region S (r + 1) A) ≃ grid A (region S t (block S r)) :=
  splitRegion S t _ A _ (splitRegion S (r + 1) A A one (withOne A))

theorem columns_rows (d : Code Q S) (A : Ports) :
    d.columns A = rename (Equiv.refl _) (withOne A) (rows A d.embed) := rfl

/-- A register of the tower code is encoded level by level. -/
theorem tower_columns (c : Code Q S) (t r : ℕ) (A : Ports) :
    (c.tower t r).columns A = rename (towerSites S t r A).symm (Equiv.refl A)
      (c.deep t (region S (r + 1) A) * c.deep (r + 1) A) := by
  rw [deep_split c t (splitRegion S (r + 1) A A one (withOne A)),
    deep_split c (r + 1) (withOne A), rename_mul, rows_mul, columns_rows]
  ext x y
  simp only [rename, Matrix.submatrix_apply]
  refine congrArg₂ (rows A _) ?_ rfl
  exact funext fun i => congrArg x ((towerSites S t r A).apply_symm_apply i).symm

theorem tower_block (t r : ℕ) (A : Ports) (x : region S t (region S (r + 1) A)) :
    (towerSites S t r A x).1 = root S (r + 1) A (root S t _ x) := by
  have h₁ := congrArg Prod.fst (root_split t (splitRegion S (r + 1) A A one (withOne A)) x)
  have h₂ := congrArg Prod.fst (root_split (r + 1) (withOne A) (root S t (region S (r + 1) A) x))
  exact h₁.symm.trans h₂.symm

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
