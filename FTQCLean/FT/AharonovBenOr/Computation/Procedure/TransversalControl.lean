/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.Procedures

/-!
# Transversal control with raw repeated inputs

Logical names fixed by a transversal control, the polynomial code as an example, and the charges for
wrong copies and faulty control gates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

section

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Control

variable {D : Control G} {a o : Q}

/-!
## Parallel timed controls with one paid pair per repeated input symbol
-/

def interleave (S : Ports) : side S S ≃ grid S two where
  toFun := Sum.elim (fun i => (i, none)) (fun i => (i, some ()))
  invFun x := match x.2 with
    | none => .inl x.1
    | some _ => .inr x.1
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, _ | _⟩ <;> rfl

def row (D : Control G) (S : Ports) [Nonempty S] :
    Script G (side S S) (side S S) :=
  (parallelRecovery D.circuit S).wires (interleave S) (interleave S)

theorem row_timed (D : Control G) (S : Ports) [Nonempty S] : (D.row S).Timed :=
  parallel_timed D.timed S

def part (M : Act Q (side S S) (side S S)) (z x : Wire S Q) : Act Q S S :=
  Matrix.of fun i j => M ((split S S Q).symm (z, i)) ((split S S Q).symm (x, j))

theorem interleave_word (x y : Wire S Q) :
    move Q (interleave S) ((split S S Q).symm (x, y)) =
      (collect S two Q).symm (fun i => doublet (x i) (y i)) := by
  funext u
  rcases u with ⟨i, _ | _⟩ <;> rfl

theorem row_part [Nonempty S] {M : Act Q (side S S) (side S S)}
    (hm : Branch (D.row S) n M) (z x : Wire S Q) :
    ∃ (s : Finset S) (K : S → Mat Q Q), s.card ≤ n ∧
      (∀ i ∉ s, ∃ u : ℂ, K i = u • (D.shift (x i)).val) ∧ part M z x = bank K := by
  obtain ⟨N, hn, rfl⟩ := hm
  obtain ⟨v, H, rfl, hh, he⟩ := (parallel_runs D.circuit S).split hn
  refine ⟨_, fun i => slice (H i) (z i) (x i), charged_sites v, ?_, ?_⟩
  · intro i hi
    have h0 : v i = 0 := by simpa using hi
    exact D.clean_slice (h0 ▸ hh i) _ _
  ext i j
  change N (move Q (interleave S) ((split S S Q).symm (z, i)))
    (move Q (interleave S) ((split S S Q).symm (x, j))) = _
  rw [interleave_word, interleave_word]
  exact congrArg (fun T : Act (words two Q) S S =>
    T (fun k => doublet (z k) (i k)) (fun k => doublet (x k) (j k))) he

/-!
## Charges for incoming wrong copies and fresh control faults
-/

theorem Acts.steered [Nonempty S] (hd : D.Acts c o)
    {Y : Act Q (side S S) (side S S)} (hy : Branch (D.row S) n Y)
    {x : Wire S Q} {s : Finset S} (hx : ∀ i ∉ s, x i = a)
    {P : Act Q S start} (hp : P ∈ blanks c o t)
    (hk : s.card + n + t ≤ k) (z : Wire S Q) :
    part Y z x * P ∈ blanks c a k := by
  obtain ⟨b, K, hb, hc, he⟩ := row_part hy z x
  rw [he]
  refine hd.shift_blank (s := s ∪ b) ?_ hp ?_
  · intro i hi
    have h := hc i (fun h => hi (mem_union_right _ h))
    rw [hx i (fun h => hi (mem_union_left _ h))] at h
    exact h
  have := card_union_le s b
  omega

theorem Acts.transferred [Nonempty S] (hd : D.Acts c o)
    {P : Act Q S start} (hp : P ∈ blanks c o t)
    {B : Act Q S S} (hb : LimitedSites B d) {x : Wire S Q} {s : Finset S}
    (hx : ∀ i ∉ s, x i = a)
    {Y : Act Q (side S S) (side S S)} (hy : Branch (D.row S) n Y)
    (hk : s.card + d + t + n ≤ k) (z : Wire S Q) :
    (∑ y : Wire S Q, B y x • (part Y z y * P)) ∈ blanks c a k := by
  obtain ⟨b, hc, h⟩ := hb
  refine Submodule.sum_mem _ (fun y _ => ?_)
  by_cases hu : B y x = 0
  · rw [hu, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (hd.steered hy (s := s ∪ b) ?_ hp ?_ z)
  · intro i hi
    have hs : i ∉ s := fun hg => hi (mem_union_left _ hg)
    have hb' : i ∉ b := fun hg => hi (mem_union_right _ hg)
    rw [← hx i hs]
    by_contra hn
    exact hu (h.apply_eq_zero hb' hn)
  have := card_union_le s b
  omega

end Control

end

/-!
## Changing the logical names leaves the encoded range fixed
-/

namespace Code

variable (c : Code Q S) (e : Equiv.Perm Q)

def names (e : Equiv.Perm Q) : Equiv.Perm (Wire one Q) :=
  (oneBasis Q).trans (e.trans (oneBasis Q).symm)

def reindex : Code Q S where
  longer := c.longer
  embed := c.embed.submatrix (Equiv.refl _) (names e)
  gram := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, c.gram,
      Matrix.submatrix_one_equiv]

theorem same_projector :
    (c.reindex e).embed * (c.reindex e).embedᴴ = c.embed * c.embedᴴ := by
  rw [reindex, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

theorem reindex_word (M : Act Q one one) :
    (c.reindex e).embed * M.submatrix (names e) (names e) * (c.reindex e).embedᴴ =
      c.embed * M * c.embedᴴ := by
  rw [reindex, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  rfl

def column (a : Q) : Act Q S start := c.embed * loadWord (A := one) (fun _ => a)

theorem reindex_column (a : Q) :
    (c.reindex e).column a = c.column (e a) := by
  ext i j
  rw [column, column, Entrance.mul_word, Entrance.mul_word]
  rfl

theorem same_blank {o : Q} (h : e o = o) :
    (c.reindex e).column o = c.column o := by
  rw [reindex_column, h]

end Code

/-!
## The same recovery channel corrects and resets the relabeled code
-/

section

variable {c : Code Q S} {v : Script G S S}

theorem Corrects.reindex (hc : Corrects c q v) (e : Equiv.Perm Q) :
    Corrects (c.reindex e) q v := by
  intro s hs N hn hl i j
  have he := c.reindex_word e (Matrix.single (Code.names e i) (Code.names e j) 1)
  rw [Matrix.submatrix_single_equiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he
  dsimp only
  rw [he]
  exact hc s hs N hn hl _ _

theorem Word.reindex {M : Act Q S S} (h : Word c M) (e : Equiv.Perm Q) :
    Word (c.reindex e) M := by
  obtain ⟨ρ, hp, ht, he⟩ := h
  refine ⟨_, hp.submatrix (Code.names e), ?_, he.trans (c.reindex_word e ρ).symm⟩
  rw [← ht]
  exact Equiv.sum_comp (Code.names e) (fun i => ρ i i)

theorem RecoveryRange.reindex (hr : RecoveryRange c v) (e : Equiv.Perm Q) :
    RecoveryRange (c.reindex e) v :=
  fun ρ hp ht => (hr ρ hp ht).reindex e

end

/-!
## A single transversal control fixes the logical names away from the blank
-/

section

local instance emptyLabelStart : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

namespace Code

variable (c : Code Q S) {a b : Q} {z z' : ℂ}

theorem extract (a : Q) : c.embedᴴ * c.column a = loadWord (A := one) (fun _ => a) := by
  rw [column, ← Matrix.mul_assoc, c.gram, Matrix.one_mul]

theorem column_ne (a : Q) : c.column a ≠ 0 := by
  intro h
  have he := c.extract a
  rw [h, Matrix.mul_zero] at he
  have hh := congrArg (fun M => M (fun _ => a) default) he
  simp [loadWord] at hh

theorem separate (hne : a ≠ b) (h : z • c.column a = z' • c.column b) : z = 0 := by
  have he := congrArg (fun M => c.embedᴴ * M) h
  rw [Matrix.mul_smul, Matrix.mul_smul, extract, extract] at he
  have hab : (fun _ : one => a) ≠ fun _ => b := fun e => hne (congrFun e ())
  have hh := congrArg (fun M => M (fun _ => a) default) he
  simpa [loadWord, hab] using hh

end Code

namespace Control

variable {D : Control G} {c : Code Q S} {o : Q}

theorem Acts.unique (hd : D.Acts c o) (e : Equiv.Perm Q) (ho : e o = o)
    (he : D.Acts (c.reindex e) o) (a : Q) : e a = a := by
  by_contra hn
  obtain ⟨z, hz⟩ := hd a
  obtain ⟨w, hw⟩ := he a
  let V := bank (fun _ : S => (D.shift a).val)
  let W := bank (fun _ : S => (D.shift a).valᴴ)
  have hl : (D.shift a).valᴴ * (D.shift a).val = 1 := (D.shift a).property.1
  have h₁ : W * V = 1 := by
    unfold W V
    simp only [bank_mul, hl, bank_one]
  change V * c.column o = z • c.column a at hz
  change V * (c.reindex e).column o = w • (c.reindex e).column a at hw
  rw [c.same_blank e ho, c.reindex_column] at hw
  have h₀ := c.separate hn (hw.symm.trans hz)
  have h₂ := congrArg (fun M => W * M) hw
  rw [h₀, zero_smul, Matrix.mul_zero, ← Matrix.mul_assoc, h₁, Matrix.one_mul] at h₂
  exact c.column_ne o h₂

end Control

end

/-!
## The actual polynomial logical columns and their transversal labels
-/

section

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open ReversibleArithmetic PolynomialDensity Target

theorem Control.of_columns {c : Code Q S} (D : Control G) {o : Q}
    (h : ∀ a : Q, ∀ x : Wire S Q,
      (bank (fun _ : S => (D.shift a).val) * c.embed) x (fun _ => o) =
        c.embed x (fun _ => a)) : D.Acts c o := by
  intro a
  refine ⟨1, ?_⟩
  rw [one_smul, ← Matrix.mul_assoc]
  ext x j
  rw [Entrance.mul_word (Q := Q) (B := S) (A := one) _ (fun _ => o) x j, Entrance.mul_word]
  exact h a x

namespace PrimeInput

variable {p : ℕ} [Fact p.Prime]

local notation "Σp" => fieldPorts p

variable [Fintype I] [DecidableEq I]

def code (f : PolynomialFrame I p) (hd : 0 < f.degree) : Code Σp (positionsOf I) where
  longer := by
    change 1 < Fintype.card I
    rw [f.length]
    omega
  embed := f.encodeWord.submatrix (Equiv.refl _) (oneBasis Σp)
  gram := by
    erw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      f.encodeWord_gram, Matrix.submatrix_one_equiv]

variable (f : PolynomialFrame I p) (hd : 0 < f.degree)

theorem natural_label {G : Alphabet Σp} (D : Control G) (he : D.shift = shift p) :
    D.Acts (code f hd) (0 : ZMod p) := by
  apply Control.of_columns
  rw [he]
  intro a x
  have e := PolynomialMachine.perm_pull (fun _ : I => Equiv.addRight (FieldGate.letter a))
    (show Matrix (I → ZMod p) (Wire one Σp) ℂ from (code f hd).embed)
    x (fun _ => (0 : ZMod p))
  have h := f.shift_fiber 0 (FieldGate.letter a) x
  rw [zero_add] at h
  exact e.trans h

theorem printed_acts : (printedSum p).Acts (code f hd) (0 : ZMod p) :=
  natural_label f hd _ rfl

theorem plane_acts : (gate p).Acts (code f hd) (plane p).blank :=
  natural_label f hd _ rfl

end PrimeInput

end

/-!
## An explicit test separating code recovery from the labeling assumption
-/

namespace Control

variable {D : Control G} {c : Code Q S} {o a b : Q} {v : Script H S S}

theorem Acts.mismatch (hd : D.Acts c o) (ha : o ≠ a) (hb : o ≠ b) (hn : b ≠ a) :
    let e := Equiv.swap a b
    (c.reindex e).column o = c.column o ∧
    (c.reindex e).embed * (c.reindex e).embedᴴ = c.embed * c.embedᴴ ∧
    (Corrects c q v → Corrects (c.reindex e) q v) ∧
    (RecoveryRange c v → RecoveryRange (c.reindex e) v) ∧
    ¬D.Acts (c.reindex e) o := by
  intro e
  have ho : e o = o := Equiv.swap_apply_of_ne_of_ne ha hb
  refine ⟨c.same_blank e ho, c.same_projector e, fun h => h.reindex e,
    fun h => h.reindex e, ?_⟩
  intro he
  have h := hd.unique e ho he a
  rw [show e = Equiv.swap a b from rfl, Equiv.swap_apply_left] at h
  exact hn h

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
