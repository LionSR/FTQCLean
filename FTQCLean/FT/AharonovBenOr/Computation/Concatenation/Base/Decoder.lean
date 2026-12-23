/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.PolynomialCode
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Fourier
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Primitives

/-!
# Exact coherent decoding of the polynomial code

Let `|S_a⟩` be the encoded letter `a`, a uniform superposition of the words `x` of a Reed-Solomon
code with interpolated value `λ(x) = a` at zero. The reversible map
`(x, z) ↦ (x - (z + λ(x)) 1, z + λ(x))` sends `|S_a⟩ |0⟩` to `|S_0⟩ |a⟩`. The first register is then
in a fixed state and can be discarded without disturbing the letter `a`. No Fourier transform is
needed. Copying the letter into every site of a fresh block gives the map `|S_a⟩ ↦ |a, a, …, a⟩`,
also on superpositions of different letters.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase

noncomputable section

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame ReversibleArithmetic
open PolynomialMachine

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "κ" => ZMod p
local notation "G₁" => polynomialAlphabet p
local notation "Wd" => (I → ZMod p)

/-- Subtracting the interpolated value at zero from a word, and storing it. -/
def decoding : Equiv.Perm (Wd × κ) where
  toFun x := (x.1 - fun _ => x.2 + f.evalWord x.1, x.2 + f.evalWord x.1)
  invFun x := (x.1 + fun _ => x.2, x.2 - f.evalWord (x.1 + fun _ => x.2))
  left_inv x := by simp
  right_inv x := by simp

/-- Adding a letter to every site of a word, and subtracting one site from the letter. -/
def copying (i : I) : Equiv.Perm (κ × Wd) where
  toFun x := (x.1 - (x.2 i + x.1), x.2 + fun _ => x.1)
  invFun x := (x.1 + x.2 i, x.2 - fun _ => x.1 + x.2 i)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Apply a permutation to a register and a second register in the state `y₀`, and discard the first
register with outcome `x`. -/
theorem discard_first {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : Equiv.Perm (X × Y)) (y₀ : Y) (x : X) :
    selectRow Y x * ((forwardMatrix e).submatrix (Equiv.prodComm Y X) (Equiv.refl _) *
      columnsOf fun a => (a, y₀)) =
        Matrix.of fun b a => if (x, b) = e (a, y₀) then (1 : ℂ) else 0 := by
  ext b a
  rw [← Matrix.mul_assoc, post_map, Matrix.mul_apply, sum_eq_single (b, x)]
  · rw [Matrix.submatrix_apply]
    change (if b = b ∧ x = x then (1 : ℂ) else 0) * forwardMatrix e (x, b) (a, y₀) = _
    rw [ite_eq_left ⟨rfl, rfl⟩, one_mul, fwd]
    rfl
  · rintro ⟨c, d⟩ _ hc
    have : ¬ (b = c ∧ x = d) := fun hh => hc (by rw [hh.1, hh.2])
    simp only [selectRow, Matrix.of_apply, this, ite_false, zero_mul]
  exact fun hh => (hh (mem_univ _)).elim

variable [Nonempty I]

/-- Decode a block into one site and discard the block. -/
def extract : Program G₁ (registers p I) (cell p) :=
  let e := PolynomialMachine.reversible ((registers p I).pair (cell p)) (decoding f)
  ((allocate (registers p I) (cell p)).seq
    (e.route (Wiring.refl _) (Wiring.flip (cell p) (registers p I)))).seq
      (release (cell p) (registers p I))

omit [Nonempty I] in
open _root_.Classical in
/-- The words of a block with a given letter are the translates of those with letter zero. -/
theorem encode_translate {y : Wd} {b a : κ} (h : f.evalWord (y + fun _ => b) = b) :
    f.encodeWord (y + fun _ => b) a = if b = a then f.encodeWord y 0 else 0 := by
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  have hy : f.evalWord y = 0 := by
    rw [f.eval_add, f.eval_const] at h
    exact add_eq_right.mp h
  have hm : (y + fun _ => b) ∈ reedSolomon f.points (f.degree + 1) ↔
      y ∈ reedSolomon f.points (f.degree + 1) :=
    Submodule.add_mem_iff_left _ (f.const_rs _ _)
  change polynomialLabelKet f.points f.nz f.degree a _ =
    if b = a then polynomialLabelKet f.points f.nz f.degree 0 y else 0
  rw [f.label_entry hd, f.label_entry hd, h, hy, hm]
  by_cases hb : b = a
  · rw [ite_eq_left hb]
    by_cases hr : y ∈ reedSolomon f.points (f.degree + 1)
    · exact (ite_eq_left ⟨hr, hb⟩).trans (ite_eq_left ⟨hr, rfl⟩).symm
    exact (ite_eq_right fun h => hr h.1).trans (ite_eq_right fun h => hr h.1).symm
  rw [ite_eq_right hb]
  exact ite_eq_right fun hh => hb hh.2

omit [Nonempty I] in
/-- One branch of the decoder on the encoded letters. -/
theorem decoded_row (y : Wd) :
    (Matrix.of fun (b : κ) (x : Wd) => if (y, b) = decoding f (x, 0) then (1 : ℂ) else 0) *
      f.encodeWord = f.encodeWord y 0 • (1 : Matrix κ κ ℂ) := by
  ext b a
  have hx (x : Wd) : (y, b) = decoding f (x, 0) ↔
      x = (y + fun _ => b) ∧ f.evalWord (y + fun _ => b) = b := by
    change (y, b) = (_, _) ↔ _
    rw [Prod.mk.injEq, zero_add]
    constructor
    · rintro ⟨h₁, h₂⟩
      have : x = y + fun _ => b := by rw [h₁, ← h₂, sub_add_cancel]
      exact ⟨this, this ▸ h₂.symm⟩
    rintro ⟨rfl, h₂⟩
    rw [h₂, add_sub_cancel_right]
    exact ⟨rfl, rfl⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [Matrix.of_apply, hx]
  by_cases hb : f.evalWord (y + fun _ => b) = b
  · simp only [hb, and_true, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      encode_translate f hb, mul_ite, mul_one, mul_zero]
  have hy : f.encodeWord y 0 = 0 := by
    have hd : f.degree < Fintype.card I := by rw [f.length]; omega
    change polynomialLabelKet f.points f.nz f.degree 0 y = 0
    rw [f.label_entry hd]
    refine ite_eq_right fun hh => hb ?_
    rw [f.eval_add, f.eval_const, hh.2, zero_add]
  simp only [hb, and_false, ite_false, zero_mul, sum_const_zero, hy]

/-- Every fault-free branch of the decoder sends each encoded letter to the letter, with an
amplitude which does not depend on it. -/
theorem extract_act {T : Matrix κ Wd ℂ} (h : (extract f).act 0 T) :
    ∃ s : ℂ, T * f.encodeWord = s • (1 : Matrix κ κ ℂ) := by
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨z, rfl⟩ := ((allocate_matrix (registers p I) (cell p)).line.seq
    ((reversible_line _ (decoding f)).route _ _)) A ha
  obtain ⟨y, rfl⟩ := release_matrix (cell p) (registers p I) hb
  refine ⟨z * f.encodeWord y 0, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_smul, ← decoded_row f y]
  exact congrArg (fun M : Matrix κ Wd ℂ => z • (M * f.encodeWord))
    (discard_first (decoding f) 0 y)

/-- Copy one site to every site of a fresh block, and clear the site. -/
def spreadLetter (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program (polynomialAlphabet p) (cell p) (registers p I) :=
  let e := PolynomialMachine.reversible ((cell p).pair (registers p I))
    (copying (Classical.arbitrary I))
  ((allocate (cell p) (registers p I)).seq
    (e.route (Wiring.refl _) (Wiring.flip (registers p I) (cell p)))).seq
      (release (registers p I) (cell p))

theorem spreadLetter_line :
    (spreadLetter p I).Line (columnsOf fun a _ => a) := by
  intro T h
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨z, rfl⟩ := ((allocate_matrix (cell p) (registers p I)).line.seq
    ((reversible_line _ (copying (Classical.arbitrary I))).route _ _)) A ha
  obtain ⟨y, rfl⟩ := release_matrix (registers p I) (cell p) hb
  refine ⟨z * if y = 0 then 1 else 0, ?_⟩
  rw [Matrix.mul_smul, ← smul_smul]
  refine congrArg (z • ·) ((discard_first (copying (Classical.arbitrary I)) 0 y).trans ?_)
  ext x a
  have : copying (Classical.arbitrary I) (a, (0 : Wd)) = ((0 : κ), fun _ => a) := by
    ext <;> simp [copying]
  rw [Matrix.of_apply, this, Matrix.smul_apply, smul_eq_mul]
  simp only [columnsOf, Matrix.of_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- Decode a block and copy the letter to every site. -/
def reader : Script G₁ (positionsOf I) (positionsOf I) :=
  ((extract f).seq (spreadLetter p I)).net

theorem reader_timed : (reader f).Timed := ((extract f).seq (spreadLetter p I)).timed

/-- Copying a letter to all sites of a nonempty block is an isometry. -/
theorem repeat_gram (Q S : Ports) [Nonempty S] : (Code.repeat Q S)ᴴ * Code.repeat Q S = 1 := by
  ext a b
  rw [Matrix.mul_apply, sum_eq_single fun _ => oneBasis Q a]
  · simp only [Matrix.conjTranspose_apply, Code.repeat, Matrix.of_apply, ite_true, star_one,
      one_mul, Matrix.one_apply]
    refine ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) (fun _ => rfl)
    · exact (oneBasis Q).injective (congrFun h (Classical.arbitrary S))
    rw [h]
  · intro x _ hx
    simp only [Matrix.conjTranspose_apply, Code.repeat, Matrix.of_apply, ite_eq_right hx, star_zero,
      zero_mul]
  exact fun hh => (hh (mem_univ _)).elim

/-- The reader sends the encoded letter `a` to `|a, a, …, a⟩` coherently: on every operator between
encoded letters its channel is conjugation by the copying isometry. -/
theorem reader_performs (hd : 0 < f.degree) :
    Performs (reader f) (polynomialCode f hd).embed
      (Code.repeat (fieldPorts p) (positionsOf I)) := by
  let c := polynomialCode f hd
  have he : ((reader f).ideal.comp (KrausFamily.single c.embed)).map =
      (KrausFamily.single (Code.repeat (fieldPorts p) (positionsOf I))).map := by
    refine line_agreement (fun _ => (0 : κ)) ((reader f).ideal_tp.comp c.channel)
      ?_ _ (fun x => ?_) (fun _ => ⟨1, (one_smul _ _).symm⟩)
    · have : Nonempty (positionsOf I) := inferInstanceAs (Nonempty I)
      have h := repeat_gram (fieldPorts p) (positionsOf I)
      rwa [← KrausFamily.effect_single, ← KrausFamily.isTP_iff_effect_eq_one] at h
    obtain ⟨A, B, ha, hb, he⟩ := Program.seq_clean
      (⟨_, ideal_branch (reader f) x.1, rfl⟩ : ((extract f).seq (spreadLetter p I)).act 0
        ((reader f).ideal.op x.1))
    obtain ⟨s, hs⟩ := extract_act f ha
    obtain ⟨z, rfl⟩ := spreadLetter_line B hb
    refine ⟨z * s, output_injective ?_⟩
    change outputBlock ((reader f).ideal.op x.1 * (polynomialCode f hd).embed) = _
    rw [output_mul, embed_block]
    have hm : ((z • columnsOf fun (a : κ) (_ : I) => a) * A) * f.encodeWord =
        (z * s) • columnsOf fun (a : κ) (_ : I) => a := by
      rw [Matrix.mul_assoc, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    refine Eq.trans ?_ (hm.trans ?_)
    · rw [← he]
      rfl
    rfl
  intro M
  have := LinearMap.congr_fun he M
  simpa only [KrausFamily.map_comp, KrausFamily.map_single] using this

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase
