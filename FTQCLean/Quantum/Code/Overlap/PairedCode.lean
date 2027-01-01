/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.PairedMixing
import FTQCLean.Quantum.Code.Overlap.ProductOverlap
import FTQCLean.Quantum.Code.Conditions
import FTQCLean.Quantum.Register.DickeTransition

/-!
# A qubit code from paired Dicke levels

The two columns have identical local diagonal data even at weight
`d`. Below that weight the off-diagonal entry vanishes by polynomial
annihilation. A local matrix unit of weight `d` gives a nonzero
off-diagonal entry and certifies the exact distance.
-/

open Finset Matrix Module Polynomial

namespace Dicke.Paired

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {a : α → ℕ} {o : α} {g c d : ℕ} {S : Finset ι} {E : Matrix (ι → F2) (ι → F2) ℂ}

private def levels (a : α → ℕ) (g c : ℕ) : α × Option Bool → ℕ
  | (i, none) => a i + c
  | (i, some false) => a i
  | (i, some true) => a i + g

omit [DecidableEq ι] in
private theorem mem_interval (h : Paired a o g c d (Fintype.card ι))
    (i : α) (j : Option Bool) :
    a i ≤ levels a g c (i, j) ∧ levels a g c (i, j) ≤ a i + c := by
  have := h.gap
  match j with
  | none => simp [levels]
  | some false => simp [levels]
  | some true => simp only [levels]; omega

private theorem far (h : Paired a o g c d (Fintype.card ι))
    (hs : S.card ≤ d) (he : E.IsSupportedOn S) (i j : α) (hij : i ≠ j)
    (b e : Option Bool) :
    ((table ι (levels a g c))ᴴ * E * table ι (levels a g c)) (i, b) (j, e) = 0 := by
  have := h.apart i j hij
  have := h.mem_interval i b
  have := h.mem_interval j e
  exact entry_zero he (by omega)

omit [DecidableEq ι] in
private theorem isolated (h : Paired a o g c d (Fintype.card ι))
    (hs : S.card ≤ d) (i : α) (b : Bool) :
    levels a g c (i, some b) + S.card < levels a g c (i, none) := by
  have := h.gap
  cases b <;> simp only [levels] <;> omega

variable [DecidableEq α]

private noncomputable def raw (ι : Type*) [Fintype ι] [DecidableEq ι] (a : α → ℕ)
    (o : α) (g c : ℕ) : Matrix (ι → F2) Bool ℂ :=
  table ι (levels a g c) * mix (signWeight a o)
    (fun i => relative (Fintype.card ι) g (a i)) (shiftMass a o (Fintype.card ι) g c)

private theorem raw_apply (h : Paired a o g c d (Fintype.card ι))
    (hs : S.card ≤ d) (he : E.IsSupportedOn S) (b e : Bool) :
    let n := Fintype.card ι
    let w := levels a g c
    let M := (table ι w)ᴴ * E * table ι w
    ((raw ι a o g c)ᴴ * E * raw ι a o g c) b e =
      ∑ i, ((if b = e then (singletonMass (shiftMass a o n g c i) b : ℂ) else 0) *
          M (i, none) (i, none) +
        (if b = e then (population a o n g i : ℂ)
          else ((signWeight a o i * relative n g (a i) : ℝ) : ℂ)) *
          M (i, some b) (i, some e)) := by
  intro n w M
  unfold raw
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ E,
    ← Matrix.mul_assoc _ (table ι (levels a g c)), ← Matrix.mul_assoc]
  exact mix_apply _ _ _ (fun i => relative_nonneg _ _ _) (h.far hs he)
    (fun i j => entry_zero he (.inl (h.isolated hs i j)))
    (fun i j => entry_zero he (.inr (h.isolated hs i j))) _ _

private theorem raw_diag (h : Paired a o g c d (Fintype.card ι))
    (hs : S.card ≤ d) (he : E.IsSupportedOn S) :
    ((raw ι a o g c)ᴴ * E * raw ι a o g c) false false =
      ((raw ι a o g c)ᴴ * E * raw ι a o g c) true true := by
  obtain ⟨p, hp, ep⟩ := exists_polynomial (α := α × Option Bool) he
  have ht (i : α) (j : Option Bool) := ep (levels a g c) (i, j)
    ((h.mem_interval i j).2.trans (h.upper i))
  rw [h.raw_apply hs he, h.raw_apply hs he]
  simp only [↓reduceIte, ht, levels]
  have hb := h.diagonal_balance (hp.trans hs)
  have hq (q : ℝ) : (q : ℂ) = (singletonMass q false : ℂ) - singletonMass q true := by
    rw [← Complex.ofReal_sub, singletonMass_sub]
  simp only [hq (shiftMass _ _ _ _ _ _), sub_mul, mul_sub, sum_sub_distrib] at hb
  rw [sum_add_distrib, sum_add_distrib]
  linear_combination hb

private theorem raw_cross (h : Paired a o g c d (Fintype.card ι))
    (hs : S.card ≤ d) (he : E.IsSupportedOn S) {p : ℂ[X]}
    (hp : p.natDegree ≤ d) (ep : Transition g E p) :
    ((raw ι a o g c)ᴴ * E * raw ι a o g c) false true = 0 ↔ p.coeff d = 0 := by
  rw [h.raw_apply hs he]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
  exact h.cross_eq_zero_iff hp _ fun i =>
    ep.entry_eq _ (i, some false) (i, some true) rfl (h.top i)

private theorem raw_cross_zero (h : Paired a o g c d (Fintype.card ι))
    (hs : S.card < d) (he : E.IsSupportedOn S) :
    ((raw ι a o g c)ᴴ * E * raw ι a o g c) false true = 0 := by
  obtain ⟨p, hp, ep⟩ := exists_transition_polynomial g he
  exact (h.raw_cross hs.le he (hp.trans hs.le) ep).mpr
    (coeff_eq_zero_of_natDegree_lt (hp.trans_lt hs))

private theorem raw_scalar (h : Paired a o g c d (Fintype.card ι))
    (hs : S.card < d) (he : E.IsSupportedOn S) :
    let U := raw ι a o g c
    Uᴴ * E * U = ((Uᴴ * E * U) false false) • (1 : Matrix Bool Bool ℂ) := by
  intro U
  have ht : (Uᴴ * E * U) true false = 0 := by
    have ha := congrArg star (h.raw_cross_zero hs he.conjTranspose)
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, ← Matrix.mul_assoc, star_zero] at ha
    exact ha
  have hf := h.raw_cross_zero hs he
  have hd := h.raw_diag hs.le he
  ext b e
  cases b <;> cases e <;> simp [U, ht, hf, hd]

private theorem raw_norm (h : Paired a o g c d (Fintype.card ι)) :
    (raw ι a o g c)ᴴ * raw ι a o g c =
      (mass a o (Fintype.card ι) g c : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  have he := isSupportedOn_one (X := fun _ => F2) (∅ : Finset ι)
  have hs : (∅ : Finset ι).card < d := by
    rw [card_empty]
    exact h.pos.trans_le h.step
  have ht (i : α) (j : Option Bool) := entry_self (w := levels a g c)
    (ι := ι) (a := (i, j)) ((h.mem_interval i j).2.trans (h.upper i))
  rw [← Matrix.mul_one (raw ι a o g c)ᴴ, h.raw_scalar hs he, h.raw_apply hs.le he]
  simp only [↓reduceIte, Matrix.mul_one, ht, mul_one, sum_add_distrib, mass,
    Complex.ofReal_add, Complex.ofReal_sum, singletonMass, Bool.false_eq_true]
  rw [add_comm]

private theorem raw_vacuum (h : Paired a o g c d (Fintype.card ι)) (b : Bool) :
    raw ι a o g c 0 b = if b then 0 else 1 := by
  have hlev (i : α × Option Bool) : levels a g c i = 0 ↔ i = (o, some false) := by
    have hp := h.pos
    have hc := h.gap
    have ha (k : α) : a k = 0 ↔ k = o := by rw [← h.zero, h.injective.eq_iff]
    rcases i with ⟨i, _ | (_ | _)⟩
    · simp [levels, (show c ≠ 0 by omega)]
    · simp [levels, ha]
    · simp [levels, hp.ne']
  rw [raw, Matrix.mul_apply]
  simp only [table_zero, hlev, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  exact mix_origin _ h.population_zero b

/-- Isometric encoder of the qubit, using three levels per node. -/
noncomputable def encoder (ι : Type*) [Fintype ι] [DecidableEq ι] (a : α → ℕ)
    (o : α) (g c : ℕ) : Matrix (ι → F2) Bool ℂ :=
  (Real.sqrt (mass a o (Fintype.card ι) g c) : ℂ)⁻¹ • raw ι a o g c

private theorem compress (h : Paired a o g c d (Fintype.card ι))
    (E : Matrix (ι → F2) (ι → F2) ℂ) :
    (encoder ι a o g c)ᴴ * E * encoder ι a o g c =
      (mass a o (Fintype.card ι) g c : ℂ)⁻¹ • ((raw ι a o g c)ᴴ * E * raw ι a o g c) := by
  rw [encoder, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (zero_le_one.trans h.one_le_mass)]

theorem isometry (h : Paired a o g c d (Fintype.card ι)) :
    (encoder ι a o g c)ᴴ * encoder ι a o g c = 1 := by
  have hm : (mass a o (Fintype.card ι) g c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le h.one_le_mass).ne'
  rw [← Matrix.mul_one (encoder ι a o g c)ᴴ, h.compress, Matrix.mul_one, h.raw_norm,
    smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- The paired-level qubit code. -/
noncomputable def code (ι : Type*) [Fintype ι] [DecidableEq ι] (a : α → ℕ)
    (o : α) (g c : ℕ) : QCode (ι → F2) :=
  LinearMap.range (encoder ι a o g c).mulVecLin

theorem finrank_code (h : Paired a o g c d (Fintype.card ι)) :
    finrank ℂ (code ι a o g c) = 2 := by
  rw [code, Matrix.finrank_range_mulVecLin_of_isometry h.isometry, Fintype.card_bool]

theorem distGE (h : Paired a o g c d (Fintype.card ι)) :
    (code ι a o g c).DistGE d := by
  intro S hs E he
  apply (QCode.mem_detectable_range_iff h.isometry).mpr
  rw [h.compress, h.raw_scalar hs (show E.IsSupportedOn S from he), smul_smul]
  exact ⟨_, rfl⟩

/-- The exact distance is one less than the number of pairs. -/
theorem distance (h : Paired a o g c d (Fintype.card ι)) :
    (code ι a o g c).distance = d := by
  refine le_antisymm ?_ (QCode.le_distance_iff.mpr h.distGE)
  by_contra! hd
  have hd' : (code ι a o g c).DistGE (d + 1) := by
    rwa [← QCode.le_distance_iff, Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (by simp)]
  have hcard : d ≤ (univ : Finset ι).card := by
    rw [card_univ]
    have := h.gap
    have := h.upper o
    omega
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq hcard
  obtain ⟨E, p, he, ep, hp, hc⟩ :=
    exists_transition_full_degree S (g := g) (by rw [hS]; exact h.step)
  rw [hS] at hp hc
  obtain ⟨z, hz⟩ := (QCode.mem_detectable_range_iff h.isometry).mp
    (hd' S (by omega) (show E ∈ supportedOperators (fun _ => F2) S from he))
  have ht := congrArg (fun M => M false true) hz
  have hm : (mass a o (Fintype.card ι) g c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le h.one_le_mass).ne'
  apply hc
  apply (h.raw_cross hS.le he hp.le ep).mp
  simpa [h.compress, hm] using ht

/-- Vacuum overlap is exactly the reciprocal common column mass. -/
theorem basisOverlap_zero (h : Paired a o g c d (Fintype.card ι)) :
    (code ι a o g c).basisOverlap 0 = (mass a o (Fintype.card ι) g c)⁻¹ := by
  rw [QCode.basisOverlap, Submodule.projMatrix_eq_mul_conjTranspose h.isometry
    (show LinearMap.range (encoder ι a o g c).mulVecLin = code ι a o g c from rfl),
    Matrix.mul_apply, Fintype.sum_bool]
  simp only [encoder, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply, h.raw_vacuum,
    Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_mul, zero_add, Complex.star_def,
    Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (zero_le_one.trans h.one_le_mass), ← Complex.ofReal_inv,
    Complex.ofReal_re]

end Dicke.Paired
