/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompileDecode

/-!
# A level compiled from gadgets: frames and the decoded rectangles

The memory of a compiled level records a frame of every block (Gottesman, Section 12.5.2, lines
11117–11156, for Pauli frames); the register of a block in the frame `f` is read through the
unitary `frU f` before the \*-decoder. The decoded register of a block carries, next to its
syndrome register with environments, a frame register. The rectangles of a realization, decoded
in the frames before and after them, restricted to the frames of the blocks of their location
and moving the frame registers of these blocks, are decoded rectangles of the simulated circuit
in the sense of `CMCircuit.DecRect` (Gottesman, Lemma 14.5 in the coordinates of
Section 14.4.2). For the default `Fr = Unit` the frame registers are trivial.

## Main definitions

* `Compile.blkOp`: an operator on the systems of the blocks, block by block.
* `Compile.frK`, `Compile.frEmb`, `Compile.frShift`: operators on the decoded registers with
  frame registers, the embedding in given frames, and the moves of the frames of some blocks.
* `SegLevel.vF`: the encoding in frames.
* `SegLevel.env0F`: the initial state of the syndrome and frame registers.
* `SegLevel.mrep`, `SegLevel.rectOp`, `SegLevel.rectLab`, `SegLevel.decRect`: the decoded
  rectangles of a realization for a truncation.

## Main statements

* `SegLevel.dconjF_piecewise`, `SegLevel.dconjF_mul_wdF`: decoding in frames an operator on
  the blocks of `T` sees only the frames of `T`.
* `SegLevel.fr_runMem_eqOn`, `SegLevel.fr_runMem_of_notMem`: the frames along a list of
  locations.
* `SegLevel.rectOp_tp`, `SegLevel.rectOp_local`: the decoded rectangles are trace preserving and
  act on the blocks of their location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.5.2, Definitions 14.2, 14.3, Section 14.4.2, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

set_option synthInstance.maxSize 512

namespace HilbertMB

open HilbertStrip

namespace Compile

section BlkOp

variable {B B' W : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype W]
  [DecidableEq W] (eb : B' ≃ B × W)

omit [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype W] [DecidableEq W] in
theorem cur_symm_apply {Y : Type} (σ : B' → Y) (b : B) (w : W) :
    (cur eb Y).symm σ b w = σ (eb.symm (b, w)) :=
  rfl

omit [DecidableEq B] in
/-- Operators on the systems of every block multiply block by block. -/
theorem blkOp_mul {Y : Type} [Fintype Y] (A A' : B → Matrix (W → Y) (W → Y) ℂ) :
    blkOp eb A * blkOp eb A' = blkOp eb fun b => A b * A' b := by
  classical
  rw [blkOp, blkOp, submatrix_mul_equiv, piKron_mul]
  rfl

omit [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype W] [DecidableEq W] in
theorem blkOp_conjTranspose {Y : Type} (A : B → Matrix (W → Y) (W → Y) ℂ) :
    (blkOp eb A)ᴴ = blkOp eb fun b => (A b)ᴴ := by
  rw [blkOp, conjTranspose_submatrix, piKron_conjTranspose]
  rfl

omit [Fintype B] [DecidableEq B'] [Fintype W] [DecidableEq W] in
/-- **An operator on the blocks of `T`, read on the physical systems**, is supported on the
systems of these blocks. -/
theorem isSupportedOn_submatrix_cur {Y : Type}
    {Z : Matrix (B → W → Y) (B → W → Y) ℂ} {T : Finset B}
    (hZ : Matrix.IsSupportedOn (X := fun _ : B => W → Y) Z T) :
    Matrix.IsSupportedOn (X := fun _ : B' => Y) (Z.submatrix (cur eb Y).symm (cur eb Y).symm)
      (univ.filter fun p => (eb p).1 ∈ T) := by
  have hmem : ∀ b w, eb.symm (b, w) ∈ (univ.filter fun p => (eb p).1 ∈ T) ↔ b ∈ T :=
    fun b w => by simp
  refine ⟨fun σ τ ⟨p, hp, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · refine hZ.1 _ _ ⟨(eb p).1, fun h => hp (by simpa using h), fun h => hne ?_⟩
    have := congrFun h (eb p).2
    rwa [cur_symm_apply, cur_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply] at this
  · refine hZ.2 _ _ _ _ (fun b hb => funext fun w => ?_) (fun b hb => funext fun w => ?_)
      (fun b hb => funext fun w => ?_) fun b hb => funext fun w => ?_
    · exact h1 _ ((hmem b w).2 hb)
    · exact h2 _ ((hmem b w).2 hb)
    · exact h3 _ fun h => hb ((hmem b w).1 h)
    · exact h4 _ fun h => hb ((hmem b w).1 h)

omit [DecidableEq B'] [DecidableEq W] in
/-- **An operator on the systems of the blocks of `T` and the identity on the others** is
supported on the systems of the blocks of `T`. -/
theorem isSupportedOn_blkOp {Y : Type} [DecidableEq Y] {A : B → Matrix (W → Y) (W → Y) ℂ}
    {T : Finset B} (hA : ∀ b ∉ T, A b = 1) :
    Matrix.IsSupportedOn (X := fun _ : B' => Y) (blkOp eb A)
      (univ.filter fun p => (eb p).1 ∈ T) := by
  have h : A = fun b => if b ∈ T then A b else 1 := funext fun b => by
    by_cases hb : b ∈ T
    · rw [ite_eq_left_iff.mpr fun h => absurd hb h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hb, hA b hb]
  rw [blkOp, h]
  exact isSupportedOn_submatrix_cur eb (Matrix.isSupportedOn_piKron_ite T A)

end BlkOp

/-! ### The frame registers -/

section FrameReg

variable {B Lb R Fr : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype R] [DecidableEq R] [Fintype Fr] [DecidableEq Fr]

/-- **An operator on the decoded register with syndromes and frames**: `Y` on the decoded
register with syndromes, `Φ` on the frame registers of the blocks. -/
def frK (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (Φ : Matrix (B → Fr) (B → Fr) ℂ) :
    Matrix ((B → Lb) × (B → R × Fr)) ((B → Lb) × (B → R × Fr)) ℂ :=
  (Y ⊗ₖ Φ).submatrix (EnvCode.eD B Fr Lb R) (EnvCode.eD B Fr Lb R)

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R]
  [Fintype Fr] [DecidableEq Fr] in
theorem frK_apply (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (Φ : Matrix (B → Fr) (B → Fr) ℂ) (x x' : B → Lb) (s s' : B → R × Fr) :
    frK Y Φ (x, s) (x', s') =
      Y (x, fun b => (s b).1) (x', fun b => (s' b).1) * Φ (fun b => (s b).2) fun b => (s' b).2 :=
  rfl

omit [DecidableEq Lb] [DecidableEq R] [DecidableEq Fr] in
theorem frK_mul (Y Y' : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (Φ Φ' : Matrix (B → Fr) (B → Fr) ℂ) : frK Y Φ * frK Y' Φ' = frK (Y * Y') (Φ * Φ') := by
  rw [frK, frK, submatrix_mul_equiv, ← mul_kronecker_mul]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R]
  [Fintype Fr] [DecidableEq Fr] in
theorem frK_conjTranspose (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (Φ : Matrix (B → Fr) (B → Fr) ℂ) : (frK Y Φ)ᴴ = frK Yᴴ Φᴴ := by
  rw [frK, frK, conjTranspose_submatrix, conjTranspose_kronecker]

omit [DecidableEq B] [Fintype Lb] [Fintype R] [Fintype Fr] in
theorem frK_one : frK (1 : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (1 : Matrix (B → Fr) (B → Fr) ℂ) = 1 := by
  rw [frK, one_kronecker_one, submatrix_one_equiv]

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R]
  [Fintype Fr] [DecidableEq Fr] in
theorem frK_zero (Φ : Matrix (B → Fr) (B → Fr) ℂ) :
    frK (0 : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ) Φ = 0 := by
  rw [frK, zero_kronecker, submatrix_zero]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R]
  [Fintype Fr] [DecidableEq Fr] in
theorem frK_zero_right (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ) :
    frK Y (0 : Matrix (B → Fr) (B → Fr) ℂ) = 0 := by
  rw [frK, kronecker_zero, submatrix_zero]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R]
  [Fintype Fr] [DecidableEq Fr] in
theorem frK_sum_left {ι : Type*} (s : Finset ι)
    (Y : ι → Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (Φ : Matrix (B → Fr) (B → Fr) ℂ) : frK (∑ i ∈ s, Y i) Φ = ∑ i ∈ s, frK (Y i) Φ := by
  ext y z
  simp only [frK, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R]
  [Fintype Fr] [DecidableEq Fr] in
theorem frK_sum_right {ι : Type*} (s : Finset ι)
    (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (Φ : ι → Matrix (B → Fr) (B → Fr) ℂ) : frK Y (∑ i ∈ s, Φ i) = ∑ i ∈ s, frK Y (Φ i) := by
  ext y z
  simp only [frK, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R]
  [Fintype Fr] [DecidableEq Fr] in
/-- A product of an operator on the decoded register and one on the syndromes, with an operator
on the frames. -/
theorem frK_kronecker (X : Matrix (B → Lb) (B → Lb) ℂ) (A : Matrix (B → R) (B → R) ℂ)
    (Φ : Matrix (B → Fr) (B → Fr) ℂ) :
    frK (X ⊗ₖ A) Φ = X ⊗ₖ (A ⊗ₖ Φ).submatrix (BlockCode.pairEquiv B R Fr)
      (BlockCode.pairEquiv B R Fr) := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  simp only [frK_apply, kroneckerMap_apply, submatrix_apply, mul_assoc]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R]
  [Fintype Fr] [DecidableEq Fr] in
/-- **An operator on the blocks of `T` with syndromes, and an operator on the frames of the blocks
of `T`, act on the blocks of `T` and their syndromes with frames.** -/
theorem isBlockLocal_frK {Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ}
    {Φ : Matrix (B → Fr) (B → Fr) ℂ} {T : Finset B} (hY : IsBlockLocal Y T)
    (hΦ : Matrix.IsSupportedOn (X := fun _ : B => Fr) Φ T) : IsBlockLocal (frK Y Φ) T := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · change Y (fun b => (σ b).1, fun b => (σ b).2.1) (fun b => (τ b).1, fun b => (τ b).2.1) *
        Φ (fun b => (σ b).2.2) (fun b => (τ b).2.2) = 0
    by_cases h : ((σ v).1, (σ v).2.1) = ((τ v).1, (τ v).2.1)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h
      have h' : (σ v).2.2 ≠ (τ v).2.2 := fun h' => hne (Prod.ext e1 (Prod.ext e2 h'))
      exact mul_eq_zero_of_right _ (hΦ.1 _ _ ⟨v, hv, h'⟩)
    · exact mul_eq_zero_of_left (hY.1 (fun b => ((σ b).1, (σ b).2.1))
        (fun b => ((τ b).1, (τ b).2.1)) ⟨v, hv, h⟩) _
  · change Y (fun b => (σ b).1, fun b => (σ b).2.1) (fun b => (τ b).1, fun b => (τ b).2.1) *
        Φ (fun b => (σ b).2.2) (fun b => (τ b).2.2) =
      Y (fun b => (σ' b).1, fun b => (σ' b).2.1) (fun b => (τ' b).1, fun b => (τ' b).2.1) *
        Φ (fun b => (σ' b).2.2) (fun b => (τ' b).2.2)
    congr 1
    · exact hY.2 (fun b => ((σ b).1, (σ b).2.1)) (fun b => ((τ b).1, (τ b).2.1))
        (fun b => ((σ' b).1, (σ' b).2.1)) (fun b => ((τ' b).1, (τ' b).2.1))
        (fun v hv => by simp [h1 v hv]) (fun v hv => by simp [h2 v hv])
        (fun v hv => by simp [h3 v hv]) fun v hv => by simp [h4 v hv]
    · exact hΦ.2 _ _ _ _ (fun v hv => by simp [h1 v hv]) (fun v hv => by simp [h2 v hv])
        (fun v hv => by simp [h3 v hv]) fun v hv => by simp [h4 v hv]

/-- **The embedding of the decoded register with syndromes into the one with frames**, the
frames of the blocks being `f`. -/
def frEmb (f : B → Fr) : Matrix ((B → Lb) × (B → R × Fr)) ((B → Lb) × (B → R)) ℂ :=
  Matrix.of fun y z => if (EnvCode.eD B Fr Lb R y).1 = z ∧ (EnvCode.eD B Fr Lb R y).2 = f
    then 1 else 0

omit [DecidableEq Lb] [DecidableEq R] [DecidableEq Fr] in
theorem sum_eD {M : Type*} [AddCommMonoid M] (g : (B → Lb) × (B → R × Fr) → M) :
    ∑ y, g y = ∑ z : (B → Lb) × (B → R), ∑ f : B → Fr, g ((EnvCode.eD B Fr Lb R).symm (z, f)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (EnvCode.eD B Fr Lb R) _ _ fun y => by
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]

/-- **The frame operators on the embedded register**: if `Φ` moves the frames `f` to `f'`, then
`Y ⊗ Φ` on the embedding in the frames `f` is the embedding in the frames `f'` of `Y`. -/
theorem frK_mul_frEmb (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    {Φ : Matrix (B → Fr) (B → Fr) ℂ} {f f' : B → Fr}
    (hΦ : ∀ σ, Φ σ f = if σ = f' then 1 else 0) :
    frK Y Φ * frEmb f = frEmb f' * Y := by
  ext y z
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eD]
  simp only [frK, frEmb, submatrix_apply, kroneckerMap_apply, Matrix.of_apply,
    Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_and, ite_mul, one_mul, zero_mul]
  simp [hΦ]

/-- The embedding in given frames is an isometry. -/
theorem conjTranspose_frEmb_mul_frEmb (f : B → Fr) :
    (frEmb (Lb := Lb) (R := R) f)ᴴ * frEmb (Lb := Lb) (R := R) f = 1 := by
  ext z z'
  rw [Matrix.mul_apply, sum_eD]
  simp only [frEmb, conjTranspose_apply, Matrix.of_apply, Equiv.apply_symm_apply]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single z' fun x hx => by simp [hx],
    Fintype.sum_eq_single f fun x hx => by simp [hx]]
  simp [Matrix.one_apply, eq_comm]

omit [Fintype Fr] in
/-- **A state embedded in given frames** is the state with the frame registers in the pure state
of these frames. -/
theorem frEmb_mul_mul_conjTranspose (f : B → Fr)
    (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ) :
    frEmb f * Y * (frEmb f)ᴴ = frK Y (Matrix.single f f 1) := by
  ext y y'
  simp only [Matrix.mul_apply, frEmb, frK, conjTranspose_apply, Matrix.of_apply, submatrix_apply,
    kroneckerMap_apply, Matrix.single_apply]
  simp [ite_and, eq_comm, apply_ite (starRingEnd ℂ)]
  split_ifs <;> rfl

/-- An operator on the frames vanishing on the frames `f` vanishes on the embedding in `f`. -/
theorem frK_mul_frEmb_eq_zero (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    {Φ : Matrix (B → Fr) (B → Fr) ℂ} {f : B → Fr} (hΦ : ∀ σ, Φ σ f = 0) :
    frK Y Φ * frEmb (Lb := Lb) (R := R) f = 0 := by
  ext y z
  rw [Matrix.mul_apply, sum_eD]
  simp only [frK, frEmb, submatrix_apply, kroneckerMap_apply, Matrix.of_apply,
    Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_and]
  simp [hΦ]

/-- **The frames of the blocks of `T` moved from `g` to `f`**, the frame registers of the other
blocks left alone. -/
def frShift (T : Finset B) (g f : B → Fr) : Matrix (B → Fr) (B → Fr) ℂ :=
  piKron fun b => if b ∈ T then Matrix.single (f b) (g b) 1 else 1

omit [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R] [Fintype Fr] in
theorem frShift_apply (T : Finset B) (g f σ τ : B → Fr) :
    frShift T g f σ τ =
      ∏ b, if b ∈ T then (if f b = σ b ∧ g b = τ b then 1 else 0) else
        (if σ b = τ b then 1 else 0) := by
  simp only [frShift, piKron_apply]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs <;> simp_all [Matrix.one_apply]

omit [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R] in
/-- Moving the frames of the blocks of `T` from `g` to `f` and back is the projection on the
frames `g` on `T`. -/
theorem conjTranspose_frShift_mul_frShift (T : Finset B) (g f : B → Fr) :
    (frShift T g f)ᴴ * frShift T g f = frShift T g g := by
  unfold frShift
  rw [piKron_conjTranspose, piKron_mul]
  congr 1
  funext b
  split_ifs
  · rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
  · rw [conjTranspose_one, Matrix.one_mul]

omit [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R] in
theorem frShift_mul_frShift (T : Finset B) (f₁ f₂ f₃ : B → Fr) :
    frShift T f₂ f₃ * frShift T f₁ f₂ = frShift T f₁ f₃ := by
  rw [frShift, frShift, frShift, piKron_mul]
  congr 1
  funext b
  split_ifs
  · rw [Matrix.single_mul_single_same, mul_one]
  · rw [Matrix.one_mul]

omit [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R] [Fintype Fr] in
/-- Moving the frames of the blocks of `T` acts on the frame registers of these blocks. -/
theorem isSupportedOn_frShift (T : Finset B) (g f : B → Fr) :
    Matrix.IsSupportedOn (X := fun _ : B => Fr) (frShift T g f) T :=
  Matrix.isSupportedOn_piKron_ite T _

omit [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R] [Fintype Fr] in
/-- **Moving the frames of the blocks of `T` on a frame register in a given frame** `f`, from
frames `g` agreeing with `f` on `T`, gives the register in the frame `fo` on `T` and `f`
elsewhere. -/
theorem frShift_apply_of_eqOn (T : Finset B) {g f : B → Fr} (fo : B → Fr)
    (hg : ∀ b ∈ T, g b = f b) (σ : B → Fr) :
    frShift T g fo σ f = if σ = T.piecewise fo f then 1 else 0 := by
  rw [frShift_apply]
  by_cases hσ : σ = T.piecewise fo f
  · subst hσ
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    refine Finset.prod_eq_one fun b _ => ?_
    by_cases hb : b ∈ T
    · simp [hb, hg b hb]
    · simp [hb]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hσ]
    obtain ⟨b, hb⟩ : ∃ b, σ b ≠ T.piecewise fo f b := by
      by_contra hc
      push Not at hc
      exact hσ (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    by_cases hbT : b ∈ T
    · rw [Finset.piecewise_eq_of_mem _ _ _ hbT] at hb
      simp [hbT, Ne.symm hb]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hbT] at hb
      simp [hbT, hb]

omit [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R] [Fintype Fr] in
/-- Moving the frames of the blocks of `T` from `g` vanishes on a frame register in a frame
disagreeing with `g` on `T`. -/
theorem frShift_apply_of_ne (T : Finset B) {g f : B → Fr} (fo : B → Fr) {b : B} (hb : b ∈ T)
    (hne : g b ≠ f b) (σ : B → Fr) : frShift T g fo σ f = 0 := by
  rw [frShift_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb, hne])

omit [Fintype Lb] [DecidableEq Lb] [Fintype R] [DecidableEq R] in
/-- **The frame sectors of the blocks of `T`** resolve the identity: the projections on the
frames `g` on `T`, over the frames `g` that are the default frame off `T`. -/
theorem sum_frShift_self [Inhabited Fr] (T : Finset B) :
    ∑ g : B → Fr, (if ∀ b ∉ T, g b = default then frShift T g g else 0) = 1 := by
  have h : ∀ g : B → Fr, (if ∀ b ∉ T, g b = default then frShift T g g else 0) =
      piKron fun b => if b ∈ T then Matrix.single (g b) (g b) (1 : ℂ) else
        if g b = default then 1 else 0 := by
    intro g
    by_cases hg : ∀ b ∉ T, g b = default
    · rw [ite_eq_left_iff.mpr fun h => absurd hg h, frShift]
      congr 1
      funext b
      by_cases hb : b ∈ T
      · simp [hb]
      · simp [hb, hg b hb]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hg]
      push Not at hg
      obtain ⟨b, hb, hgb⟩ := hg
      ext σ τ
      rw [piKron_apply, Matrix.zero_apply]
      exact (Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb, hgb])).symm
  rw [Finset.sum_congr rfl fun g _ => h g,
    piKron_sum (F := fun b (x : Fr) => if b ∈ T then Matrix.single x x (1 : ℂ) else
      if x = default then 1 else 0)]
  rw [← piKron_one]
  congr 1
  funext b
  by_cases hb : b ∈ T
  · simp only [hb, ite_true]
    ext x y
    rw [Matrix.sum_apply, Finset.sum_eq_single x
      (fun z _ hz => by simp [hz]) (by simp)]
    simp [Matrix.single_apply, Matrix.one_apply]
  · simp [hb]

/-- **The filters of several blocks of a code with frame registers** are those of the code,
acting trivially on the frames. -/
theorem one_kronecker_gFilt_envExt_eq_frK {Y : Type} [Fintype Y] [DecidableEq Y]
    (Q : BlockCode Y Lb R) (f₀ : Fr) (T : Finset B) (s : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (Q.envExt Fr f₀).gFilt T s =
      frK ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt T s) 1 :=
  Q.one_kronecker_gFilt_envExt f₀ T s

/-- **The filter of one block of a code with frame registers** is that of the code, acting
trivially on the frames. -/
theorem one_kronecker_place1_envExt_eq_frK {Y : Type} [Fintype Y] [DecidableEq Y]
    (Q : BlockCode Y Lb R) (f₀ : Fr) (b : B) (s : ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b ((Q.envExt Fr f₀).filt s) =
      frK ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b (Q.filt s)) 1 := by
  have h := one_kronecker_gFilt_envExt_eq_frK Q f₀ {b} fun _ => s
  rwa [BlockCode.gFilt_singleton, BlockCode.gFilt_singleton] at h

end FrameReg

end Compile

open Compile

section Paths

variable {n : ℕ} {M Out R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The paths through a list of locations are trace preserving.** -/
private theorem sum_pOp_conjTranspose_mul_pOp {L : Type} [Fintype L] [DecidableEq L]
    {C : CMCircuit n L M Out} (r : C.ViewRealization R F) :
    ∀ (l : List (Fin (n + 2))) (m : M), ∑ p : r.PIdx l, (r.pOp l m p)ᴴ * r.pOp l m p = 1
  | [], _ => by
    change ∑ _p : Unit, (1 : Matrix (L × R) (L × R) ℂ)ᴴ * 1 = 1
    simp
  | x :: l, m => by
    change ∑ p : r.I x × r.PIdx l, (r.pOp l _ p.2 * r.op x (C.gate x m) p.1)ᴴ *
      (r.pOp l _ p.2 * r.op x (C.gate x m) p.1) = 1
    rw [Fintype.sum_prod_type, ← r.tp x m]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul]
    rw [sum_pOp_conjTranspose_mul_pOp r l, Matrix.mul_one]

/-- **A path through locations acting on the blocks of `T` acts on these blocks** and their
environments. -/
private theorem isBlockLocal_pOp_of_subset {B Lb Eb : Type} [Fintype B] [DecidableEq B]
    [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] {C : CMCircuit n (B → Lb) M Out}
    {blk : Fin (n + 2) → Finset B} (r : C.ViewLocalRealization blk Eb F) {T : Finset B} :
    ∀ l : List (Fin (n + 2)), (∀ x ∈ l, blk x ⊆ T) → ∀ (m : M) (p : r.toViewRealization.PIdx l),
      IsBlockLocal (r.toViewRealization.pOp l m p) T
  | [], _, _, _ => MemTower.isBlockLocal_one' T
  | x :: l, h, m, p =>
    (isBlockLocal_pOp_of_subset r l (fun y hy => h y (List.mem_cons_of_mem x hy)) _ p.2).mul
      (Matrix.IsSupportedOn.mono (r.loc_local x m p.1) (h x List.mem_cons_self))

end Paths

section Level

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']

namespace SegLevel

variable {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb)

/-- The frame operators are unitary. -/
theorem conjTranspose_frameOp_mul (f : B → Fr) : (H.frameOp f)ᴴ * H.frameOp f = 1 := by
  have h : ∀ b, (H.frU (f b))ᴴ * H.frU (f b) = 1 := fun b =>
    mem_unitaryGroup_iff'.mp (H.frU_mem _)
  rw [frameOp, blkOp_conjTranspose, blkOp_mul]
  simp only [h]
  exact blkOp_one H.eb

theorem frameOp_mul_conjTranspose (f : B → Fr) : H.frameOp f * (H.frameOp f)ᴴ = 1 := by
  have h : ∀ b, H.frU (f b) * (H.frU (f b))ᴴ = 1 := fun b =>
    mem_unitaryGroup_iff.mp (H.frU_mem _)
  rw [frameOp, blkOp_conjTranspose, blkOp_mul]
  simp only [h]
  exact blkOp_one H.eb

/-- **The frames of the blocks outside `T` and the frames `f` on `T`**: the frame operator of
frames `f` is that of `f` on `T` times that of `f` off `T`. -/
theorem frameOp_piecewise (T : Finset B) (f f' : B → Fr) :
    H.frameOp (T.piecewise f f') =
      H.frameOp (T.piecewise f fun _ => default) *
        H.frameOp (T.piecewise (fun _ => default) f') := by
  rw [frameOp, frameOp, frameOp, blkOp_mul]
  congr 1
  funext b
  by_cases hb : b ∈ T
  · simp [Finset.piecewise_eq_of_mem _ _ _ hb, H.frU_default]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hb, H.frU_default]

/-- The frame operator of frames that are the default frame off `T` acts on the systems of the
blocks of `T`. -/
theorem isSupportedOn_frameOp {T : Finset B} {f : B → Fr} (hf : ∀ b ∉ T, f b = default) :
    Matrix.IsSupportedOn (X := fun _ : B' => Lb') (H.frameOp f)
      (univ.filter fun p => (H.eb p).1 ∈ T) :=
  isSupportedOn_blkOp H.eb fun b hb => by rw [hf b hb, H.frU_default]

omit [Fintype Eb] in
/-- The frame operator of frames that are the default frame off `T`, with the identity on the
environments, acts on the systems of the blocks of `T`. -/
theorem isBlockLocal_frameOp {T : Finset B} {f : B → Fr} (hf : ∀ b ∉ T, f b = default) :
    IsBlockLocal (H.frameOp f ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ))
      (univ.filter fun p => (H.eb p).1 ∈ T) :=
  isBlockLocal_kronecker (H.isSupportedOn_frameOp hf) (Matrix.isSupportedOn_one _)

/-- The \*-decoder in given frames is an isometry. -/
theorem conjTranspose_wdF_mul (f : B → Fr) : (H.wdF e₀ f)ᴴ * H.wdF e₀ f = 1 := by
  rw [wdF, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wd H.code H.eb e₀)ᴴ,
    conjTranspose_mul_wd, Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, conjTranspose_frameOp_mul, Matrix.one_mul, one_kronecker_one]

/-- The \*-decoder in given frames is a coisometry. -/
theorem wdF_mul_conjTranspose (f : B → Fr) : H.wdF e₀ f * (H.wdF e₀ f)ᴴ = 1 := by
  rw [wdF, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (H.frameOp f ⊗ₖ _),
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    frameOp_mul_conjTranspose, Matrix.one_mul, one_kronecker_one, Matrix.one_mul,
    wd_mul_conjTranspose]

/-- Decoding in frames is multiplicative along the frames. -/
theorem dconjF_mul (f₂ f₁ f₀ : B → Fr)
    (X Y : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    H.dconjF e₀ f₂ f₁ X * H.dconjF e₀ f₁ f₀ Y = H.dconjF e₀ f₂ f₀ (X * Y) := by
  simp only [dconjF, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (H.wdF e₀ f₁)ᴴ, conjTranspose_wdF_mul, Matrix.one_mul]

/-- Decoding in frames and the conjugate transpose. -/
theorem dconjF_conjTranspose (f' f : B → Fr)
    (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    (H.dconjF e₀ f' f X)ᴴ = H.dconjF e₀ f f' Xᴴ := by
  simp only [dconjF, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Decoding the identity in the same frames gives the identity. -/
theorem dconjF_one (f : B → Fr) : H.dconjF e₀ f f 1 = 1 := by
  rw [dconjF, Matrix.mul_one, wdF_mul_conjTranspose]

/-- Decoding in frames is additive. -/
theorem dconjF_sum {ι : Type*} (s : Finset ι) (f' f : B → Fr)
    (X : ι → Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    H.dconjF e₀ f' f (∑ i ∈ s, X i) = ∑ i ∈ s, H.dconjF e₀ f' f (X i) := by
  simp only [dconjF, Matrix.mul_sum, Matrix.sum_mul]

/-- **Decoding in frames is decoding after the frame operators.** -/
theorem dconjF_eq_dconj (f' f : B → Fr)
    (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    H.dconjF e₀ f' f X = dconj H.code H.eb e₀
      ((H.frameOp f' ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) * X *
        (H.frameOp f ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ))ᴴ) := by
  rw [dconjF, dconj, wdF, wdF, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Decoding in frames an operator on the systems of the blocks of `T`** only sees the frames
of the blocks of `T`, when the frames after it are those before it off `T`. -/
theorem dconjF_piecewise {T : Finset B} {f' f : B → Fr} (hff : ∀ b ∉ T, f' b = f b)
    {X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ}
    (hX : IsBlockLocal X (univ.filter fun p => (H.eb p).1 ∈ T)) :
    H.dconjF e₀ f' f X =
      H.dconjF e₀ (T.piecewise f' fun _ => default) (T.piecewise f fun _ => default) X := by
  have e1 : H.frameOp f' = H.frameOp (T.piecewise f' fun _ => default) *
      H.frameOp (T.piecewise (fun _ => default) f) := by
    have h : T.piecewise f' f = f' := funext fun b => by
      by_cases hb : b ∈ T
      · rw [Finset.piecewise_eq_of_mem _ _ _ hb]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hb, hff b hb]
    rw [← H.frameOp_piecewise T f' f, h]
  have e2 : H.frameOp f = H.frameOp (T.piecewise f fun _ => default) *
      H.frameOp (T.piecewise (fun _ => default) f) := by
    rw [← H.frameOp_piecewise T f f, Finset.piecewise_same]
  have hU : IsBlockLocal (H.frameOp (T.piecewise (fun _ => default) f) ⊗ₖ
      (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) (univ.filter fun p => (H.eb p).1 ∈ Tᶜ) :=
    H.isBlockLocal_frameOp fun b hb => by
      rw [Finset.piecewise_eq_of_mem _ _ _ (by simpa using hb)]
  have hdisj : Disjoint (univ.filter fun p => (H.eb p).1 ∈ T)
      (univ.filter fun p => (H.eb p).1 ∈ Tᶜ) :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 => (Finset.mem_compl.mp h2) h1
  have hc := AdaptiveCM.isBlockLocal_commute hX hU hdisj
  have hUU : (H.frameOp (T.piecewise (fun _ => default) f) ⊗ₖ
      (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) * (H.frameOp (T.piecewise (fun _ => default) f) ⊗ₖ
      (1 : Matrix (B' → Eb) (B' → Eb) ℂ))ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      frameOp_mul_conjTranspose, Matrix.one_mul, one_kronecker_one]
  rw [dconjF_eq_dconj, dconjF_eq_dconj, e1, e2]
  refine congrArg (dconj H.code H.eb e₀) ?_
  generalize H.frameOp (T.piecewise (fun _ => default) f) = u at hc hUU ⊢
  generalize H.frameOp (T.piecewise f' fun _ => default) = a'
  generalize H.frameOp (T.piecewise f fun _ => default) = a
  have k1 : (a' * u) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ) =
      (a' ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) * (u ⊗ₖ 1) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have k2 : (a * u) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ) =
      (a ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) * (u ⊗ₖ 1) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [k1, k2, conjTranspose_mul, Matrix.mul_assoc (a' ⊗ₖ _), ← hc, ← Matrix.mul_assoc (a' ⊗ₖ _),
    Matrix.mul_assoc _ (u ⊗ₖ _), ← Matrix.mul_assoc (u ⊗ₖ _), hUU, Matrix.one_mul]

/-- **The fibre identity of the frames**: decoding an operator on the systems of the blocks of
`T` with frames `fo` after it, default off `T`, and the frames `f` restricted to `T` before it,
then encoding in the frames `f`, is the operator followed by encoding in the frames `fo` on `T`
and `f` off `T`. -/
theorem dconjF_mul_wdF {T : Finset B} {fo f : B → Fr} (hfo : ∀ b ∉ T, fo b = default)
    {X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ}
    (hX : IsBlockLocal X (univ.filter fun p => (H.eb p).1 ∈ T)) :
    H.dconjF e₀ fo (T.piecewise f fun _ => default) X * H.wdF e₀ f =
      H.wdF e₀ (T.piecewise fo f) * X := by
  have e1 : H.frameOp (T.piecewise fo f) = H.frameOp fo *
      H.frameOp (T.piecewise (fun _ => default) f) := by
    have h : T.piecewise fo (fun _ => default) = fo := funext fun b => by
      by_cases hb : b ∈ T
      · rw [Finset.piecewise_eq_of_mem _ _ _ hb]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hb, hfo b hb]
    rw [H.frameOp_piecewise T fo f, h]
  have e2 : H.frameOp f = H.frameOp (T.piecewise f fun _ => default) *
      H.frameOp (T.piecewise (fun _ => default) f) := by
    rw [← H.frameOp_piecewise T f f, Finset.piecewise_same]
  have hU : IsBlockLocal (H.frameOp (T.piecewise (fun _ => default) f) ⊗ₖ
      (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) (univ.filter fun p => (H.eb p).1 ∈ Tᶜ) :=
    H.isBlockLocal_frameOp fun b hb => by
      rw [Finset.piecewise_eq_of_mem _ _ _ (by simpa using hb)]
  have hdisj : Disjoint (univ.filter fun p => (H.eb p).1 ∈ T)
      (univ.filter fun p => (H.eb p).1 ∈ Tᶜ) :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 => (Finset.mem_compl.mp h2) h1
  have hc := AdaptiveCM.isBlockLocal_commute hX hU hdisj
  have hAA : (H.frameOp (T.piecewise f fun _ => default) ⊗ₖ
      (1 : Matrix (B' → Eb) (B' → Eb) ℂ))ᴴ * (H.frameOp (T.piecewise f fun _ => default) ⊗ₖ
      (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      conjTranspose_frameOp_mul, Matrix.one_mul, one_kronecker_one]
  unfold dconjF wdF
  rw [e1, e2, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (wd H.code H.eb e₀)ᴴ (wd H.code H.eb e₀), conjTranspose_mul_wd,
    Matrix.one_mul]
  generalize H.frameOp (T.piecewise (fun _ => default) f) = u at hc ⊢
  generalize H.frameOp (T.piecewise f fun _ => default) = a at hAA ⊢
  have k1 : (H.frameOp fo * u) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ) =
      (H.frameOp fo ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) * (u ⊗ₖ 1) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have k2 : (a * u) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ) =
      (a ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)) * (u ⊗ₖ 1) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [k1, k2, ← Matrix.mul_assoc (a ⊗ₖ _)ᴴ, hAA, Matrix.one_mul, hc]
  simp only [Matrix.mul_assoc]

omit [Fintype Eb] in
/-- The frame operator of frames that are the default frame off `T`, conjugate transposed, with
the identity on the environments, acts on the systems of the blocks of `T`. -/
theorem isBlockLocal_frameOp_conjTranspose {T : Finset B} {f : B → Fr}
    (hf : ∀ b ∉ T, f b = default) :
    IsBlockLocal (H.frameOp f ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ))ᴴ
      (univ.filter fun p => (H.eb p).1 ∈ T) := by
  rw [conjTranspose_kronecker, conjTranspose_one, frameOp, blkOp_conjTranspose]
  exact isBlockLocal_kronecker (isSupportedOn_blkOp H.eb fun b hb => by
    rw [hf b hb, H.frU_default, conjTranspose_one]) (Matrix.isSupportedOn_one _)

/-- **Decoding in frames default off `T` an operator on the systems of the blocks of `T`** gives
an operator on the blocks of `T` and their syndrome registers. -/
theorem isBlockLocal_dconjF {T : Finset B} {f' f : B → Fr} (hf' : ∀ b ∉ T, f' b = default)
    (hf : ∀ b ∉ T, f b = default)
    {X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ}
    (hX : IsBlockLocal X (univ.filter fun p => (H.eb p).1 ∈ T)) :
    IsBlockLocal (H.dconjF e₀ f' f X) T := by
  rw [dconjF_eq_dconj]
  exact isBlockLocal_dconj H.code H.eb e₀ (fun p hp => (Finset.mem_filter.1 hp).2)
    (((H.isBlockLocal_frameOp hf').mul hX).mul (H.isBlockLocal_frameOp_conjTranspose hf))

omit [Fintype Eb] [DecidableEq Eb] in
/-- **Frames agreeing on `T` keep agreeing on `T`** along a list of locations acting on blocks of
`T`, when the two memories select the same instruments along it. -/
theorem fr_runMem_eqOn {T : Finset B} : ∀ (l : List (Fin (n' + 2))), (∀ x ∈ l, H.fb x ⊆ T) →
    ∀ (m₁ m₂ : M') (o : C'.OPath l), (∀ b ∈ T, H.fr m₁ b = H.fr m₂ b) →
      C'.SameGates l m₁ m₂ o → ∀ b ∈ T, H.fr (C'.runMem l m₁ o) b = H.fr (C'.runMem l m₂ o) b
  | [], _, _, _, _, h, _ => h
  | x :: l, hl, m₁, m₂, o, h, hs =>
    fr_runMem_eqOn l (fun y hy => hl y (List.mem_cons_of_mem x hy)) _ _ o.2 (fun b hb => by
      by_cases hx : b ∈ H.fb x
      · exact H.fr_upd x m₁ m₂ o.1 (fun b' hb' => h b' (hl x List.mem_cons_self hb')) hs.1 b hx
      · rw [H.fr_local x m₁ o.1 b hx, H.fr_local x m₂ o.1 b hx]
        exact h b hb) hs.2

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The frames of the other blocks do not change** along a list of locations acting on blocks
of `T`. -/
theorem fr_runMem_of_notMem {T : Finset B} : ∀ (l : List (Fin (n' + 2))),
    (∀ x ∈ l, H.fb x ⊆ T) → ∀ (m : M') (o : C'.OPath l), ∀ b ∉ T,
      H.fr (C'.runMem l m o) b = H.fr m b
  | [], _, _, _, _, _ => rfl
  | x :: l, hl, m, o, b, hb => by
    change H.fr (C'.runMem l (C'.upd x m o.1) o.2) b = H.fr m b
    rw [fr_runMem_of_notMem l (fun y hy => hl y (List.mem_cons_of_mem x hy)) _ o.2 b hb,
      H.fr_local x m o.1 b fun hx => hb (hl x List.mem_cons_self hx)]

/-- **The encoding in frames**: the \*-decoder in the frames `f`, followed by the embedding of
the decoded register with syndromes into the registers with frames, in the frames `f`. -/
noncomputable def vF (f : B → Fr) :
    Matrix ((B → Lb) × (B → (Rb × (W → Eb)) × Fr)) ((B' → Lb') × (B' → Eb)) ℂ :=
  frEmb f * H.wdF e₀ f

/-- Conjugating by the encoding in frames is decoding in frames, with the frame registers in the
frames `f`. -/
theorem vF_mul_mul_conjTranspose (f : B → Fr)
    (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    H.vF e₀ f * X * (H.vF e₀ f)ᴴ = frK (H.dconjF e₀ f f X) (Matrix.single f f 1) := by
  rw [vF, conjTranspose_mul, ← frEmb_mul_mul_conjTranspose, dconjF]
  simp only [Matrix.mul_assoc]

/-- **The initial state of the syndrome and frame registers**: the syndromes and environments
`env0` with every frame the default one. -/
noncomputable def env0F :
    Matrix (B → (Rb × (W → Eb)) × Fr) (B → (Rb × (W → Eb)) × Fr) ℂ :=
  (H.env0 r ⊗ₖ Matrix.single (fun _ => default) (fun _ => default) 1).submatrix
    (BlockCode.pairEquiv B _ Fr) (BlockCode.pairEquiv B _ Fr)

/-- The initial state of the syndrome and frame registers is positive semidefinite. -/
theorem env0F_psd : (H.env0F r).PosSemidef := by
  refine (PosSemidef.kronecker (H.env0_psd r) ?_).submatrix _
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.2 fun b => by rw [Pi.single_apply]; split_ifs <;> simp

/-- The initial state of the syndrome and frame registers has trace one. -/
theorem env0F_trace : (H.env0F r).trace = 1 := by
  rw [env0F, trace_submatrix_equiv, trace_kronecker, H.env0_trace, trace_single_eq_same, mul_one]

/-- The initial state of the syndrome and frame registers passes the `0`-filter of every block
whose input is not raw. -/
theorem place1_filt_mul_env0F (b : B) (hb : H.frRaw (H.frIn b) = false) :
    BlockCode.place1 b (((H.code.envExt (W → Eb) e₀).envExt Fr default).filt 0) * H.env0F r =
      H.env0F r := by
  rw [BlockCode.envExt_filt, DepthOne.place1_kronecker_one, env0F, submatrix_mul_equiv,
    ← mul_kronecker_mul, H.place1_filt_mul_env0 r e₀ b hb, Matrix.one_mul]

section Rect

variable [DecidableEq M] (Bd : Finset (Fin (n + 2)))

omit [DecidableEq M] in
/-- The locations of the rectangle of `j` act on blocks of `j`. -/
theorem fb_rectList_subset (j : Fin (n + 2)) : ∀ x ∈ rectList H.e Λ Bd j, H.fb x ⊆ Λ.blk j := by
  intro x hx
  simp only [rectList, movedList, gadList, keptList, List.mem_append, List.mem_filter,
    decide_eq_true_eq, List.mem_finRange, true_and] at hx
  rcases hx with (⟨_, k, hk, rfl⟩ | hg) | ⟨k, hk, rfl, _⟩
  · rw [H.fb_ec x k hk, Finset.singleton_subset_iff]
    exact Λ.lblk_cons k
  · exact H.fb_gad x j hg
  · rw [H.fb_ec x k hk, Finset.singleton_subset_iff]
    exact Λ.lblk_prod k

omit [DecidableEq M] in
/-- The paths through the rectangle of `j` act on the systems of the blocks of `j`. -/
theorem isBlockLocal_pOp_rect (j : Fin (n + 2)) (m : M')
    (p : r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    IsBlockLocal (r.toViewRealization.pOp (rectList H.e Λ Bd j) m p)
      (univ.filter fun p => (H.eb p).1 ∈ Λ.blk j) :=
  isBlockLocal_pOp_of_subset r _ (fun x hx p hp => Finset.mem_filter.2
    ⟨Finset.mem_univ _, H.fb_rectList_subset Bd j x hx (H.blk_sub x p hp)⟩) _ _

/-- **The frames of the blocks of `T` in the frames `f`**, the other blocks in the default
frame. -/
abbrev frOn (T : Finset B) (f : B → Fr) : B → Fr :=
  T.piecewise f fun _ => default

omit [Fintype B] [Fintype Fr] [DecidableEq Fr] [DecidableEq M] in
theorem frOn_of_mem {T : Finset B} (f : B → Fr) {b : B} (hb : b ∈ T) : frOn T f b = f b :=
  Finset.piecewise_eq_of_mem _ _ _ hb

omit [Fintype B] [Fintype Fr] [DecidableEq Fr] [DecidableEq M] in
theorem frOn_of_notMem {T : Finset B} (f : B → Fr) {b : B} (hb : b ∉ T) :
    frOn T f b = default :=
  Finset.piecewise_eq_of_notMem _ _ _ hb

open scoped Classical in
/-- **The memory chosen for an instrument and frames**: a memory of the compiled circuit whose
decoding selects at `j` the instrument that `d` selects, with the frames `g` on the blocks of
`j`, if there is one. -/
noncomputable def mrep (j : Fin (n + 2)) (d : M) (g : B → Fr) : M' :=
  if h : ∃ m, C.gate j (H.mdec m) = C.gate j d ∧ ∀ b ∈ Λ.blk j, H.fr m b = g b then h.choose
  else H.canon d

omit [DecidableEq M] in
theorem gate_mrep (j : Fin (n + 2)) (d : M) (g : B → Fr) :
    C.gate j (H.mdec (H.mrep j d g)) = C.gate j d := by
  classical
  unfold mrep
  split_ifs with h
  · exact h.choose_spec.1
  · rw [H.mdec_canon]

omit [DecidableEq M] in
theorem fr_mrep {j : Fin (n + 2)} {d : M} {g : B → Fr}
    (h : ∃ m, C.gate j (H.mdec m) = C.gate j d ∧ ∀ b ∈ Λ.blk j, H.fr m b = g b) :
    ∀ b ∈ Λ.blk j, H.fr (H.mrep j d g) b = g b := by
  classical
  unfold mrep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2

/-- **The Kraus operators of the decoded rectangle of `j`**, indexed by a memory of `C`, the
frames of the blocks of `j` before it, and a path through the rectangle: for the memory `d`, the
decoded paths from the memory chosen for the instrument that `d` selects at `j` and the frames,
decoded in the frames of that memory before and after the path, restricted to the blocks of
`j`, the frame registers of these blocks moved from the frames before to the frames after. -/
noncomputable def rectOp (j : Fin (n + 2)) (d : M)
    (q : M × (B → Fr) × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    Matrix ((B → Lb) × (B → (Rb × (W → Eb)) × Fr))
      ((B → Lb) × (B → (Rb × (W → Eb)) × Fr)) ℂ :=
  if q.1 = C.rep j (C.gate j d) ∧ ∀ b ∉ Λ.blk j, q.2.1 b = default then
    frK (H.dconjF e₀
        (frOn (Λ.blk j) (H.fr (r.toViewRealization.pNxt (rectList H.e Λ Bd j)
          (H.mrep j q.1 q.2.1) q.2.2)))
        (frOn (Λ.blk j) (H.fr (H.mrep j q.1 q.2.1)))
        (r.toViewRealization.pOp (rectList H.e Λ Bd j) (H.mrep j q.1 q.2.1) q.2.2))
      (frShift (Λ.blk j) q.2.1 (frOn (Λ.blk j) (H.fr (r.toViewRealization.pNxt
        (rectList H.e Λ Bd j) (H.mrep j q.1 q.2.1) q.2.2))))
  else 0

/-- **The outcome reported by a Kraus operator of the decoded rectangle of `j`**: the decoded
outcome of its gadget, read with the frames before the gadget. -/
noncomputable def rectLab (j : Fin (n + 2))
    (q : M × (B → Fr) × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) : C.O j :=
  H.dlabF j (H.fr (C'.runMem (movedList H.e Λ Bd j) (H.mrep j q.1 q.2.1)
      (CMCircuit.OPath.left C' (l₂ := gadList H.e j) (CMCircuit.OPath.left C'
        (l₂ := keptList H.e Λ Bd j) (r.toViewRealization.pOut (rectList H.e Λ Bd j)
          (H.mrep j q.1 q.2.1) q.2.2)))))
    (CMCircuit.OPath.right C' (l₁ := movedList H.e Λ Bd j)
      (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
        (r.toViewRealization.pOut (rectList H.e Λ Bd j) (H.mrep j q.1 q.2.1) q.2.2)))

/-- The decoded rectangles are trace preserving. -/
theorem rectOp_tp [Fintype M] (j : Fin (n + 2)) (d : M) :
    ∑ q, (H.rectOp r e₀ Bd j d q)ᴴ * H.rectOp r e₀ Bd j d q =
      (1 : Matrix ((B → Lb) × (B → (Rb × (W → Eb)) × Fr))
        ((B → Lb) × (B → (Rb × (W → Eb)) × Fr)) ℂ) := by
  have hq : ∀ (g : B → Fr) (p : r.toViewRealization.PIdx (rectList H.e Λ Bd j)),
      (H.rectOp r e₀ Bd j d (C.rep j (C.gate j d), g, p))ᴴ *
        H.rectOp r e₀ Bd j d (C.rep j (C.gate j d), g, p) =
      if ∀ b ∉ Λ.blk j, g b = default then
        frK (H.dconjF e₀ (frOn (Λ.blk j) (H.fr (H.mrep j (C.rep j (C.gate j d)) g)))
          (frOn (Λ.blk j) (H.fr (H.mrep j (C.rep j (C.gate j d)) g)))
          ((r.toViewRealization.pOp (rectList H.e Λ Bd j)
            (H.mrep j (C.rep j (C.gate j d)) g) p)ᴴ * r.toViewRealization.pOp
              (rectList H.e Λ Bd j) (H.mrep j (C.rep j (C.gate j d)) g) p))
          (frShift (Λ.blk j) g g)
      else 0 := by
    intro g p
    unfold rectOp
    split_ifs with h1 h2 h2
    · rw [frK_conjTranspose, frK_mul, dconjF_conjTranspose, dconjF_mul,
        conjTranspose_frShift_mul_frShift]
    · exact absurd h1.2 h2
    · exact absurd ⟨rfl, h2⟩ h1
    · rw [Matrix.mul_zero]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (C.rep j (C.gate j d)) ?_ (by simp)]
  · rw [Fintype.sum_prod_type]
    simp only [hq]
    have hs : ∀ g : B → Fr, (∑ p : r.toViewRealization.PIdx (rectList H.e Λ Bd j),
        if ∀ b ∉ Λ.blk j, g b = default then
        frK (H.dconjF e₀ (frOn (Λ.blk j) (H.fr (H.mrep j (C.rep j (C.gate j d)) g)))
          (frOn (Λ.blk j) (H.fr (H.mrep j (C.rep j (C.gate j d)) g)))
          ((r.toViewRealization.pOp (rectList H.e Λ Bd j)
            (H.mrep j (C.rep j (C.gate j d)) g) p)ᴴ * r.toViewRealization.pOp
              (rectList H.e Λ Bd j) (H.mrep j (C.rep j (C.gate j d)) g) p))
          (frShift (Λ.blk j) g g)
        else 0) = frK 1 (if ∀ b ∉ Λ.blk j, g b = default then frShift (Λ.blk j) g g else 0) := by
      intro g
      split_ifs
      · rw [← frK_sum_left, ← dconjF_sum, sum_pOp_conjTranspose_mul_pOp, dconjF_one]
      · rw [Finset.sum_const_zero, frK_zero_right]
    simp only [hs]
    rw [← frK_sum_right, sum_frShift_self, frK_one]
  · intro q _ hq'
    refine Finset.sum_eq_zero fun x _ => ?_
    unfold rectOp
    rw [ite_eq_right_iff.mpr fun h => absurd h.1 hq', Matrix.mul_zero]

/-- The decoded rectangle of `j` acts on the blocks of `j` and their syndrome registers. -/
theorem rectOp_local (j : Fin (n + 2)) (d : M)
    (q : M × (B → Fr) × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    IsBlockLocal (H.rectOp r e₀ Bd j d q) (Λ.blk j) := by
  unfold rectOp
  split_ifs
  · exact isBlockLocal_frK (H.isBlockLocal_dconjF e₀ (fun b hb => frOn_of_notMem _ hb)
      (fun b hb => frOn_of_notMem _ hb) (H.isBlockLocal_pOp_rect r Bd j _ _))
      (isSupportedOn_frShift _ _ _)
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

/-- **The decoded rectangles of a realization of a compiled level** for the truncation `Bd`
(Gottesman, Definitions 14.2, 14.3 and Lemma 14.5 in decoded coordinates, with the frames of
Section 12.5.2 in the syndrome registers). -/
noncomputable def decRect [Fintype M] : C.DecRect Λ.blk ((Rb × (W → Eb)) × Fr) where
  P j := M × (B → Fr) × r.toViewRealization.PIdx (rectList H.e Λ Bd j)
  op := H.rectOp r e₀ Bd
  lab := H.rectLab r Bd
  tp := H.rectOp_tp r e₀ Bd
  congr j m m' h := by
    funext q
    unfold rectOp
    rw [h]
  loc_local := H.rectOp_local r e₀ Bd

end Rect

end SegLevel

end Level

end HilbertMB
