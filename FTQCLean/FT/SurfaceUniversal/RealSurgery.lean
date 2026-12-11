/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CodeGrowthStep
import FTQCLean.FT.SurfaceRegisterCNOT
import FTQCLean.FT.SurfaceUniversal.RealRegister

/-!
# The lattice-surgery measurements as gadgets

The noisy merge-and-split of two patches of the library (`mergeSplitStep` along the smooth
boundaries, `roughMergeSplitStep` along the rough ones, with minimum-weight decoders) is put on
an explicit sample space: the faulty slots are those of the two decoding problems of the merge,
and the records are enumerated by a `MergeRecords`. `MergeRecords.exists_isComplete` states
that the records can be enumerated so that, for every set of faulty slots, the operators of the
step are complete up to a constant factor; with such an enumeration the step is a
`PatchGadget`, and on the register of patches it gives the gadgets of the four measurements of
a lattice-surgery program: `Z_x Z_y` and `X_x X_y` on two logical qubits, and `Z_x`, `X_x` by a
merge with the spare patch in `|0̄⟩`, respectively in `|+̄⟩`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.3 and 17.3.4 (Protocol 17.7).
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector _root_.PatchRegister

/-- **An enumeration of the records of a merge-and-split at distance `d`**: the syndrome tape
of the merged rounds, the `X` checks of the rounds, the readout of the seam, and the final
perfect syndromes, as functions of a record. -/
structure MergeRecords (d : ℕ) where
  /-- The records. -/
  Rec : Type
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The tape of the merged `Z` checks. -/
  o : Rec → Tape (d - 1) (d - 1)
  /-- The outcomes of the `X` checks of the rounds. -/
  xo : Rec → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2
  /-- The readout of the seam at the split. -/
  t : Rec → Fin (d - 1) → F2
  /-- The word of the final `Z` syndrome. -/
  w : Rec → Early.OldWord (d - 1)
  /-- The final `X` syndrome. -/
  wx : Rec → SurfaceMergeXCheck (d - 1) → F2

attribute [instance] MergeRecords.fintypeRec MergeRecords.decEqRec

/-- The fault slots of a merge-and-split at distance `d`: those of its `X` history and those of
its `Z` history. -/
abbrev MergeSlot (d : ℕ) : Type := Slot (d - 1) (d - 1) ⊕ SplitSlot (d - 1) (d - 1)

/-- The outcomes of the merged `X` checks are finitely many. -/
@[instance_reducible] def fintypeXOutcome (m : ℕ) : Fintype (SurfaceMergeXCheck m → F2) :=
  inferInstance

attribute [local instance] fintypeXOutcome

section Completeness

open ZFrame

variable {m T : ℕ}


/-- The squared norm of `M v` as the pairing of `v` with `Mᴴ M v`. -/
theorem ofReal_vecNormSq_mulVec {V W : Type} [Fintype V] [Fintype W] (M : Matrix V W ℂ)
    (w : W → ℂ) : ((vecNormSq (M *ᵥ w) : ℝ) : ℂ) = star w ⬝ᵥ ((Mᴴ * M) *ᵥ w) := by
  rw [vecNormSq_eq_dotProduct, star_mulVec, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec]

/-- **A complete family of operators preserves the total squared norm**: if
`∑ a, (A a)ᴴ A a = 1`, then `∑ a, ‖A a B v‖² = ‖B v‖²`. -/
theorem sum_vecNormSq_mul_mulVec {α U V W : Type} [Fintype α] [Fintype U] [Fintype V]
    [DecidableEq V] [Fintype W] (A : α → Matrix U V ℂ) (h : ∑ a, (A a)ᴴ * A a = 1)
    (B : Matrix V W ℂ) (v : W → ℂ) :
    ∑ a, vecNormSq ((A a * B) *ᵥ v) = vecNormSq (B *ᵥ v) := by
  have e : ∀ a, vecNormSq ((A a * B) *ᵥ v) = vecNormSq (A a *ᵥ (B *ᵥ v)) := fun a => by
    rw [Matrix.mulVec_mulVec]
  simp only [e]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [ofReal_vecNormSq_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, h, Matrix.one_mulVec]
  exact (vecNormSq_eq_dotProduct _).symm.trans (ofReal_vecNormSq_mulVec B v)

/-- An isometry preserves the squared norm. -/
theorem vecNormSq_mulVec_of_conjTranspose_mul_self {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq W] (M : Matrix V W ℂ) (h : Mᴴ * M = 1) (w : W → ℂ) :
    vecNormSq (M *ᵥ w) = vecNormSq w := by
  apply Complex.ofReal_injective
  rw [ofReal_vecNormSq_mulVec, h, Matrix.one_mulVec, vecNormSq_eq_dotProduct]

/-- A complete family followed by complete families depending on its outcome is complete. -/
theorem sum_conjTranspose_mul_prod {α β U V W : Type} [Fintype α] [Fintype β] [Fintype V]
    [DecidableEq V] [DecidableEq W] [Fintype U]
    (A : α → Matrix V W ℂ) (B : α → β → Matrix U V ℂ)
    (hA : ∑ a, (A a)ᴴ * A a = 1) (hB : ∀ a, ∑ b, (B a b)ᴴ * B a b = 1) :
    ∑ p : α × β, (B p.1 p.2 * A p.1)ᴴ * (B p.1 p.2 * A p.1) = 1 := by
  have e : ∀ a b, (B a b * A a)ᴴ * (B a b * A a) = (A a)ᴴ * ((B a b)ᴴ * B a b) * A a := by
    intro a b
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  calc ∑ a, ∑ b, (B a b * A a)ᴴ * (B a b * A a)
      = ∑ a, (A a)ᴴ * (∑ b, (B a b)ᴴ * B a b) * A a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun b _ => e a b
    _ = 1 := by simp only [hB, Matrix.mul_one, hA]

/-- Isometries applied after a complete family keep it complete. -/
theorem sum_conjTranspose_mul_unitary_left {α U V W : Type} [Fintype α] [Fintype V]
    [DecidableEq V] [DecidableEq W] [Fintype U]
    (A : α → Matrix V W ℂ) (hA : ∑ a, (A a)ᴴ * A a = 1) (M : α → Matrix U V ℂ)
    (hM : ∀ a, (M a)ᴴ * M a = 1) : ∑ a, (M a * A a)ᴴ * (M a * A a) = 1 := by
  have e : ∀ a, (M a * A a)ᴴ * (M a * A a) = (A a)ᴴ * A a := fun a => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M a)ᴴ, hM, Matrix.one_mul]
  simp only [e, hA]

/-- An isometry applied before a complete family keeps it complete. -/
theorem sum_conjTranspose_mul_unitary_right {α U V W : Type} [Fintype α] [Fintype V]
    [DecidableEq V] [DecidableEq W] [Fintype U]
    (A : α → Matrix U V ℂ) (hA : ∑ a, (A a)ᴴ * A a = 1) (M : Matrix V W ℂ)
    (hM : Mᴴ * M = 1) : ∑ a, (A a * M)ᴴ * (A a * M) = 1 := by
  have e : ∀ a, (A a * M)ᴴ * (A a * M) = Mᴴ * ((A a)ᴴ * A a) * M := fun a => by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [e]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA, Matrix.mul_one, hM]

/-- The diagonal projectors onto the level sets of a function form a complete family. -/
theorem sum_conjTranspose_mul_diagonal {β V : Type} [Fintype β] [DecidableEq β] [Fintype V]
    [DecidableEq V] (f : V → β) :
    ∑ b, (diagonal fun x => if f x = b then (1 : ℂ) else 0)ᴴ *
      diagonal (fun x => if f x = b then (1 : ℂ) else 0) = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

/-- An `X`-type Pauli operator is Hermitian. -/
theorem conjTranspose_shift {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → F2) :
    (Persistent.shift u)ᴴ = Persistent.shift u := by
  ext x y
  have h : y = x + u ↔ x = y + u := ⟨fun h => by rw [h, add_assoc, F2.vec_add_self, add_zero],
    fun h => by rw [h, add_assoc, F2.vec_add_self, add_zero]⟩
  simp [Pauli.toMatrix_apply, h]

/-- The projectors of the measurement of commuting `X` checks are Hermitian. -/
theorem conjTranspose_xMeas {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι F2) (r : κ → F2) : (xMeas H r)ᴴ = xMeas H r := by
  simp [xMeas, conjTranspose_sum, conjTranspose_shift, Toric.Extraction.bitSign]

/-- The measurement of commuting `X` checks, with its outcomes translated by `c`, is
complete. -/
theorem sum_xMeas_conjTranspose_mul {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι F2) (c : κ → F2) :
    ∑ r, (xMeas H (r + c))ᴴ * xMeas H (r + c) = 1 := by
  refine (Equiv.sum_comp (Equiv.addRight c) (fun r => (xMeas H r)ᴴ * xMeas H r)).trans ?_
  simp only [conjTranspose_xMeas, CodeGrowth.xMeas_mul_xMeas, ite_true]
  exact sum_xMeas H

/-- The squared modulus of the amplitude `2^{-m/2}` of `|+⟩^{⊗ m}`. -/
theorem plusAmp_norm (m : ℕ) : star (plusAmp ^ m) * plusAmp ^ m = ((2 : ℂ)⁻¹) ^ m := by
  simp only [plusAmp, map_pow, map_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow,
    ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

/-- Attaching the bridge qubits in `|+⟩` is an isometry. -/
theorem attach_isometry (m : ℕ) : (Seam.attach m)ᴴ * Seam.attach m = 1 := by
  ext x x'
  rw [Matrix.mul_apply, ← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp,
    Fintype.sum_prod_type]
  have hs : ∀ (p : Patches m → F2) (b : Fin m → F2),
      (Equiv.sumArrowEquivProdArrow _ _ F2).symm (p, b) ∘ Sum.inl = p := fun _ _ => rfl
  rw [Finset.sum_eq_single x (fun p _ hp => Finset.sum_eq_zero fun b _ => by
    simp [Seam.attach, hs, hp]) (by simp)]
  simp only [Seam.attach, hs, conjTranspose_apply, ite_true]
  by_cases hx : x = x'
  · subst hx
    simp only [Matrix.one_apply_eq, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [plusAmp_norm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  · simp [hx]

/-- A scan of inherited `Z` checks is the diagonal projector onto the reported values. -/
theorem scanRows_eq_diagonal {m : ℕ} (js : List (OldZ m)) (w : Early.OldWord m) :
    Early.scanRows js w = diagonal fun x =>
      if ∀ j ∈ js, (surfaceMergeHZ m).row (.inl j) ⬝ᵥ x = w j then 1 else 0 := by
  induction js with
  | nil => simp [Early.scanRows]
  | cons j js ih =>
    have step : Early.scanRows (j :: js) w = Early.scanRows js w * Early.rowBranch j (w j) := by
      simp [Early.scanRows]
    rw [step, ih, Early.rowBranch_eq, Bulk.read_eq, zproj, diagonal_mul_diagonal]
    congr 1
    funext x
    simp only [List.forall_mem_cons]
    split_ifs <;> simp_all

/-- A scan of all merged `Z` checks is the diagonal projector onto the reported syndrome. -/
theorem observe_eq_diagonal {m : ℕ} (z : Rec m) :
    observe z = diagonal fun x => if surfaceMergeHZ m *ᵥ x = z then 1 else 0 := by
  rw [observe, scanRows_eq_diagonal, Noise.reread_eq, diagonal_mul_diagonal]
  congr 1
  funext x
  have h : surfaceMergeHZ m *ᵥ x = z ↔ (∀ j ∈ (univ : Finset (OldZ m)).toList,
      (surfaceMergeHZ m).row (.inl j) ⬝ᵥ x = (z ∘ Sum.inl) j) ∧ syndrome x = z ∘ Sum.inr := by
    constructor
    · rintro rfl
      exact ⟨fun j _ => rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext k
      rcases k with k | k
      · exact h1 k (by simp)
      · exact congrFun h2 k
  simp only [h, ite_zero_mul_ite_zero, mul_one]

open Toric.Extraction (bitSign) in
/-- The entries of the destructive `X` readout of the bridge. -/
theorem bridgeRead_apply {m : ℕ} (t : Fin m → F2) (x : Patches m → F2) (y : Data m → F2) :
    Noise.bridgeRead t x y =
      if x = y ∘ Sum.inl then plusAmp ^ m * bitSign (t ⬝ᵥ (y ∘ Sum.inr)) else 0 :=
  Split.readOp_apply _ x y

open Toric.Extraction (bitSign sign_add) in
/-- The destructive `X` readout of the bridge is complete. -/
theorem sum_bridgeRead (m : ℕ) :
    ∑ t : Fin m → F2, (Noise.bridgeRead t)ᴴ * Noise.bridgeRead t = 1 := by
  ext y y'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply]
  have hx : ∀ t : Fin m → F2, ∑ x, star (Noise.bridgeRead t x y) * Noise.bridgeRead t x y' =
      if y ∘ Sum.inl = y' ∘ Sum.inl then star (plusAmp ^ m) * plusAmp ^ m *
        bitSign ((y ∘ Sum.inr + y' ∘ Sum.inr) ⬝ᵥ t) else 0 := by
    intro t
    rw [Finset.sum_eq_single (y ∘ Sum.inl) (fun x _ hx => by simp [bridgeRead_apply, hx])
      (by simp)]
    simp only [bridgeRead_apply, ite_true]
    split_ifs
    · rw [add_dotProduct, sign_add, dotProduct_comm, dotProduct_comm (y' ∘ Sum.inr)]
      simp only [star_mul', bitSign, star_pow, star_neg, star_one]
      ring
    · simp
  simp only [hx]
  by_cases hl : y ∘ Sum.inl = y' ∘ Sum.inl
  · simp only [hl, ite_true]
    rw [← Finset.mul_sum, ZFrame.sum_bitSign_dot, plusAmp_norm]
    by_cases hr : y ∘ Sum.inr = y' ∘ Sum.inr
    · have hy : y = y' := by
        funext k
        rcases k with k | k
        · exact congrFun hl k
        · exact congrFun hr k
      subst hy
      simp [Fintype.card_fin, F2.vec_add_self]
    · have hy : y ≠ y' := fun h => hr (h ▸ rfl)
      have hne : y ∘ Sum.inr + y' ∘ Sum.inr ≠ 0 := fun h =>
        hr (by rwa [← sub_eq_zero, sub_eq_add_neg, ZModModule.neg_eq_self])
      simp [hne, hy]
  · have hy : y ≠ y' := fun h => hl (h ▸ rfl)
    simp [hl, hy]

/-- A Pauli operator is unitary. -/
theorem pauli_conjTranspose_mul_self {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pauli ι) :
    (Pauli.toMatrix P)ᴴ * Pauli.toMatrix P = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp (Pauli.toMatrix_mem_unitaryGroup P)

/-- A product of isometries is an isometry. -/
theorem conjTranspose_mul_self_mul {U V W : Type} [Fintype U] [Fintype V] [DecidableEq V]
    [DecidableEq W] {M : Matrix U V ℂ} {A : Matrix V W ℂ} (hM : Mᴴ * M = 1)
    (hA : Aᴴ * A = 1) : (M * A)ᴴ * (M * A) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul, hA]

/-- Summing over all values of one coordinate of every function counts every function
`|β|` times. -/
theorem sum_sum_update {n : ℕ} {β M : Type*} [Fintype β] [AddCommMonoid M]
    (k : Fin n) (g : (Fin n → β) → M) :
    ∑ τ, ∑ a, g (Function.update τ k a) = Fintype.card β • ∑ τ, g τ := by
  have hinv : Function.Involutive fun p : (Fin n → β) × β => (Function.update p.1 k p.2, p.1 k) :=
    fun p => by simp
  rw [← Fintype.sum_prod_type']
  refine (Equiv.sum_comp (hinv.toPerm _) (fun p : (Fin n → β) × β => g p.1)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Finset.smul_sum]

/-- **One more round of a complete measurement.** If `A τ` does not depend on the coordinate
`k` of the tape `τ` and the family `B` is complete, then appending `B (τ k)` multiplies the
total squared norm over the tapes by `1 / |β|`. -/
theorem card_mul_sum_vecNormSq_update {n : ℕ} {β U V W : Type} [Fintype β]
    [Fintype U] [Fintype V] [DecidableEq V] [Fintype W] (k : Fin n)
    (A : (Fin n → β) → Matrix V W ℂ) (hA : ∀ τ a, A (Function.update τ k a) = A τ)
    (B : β → Matrix U V ℂ) (hB : ∑ b, (B b)ᴴ * B b = 1) (ψ : W → ℂ) :
    (Fintype.card β : ℝ) * ∑ τ, vecNormSq ((B (τ k) * A τ) *ᵥ ψ) =
      ∑ τ, vecNormSq (A τ *ᵥ ψ) := by
  rw [← nsmul_eq_mul, ← sum_sum_update k]
  simp only [Function.update_self, hA]
  exact Finset.sum_congr rfl fun τ _ => sum_vecNormSq_mul_mulVec B hB (A τ) ψ

/-- A scan of all merged `Z` checks, with its outcomes translated, is complete. -/
theorem sum_observe_conjTranspose_mul {m : ℕ} (e : Rec m) :
    ∑ z, (observe (z + e))ᴴ * observe (z + e) = 1 := by
  refine (Equiv.sum_comp (Equiv.addRight e) (fun z => (observe z)ᴴ * observe z)).trans ?_
  simp only [observe_eq_diagonal]
  exact sum_conjTranspose_mul_diagonal _

/-- One round of the merge, a scan of the `Z` checks then a measurement of the `X` checks,
is complete. -/
theorem sum_round_conjTranspose_mul {m : ℕ} (e : Rec m) (c : SurfaceMergeXCheck m → F2) :
    ∑ a : Rec m × (SurfaceMergeXCheck m → F2),
      (xMeas (surfaceMergeHX m) (a.2 + c) * observe (a.1 + e))ᴴ *
        (xMeas (surfaceMergeHX m) (a.2 + c) * observe (a.1 + e)) = 1 :=
  sum_conjTranspose_mul_prod (fun a => observe (a + e)) (fun _ b => xMeas _ (b + c))
    (sum_observe_conjTranspose_mul e) fun _ => sum_xMeas_conjTranspose_mul _ c


/-- The state through round `i` depends only on the records of the rounds up to `i`. -/
theorem throughZ_congr (h : History m T) (z : SplitSlot m T → F2) {o o' : Tape m T}
    {xo xo' : Fin (T + 1) → SurfaceMergeXCheck m → F2} (i : Fin (T + 1))
    (hag : ∀ l ≤ i, o l = o' l ∧ xo l = xo' l) : throughZ h z o xo i = throughZ h z o' xo' i := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨h1, h2⟩ := hag 0 le_rfl
    simp only [throughZ, Fin.induction_zero, h1, h2]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := hag j.succ le_rfl
    have := ih fun l hl => hag l (hl.trans (Fin.castSucc_le_succ j))
    simp only [throughZ, Fin.induction_succ] at this ⊢
    rw [h1, h2, this]

/-- **The rounds of the merge are complete**: over all tapes of records, the state through
round `i` has total squared norm `N^(T - i)` times the input one, `N` the number of records of
one round. -/
theorem sum_vecNormSq_throughZ (h : History m T) (z : SplitSlot m T → F2) (i : Fin (T + 1))
    (ψ : Early.Word m → ℂ) :
    ∑ τ : Fin (T + 1) → Rec m × (SurfaceMergeXCheck m → F2),
      vecNormSq (throughZ h z (fun j => (τ j).1) (fun j => (τ j).2) i *ᵥ ψ) =
        (Fintype.card (Rec m × (SurfaceMergeXCheck m → F2)) : ℝ) ^ (T - i.val) *
          vecNormSq ψ := by
  set N := Fintype.card (Rec m × (SurfaceMergeXCheck m → F2))
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  induction i using Fin.induction with
  | zero =>
    set W := zph (FrameDem.data z 0) * (Persistent.shift (h.data 0) * Seam.attach m)
    have hW : Wᴴ * W = 1 := conjTranspose_mul_self_mul (pauli_conjTranspose_mul_self _)
      (conjTranspose_mul_self_mul (pauli_conjTranspose_mul_self _) (attach_isometry m))
    have key := card_mul_sum_vecNormSq_update (0 : Fin (T + 1)) (fun _ => W) (fun _ _ => rfl)
      _ (sum_round_conjTranspose_mul (h.flip 0) (FrameDem.flip z 0)) ψ
    simp only [vecNormSq_mulVec_of_conjTranspose_mul_self W hW, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at key
    have e : ∀ τ : Fin (T + 1) → Rec m × (SurfaceMergeXCheck m → F2),
        throughZ h z (fun j => (τ j).1) (fun j => (τ j).2) 0 =
          (xMeas (surfaceMergeHX m) ((τ 0).2 + FrameDem.flip z 0) *
            observe ((τ 0).1 + h.flip 0)) * W := fun τ => by
      simp only [throughZ, Fin.induction_zero, W, Matrix.mul_assoc]
    simp only [e, Fin.val_zero, Nat.sub_zero]
    refine mul_left_cancel₀ hN.ne' (key.trans ?_)
    rw [pow_succ', mul_assoc]
  | succ j ih =>
    set M := zph (FrameDem.data z j.succ.castSucc) * Persistent.shift (h.data j.succ)
    have hM : Mᴴ * M = 1 := conjTranspose_mul_self_mul (pauli_conjTranspose_mul_self _)
      (pauli_conjTranspose_mul_self _)
    have key := card_mul_sum_vecNormSq_update j.succ
      (fun τ : Fin (T + 1) → Rec m × (SurfaceMergeXCheck m → F2) =>
        throughZ h z (fun j => (τ j).1) (fun j => (τ j).2) j.castSucc)
      (fun τ a => throughZ_congr h z _ fun l hl => by
        have hne : l ≠ j.succ := ne_of_lt (lt_of_le_of_lt hl Fin.castSucc_lt_succ)
        simp [Function.update_of_ne hne])
      _ (sum_conjTranspose_mul_unitary_right _
        (sum_round_conjTranspose_mul (h.flip j.succ) (FrameDem.flip z j.succ)) M hM) ψ
    have e : ∀ τ : Fin (T + 1) → Rec m × (SurfaceMergeXCheck m → F2),
        throughZ h z (fun j => (τ j).1) (fun j => (τ j).2) j.succ =
          ((xMeas (surfaceMergeHX m) ((τ j.succ).2 + FrameDem.flip z j.succ) *
            observe ((τ j.succ).1 + h.flip j.succ)) * M) *
              throughZ h z (fun j => (τ j).1) (fun j => (τ j).2) j.castSucc := fun τ => by
      simp only [throughZ, Fin.induction_succ, M, Matrix.mul_assoc]
    simp only [e]
    rw [ih, Fin.val_castSucc] at key
    refine mul_left_cancel₀ hN.ne' (key.trans ?_)
    have hj : T - j.val = T - j.succ.val + 1 := by
      have := j.succ.isLt
      simp only [Fin.val_succ] at this ⊢
      omega
    rw [hj, pow_succ', mul_assoc]

/-- **The noisy merge-and-split is a complete instrument** on the records of its rounds,
the readout of the seam and the final `Z` and `X` syndromes, for every fault history. -/
theorem sum_vecNormSq_mergeSplit (dec : Decoder (outProblem m m))
    (decZ : Decoder (splitProblem m m)) (h : History m m) (z : SplitSlot m m → F2)
    (ψ : Early.Word m → ℂ) :
    ∑ r : (Fin (m + 1) → Rec m × (SurfaceMergeXCheck m → F2)) × (Fin m → F2) ×
        Early.OldWord m × (SurfaceMergeXCheck m → F2),
      vecNormSq ((zFrameKraus decZ (fun j => (r.1 j).2) r.2.2.2 *
        (frameKraus dec (fun j => (r.1 j).1) r.2.2.1 *
          finishedZ h z (fun j => (r.1 j).1) (fun j => (r.1 j).2) r.2.1)) *ᵥ ψ) =
        vecNormSq ψ := by
  have hS : ∑ wx, (xSynProj (m := m) wx)ᴴ * xSynProj wx = 1 := by
    have := sum_xMeas_conjTranspose_mul (mergePatchHX m) 0
    simp only [add_zero] at this
    exact this
  have hX : ∀ xo : Fin (m + 1) → SurfaceMergeXCheck m → F2,
      ∑ wx, (zFrameKraus decZ xo wx)ᴴ * zFrameKraus decZ xo wx = 1 := fun xo =>
    sum_conjTranspose_mul_unitary_left (fun wx => xSynProj wx) hS
      (fun wx => zph (zCorrection decZ xo wx)) fun _ => pauli_conjTranspose_mul_self _
  have hW : ∀ o : Tape m m, ∑ w, (frameKraus dec o w)ᴴ * frameKraus dec o w = 1 := fun o =>
    sum_conjTranspose_mul_unitary_left _ (sum_conjTranspose_mul_diagonal Early.oldWord) _
      fun _ => pauli_conjTranspose_mul_self _
  have hT : ∑ t : Fin m → F2, (Persistent.shift h.terminal *
      (Pauli.toMatrix (Split.frame t) * Noise.bridgeRead t))ᴴ *
        (Persistent.shift h.terminal * (Pauli.toMatrix (Split.frame t) * Noise.bridgeRead t)) =
      1 :=
    sum_conjTranspose_mul_unitary_left _ (sum_conjTranspose_mul_unitary_left _
      (sum_bridgeRead m) _ fun _ => pauli_conjTranspose_mul_self _) _
      fun _ => pauli_conjTranspose_mul_self _
  simp only [Fintype.sum_prod_type]
  simp only [sum_vecNormSq_mul_mulVec _ (hX _), sum_vecNormSq_mul_mulVec _ (hW _)]
  have e : ∀ (o : Tape m m) xo t, finishedZ h z o xo t =
      (Persistent.shift h.terminal * (Pauli.toMatrix (Split.frame t) * Noise.bridgeRead t)) *
        (zph (FrameDem.data z (Fin.last (m + 1))) * throughZ h z o xo (Fin.last m)) := by
    intro o xo t
    simp only [finishedZ, Matrix.mul_assoc]
  simp only [e, sum_vecNormSq_mul_mulVec _ hT]
  simp only [← Matrix.mulVec_mulVec,
    vecNormSq_mulVec_of_conjTranspose_mul_self _ (pauli_conjTranspose_mul_self _)]
  rw [sum_vecNormSq_throughZ, Fin.val_last, Nat.sub_self, pow_zero, one_mul]

/-- The Hadamard transform of all qubits is Hermitian. -/
theorem conjTranspose_hadamardAll {ι : Type} [Fintype ι] :
    (HierarchyTeleportation.hadamardAll : Matrix (ι → F2) (ι → F2) ℂ)ᴴ =
      HierarchyTeleportation.hadamardAll := by
  ext x y
  simp [conjTranspose_apply, CodeDeformation.hadamardAll_apply, CodeDeformation.sgn,
    dotProduct_comm]

/-- The dual operator of two patches preserves the squared norm. -/
theorem vecNormSq_dual_mulVec (v : Early.Word m → ℂ) :
    vecNormSq (SurfaceDual.dual m *ᵥ v) = vecNormSq v := by
  have hH : (HierarchyTeleportation.hadamardAll : Matrix (Early.Word m) (Early.Word m) ℂ)ᴴ *
      HierarchyTeleportation.hadamardAll = 1 := by
    rw [conjTranspose_hadamardAll, CodeDeformation.hadamardAll_mul_self]
  have hinv : Function.Involutive fun x : Early.Word m => x ∘ SurfaceDual.trP m := fun x => by
    funext q
    simp [SurfaceDual.trP_involutive m q]
  rw [SurfaceDual.dual, SurfaceDual.hperm, ← Matrix.mulVec_mulVec,
    vecNormSq_mulVec_of_conjTranspose_mul_self _ hH, SurfaceDual.wordPerm_mulVec]
  exact Equiv.sum_comp (hinv.toPerm _) fun x => Complex.normSq (v x)

end Completeness

namespace MergeRecords

variable {d : ℕ} (R : MergeRecords d)

open scoped Classical in
/-- **The merge-and-split of the library on the explicit sample space** of fault sets and
records: smooth (`rough = false`, measuring `Z̄ Z̄`) or rough (`rough = true`, measuring
`X̄ X̄`), with minimum-weight decoders; the faults of the two histories are the two parts of
the fault set. -/
noncomputable def step (rough : Bool) (alg : Selection) :
    Step (Finset (MergeSlot d) × R.Rec) (Early.Word (d - 1)) (incoming (d - 1)).codeSpace :=
  if rough then
    roughMergeSplitStep alg (outProblem _ _).minWeightDecoder
      (splitProblem _ _).minWeightDecoder (splitProblem_minWeight_consistent _ _)
      (fun θ => θ.1.preimage Sum.inl Sum.inl_injective.injOn)
      (fun θ => θ.1.preimage Sum.inr Sum.inr_injective.injOn)
      (fun θ => R.o θ.2) (fun θ => R.xo θ.2) (fun θ => R.t θ.2) (fun θ => R.w θ.2)
      (fun θ => R.wx θ.2)
  else
    mergeSplitStep alg (outProblem _ _).minWeightDecoder
      (splitProblem _ _).minWeightDecoder (splitProblem_minWeight_consistent _ _)
      (fun θ => θ.1.preimage Sum.inl Sum.inl_injective.injOn)
      (fun θ => θ.1.preimage Sum.inr Sum.inr_injective.injOn)
      (fun θ => R.o θ.2) (fun θ => R.xo θ.2) (fun θ => R.t θ.2) (fun θ => R.w θ.2)
      (fun θ => R.wx θ.2)

/-- The enumeration is complete with mass `mass`: for every set of faulty slots the operators
of the merge-and-split over the records, smooth or rough, have total mass `mass`. -/
def IsComplete (mass : ℝ) : Prop :=
  ∀ (rough : Bool) (alg : Selection) (F : Finset (MergeSlot d)) (ψ : Early.Word (d - 1) → ℂ),
    ∑ r, vecNormSq ((R.step rough alg).op (F, r) *ᵥ ψ) = mass * vecNormSq ψ

/-- **The merge-and-split is a complete instrument**: its records can be enumerated so that,
for every set of faulty slots, its operators are complete up to a positive constant. -/
theorem exists_isComplete (d : ℕ) :
    ∃ (R : MergeRecords d) (mass : ℝ), 0 < mass ∧ R.IsComplete mass := by
  refine ⟨{ Rec := (Fin (d - 1 + 1) → Time.Rec (d - 1) × (SurfaceMergeXCheck (d - 1) → F2)) ×
              (Fin (d - 1) → F2) × Early.OldWord (d - 1) × (SurfaceMergeXCheck (d - 1) → F2)
            o := fun r j => (r.1 j).1
            xo := fun r j => (r.1 j).2
            t := fun r => r.2.1
            w := fun r => r.2.2.1
            wx := fun r => r.2.2.2
            decEqRec := Classical.decEq _ }, 1, one_pos, fun rough alg F ψ => ?_⟩
  rw [one_mul]
  have key := fun φ => sum_vecNormSq_mergeSplit (outProblem (d - 1) (d - 1)).minWeightDecoder
    (splitProblem (d - 1) (d - 1)).minWeightDecoder
    (Detector.history (F2.indicator (F.preimage Sum.inl Sum.inl_injective.injOn)))
    (F2.indicator (F.preimage Sum.inr Sum.inr_injective.injOn)) φ
  cases rough
  · exact key ψ
  · refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) ((key _).trans (vecNormSq_dual_mulVec ψ))
    change vecNormSq ((SurfaceDual.dual _ * _ * SurfaceDual.dual _) *ᵥ ψ) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecNormSq_dual_mulVec]
    rfl

/-- The merge-and-split has no requirement. -/
theorem needs_step (rough : Bool) (alg : Selection) (θ : Finset (MergeSlot d) × R.Rec) :
    (R.step rough alg).needs θ := by
  unfold step
  cases rough <;> trivial

/-- **The failure of the merge-and-split is witnessed** by sets of its faulty slots, with the
uniform bound at distance `d`. -/
theorem witnessed_step (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c p : ℝ} (hc : 36 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (rough : Bool) (alg : Selection) :
    Witnessed (fun θ : Finset (MergeSlot d) × R.Rec => θ.1) (fun _ => p) Finset.univ
      (R.step rough alg).fails (uniformBound c Δ p d) := by
  classical
  have hX := (DistProblem.isMinWeight_minWeightDecoder (outProblem (d - 1) (d - 1)))
    |>.isClusterHalving
  have hZ := (DistProblem.isMinWeight_minWeightDecoder (splitProblem (d - 1) (d - 1)))
    |>.isClusterHalving
  have hl : ∀ θ : Finset (MergeSlot d) × R.Rec,
      (θ.1.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl ⊆ θ.1 :=
    fun θ x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_preimage.mp ha
  have hr' : ∀ θ : Finset (MergeSlot d) × R.Rec,
      (θ.1.preimage Sum.inr Sum.inr_injective.injOn).map Function.Embedding.inr ⊆ θ.1 :=
    fun θ x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_preimage.mp ha
  unfold step
  cases rough
  · exact (witnessed_mergeSplitStep_uniform alg hd _ hX _ hZ Function.Embedding.inl
      Function.Embedding.inr hΔ hc hp hr _ hl _ hr' _ _ _ _ _).mono (subset_univ _)
      (fun _ h => h) le_rfl
  · exact (witnessed_roughMergeSplitStep_uniform alg hd _ hX _ hZ Function.Embedding.inl
      Function.Embedding.inr hΔ hc hp hr _ hl _ hr' _ _ _ _ _).mono (subset_univ _)
      (fun _ h => h) le_rfl

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- A single-patch operator acts on a product state of the register through the factor of its
patch. -/
theorem onPatch_mulVec_prod {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] (k : Fin n)
    (B : Matrix (α → F2) (α → F2) ℂ) (f : Fin n → (α → F2) → ℂ) :
    onPatch k B *ᵥ (fun X : Reg n α => ∏ l, f l (getP l X)) =
      fun X => ∏ l, Function.update f k (B *ᵥ f k) l (getP l X) := by
  funext X
  have hc : ∀ g : Fin n → ℂ, (∀ l, l ≠ k → g l = Function.update f k (B *ᵥ f k) l (getP l X)) →
      ∏ l ∈ {k}ᶜ, g l = ∏ l ∈ {k}ᶜ, Function.update f k (B *ᵥ f k) l (getP l X) :=
    fun g hg => Finset.prod_congr rfl fun l hl => hg l (by simpa using hl)
  have h : ∀ w, ∏ l, f l (getP l (setP k X w)) =
      f k w * ∏ l ∈ {k}ᶜ, Function.update f k (B *ᵥ f k) l (getP l X) := by
    intro w
    rw [Fintype.prod_eq_mul_prod_compl k, getP_setP]
    congr 1
    exact hc _ fun l hl => by rw [getP_setP_ne hl, Function.update_of_ne hl]
  rw [onPatch_mulVec, Fintype.prod_eq_mul_prod_compl k, Function.update_self]
  simp only [h, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

omit [DecidableEq κ] in
/-- A single-patch operator with the factor of its patch as an eigenvector acts on a product
state of the register by the eigenvalue. -/
theorem onPatch_mulVec_prod_of_eq_smul {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ) (f : Fin n → (α → F2) → ℂ) (c : ℂ)
    (h : B *ᵥ f k = c • f k) :
    onPatch k B *ᵥ (fun X : Reg n α => ∏ l, f l (getP l X)) =
      c • fun X : Reg n α => ∏ l, f l (getP l X) := by
  rw [onPatch_mulVec_prod, h]
  funext X
  rw [Pi.smul_apply, smul_eq_mul, Fintype.prod_eq_mul_prod_compl k,
    Fintype.prod_eq_mul_prod_compl k, Function.update_self, Pi.smul_apply, smul_eq_mul,
    mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (by simpa using hl)]

omit [DecidableEq κ] in
/-- The state of the patch of the logical qubit `x` in the encoding of a basis state. -/
theorem patchKet_dataPatch (m : ℕ) (u : κ → F2) (x : κ) :
    patchKet m u (dataPatch x) = (surfaceLogicalBlock m).ket (u x) := by
  simp [patchKet, dataPatch]

omit [DecidableEq κ] in
/-- The state of the spare patch `|0̄⟩` in the encoding of a basis state. -/
theorem patchKet_spareZero (m : ℕ) (u : κ → F2) :
    patchKet m u spareZero = (surfaceLogicalBlock m).ket 0 := by
  simp [patchKet, spareZero]

omit [DecidableEq κ] in
/-- The state of the spare patch `|+̄⟩` in the encoding of a basis state. -/
theorem patchKet_sparePlus (m : ℕ) (u : κ → F2) :
    patchKet m u sparePlus = (surfaceLogicalBlock m).ketPlus := by
  simp [patchKet, sparePlus]

/-- Flipping the bit of the logical qubit `x` changes only the state of its patch. -/
theorem update_patchKet (m : ℕ) (u : κ → F2) (x : κ) :
    Function.update (patchKet m u) (dataPatch x) ((surfaceLogicalBlock m).ket (u x + 1)) =
      patchKet m (u + Pi.single x 1) := by
  funext l
  by_cases hl : l = dataPatch x
  · subst hl
    rw [Function.update_self, patchKet_dataPatch, Pi.add_apply, Pi.single_eq_same]
  · rw [Function.update_of_ne hl]
    induction l using Fin.addCases with
    | left q =>
      have hq : (Fintype.equivFin κ).symm q ≠ x := fun e => hl (by simp [dataPatch, ← e])
      simp [patchKet, Pi.single_eq_of_ne hq]
    | right s => simp [patchKet]

/-- The encoding of the register as a combination of the encoded basis states. -/
theorem regEnc_eq_sum (m : ℕ) (φ : (κ → F2) → ℂ) :
    regEnc m φ = ∑ u, φ u • regBasis m u := by
  funext X
  simp [regEnc, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- An operator sending every encoded basis state `u` to a multiple of the encoded basis state
`σ u` acts on encoded states through the corresponding monomial operator. -/
theorem mulVec_regEnc {m : ℕ} {M : Matrix (SurfReg (nPatch κ) m) (SurfReg (nPatch κ) m) ℂ}
    (c : (κ → F2) → ℂ) (σ : (κ → F2) ≃ (κ → F2))
    (h : ∀ u, M *ᵥ regBasis m u = c u • regBasis m (σ u)) (φ : (κ → F2) → ℂ) :
    M *ᵥ regEnc m φ = regEnc m (fun u => c (σ.symm u) * φ (σ.symm u)) := by
  rw [regEnc_eq_sum, regEnc_eq_sum, Matrix.mulVec_sum,
    ← Equiv.sum_comp σ (fun u => (c (σ.symm u) * φ (σ.symm u)) • regBasis m u)]
  simp only [Matrix.mulVec_smul, h, smul_smul, Equiv.symm_apply_apply, mul_comm]

/-- The coefficient of the outcome `s` of the measurement of a product of signs
`(-1)^a (-1)^b`: the average of `1` and `(-1)^(s + a + b)` is the indicator of `a + b = s`. -/
theorem half_sgn_mul (a b s : F2) (z : ℂ) :
    1 / 2 * (z + CodeDeformation.sgn s * ((-1) ^ a.val * ((-1) ^ b.val * z))) =
      if a + b = s then z else 0 := by
  have h1 : (1 : F2).val = 1 := rfl
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    simp [CodeDeformation.sgn, h1, show (1 : F2) + 1 = 0 from rfl] <;> ring

/-- The `Z` parity of two qubits `x`, `y` in the basis state `u`. -/
theorem sum_single_add_single_mul (x y : κ) (u : κ → F2) :
    ∑ k, ((Pi.single x 1 : κ → F2) k + (Pi.single y 1 : κ → F2) k) * u k = u x + u y := by
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

omit [DecidableEq κ] in
/-- The logical `Z̄` of the patch of `x` on an encoded basis state is the sign of its bit. -/
theorem ZL_dataPatch_regBasis (m : ℕ) (x : κ) (u : κ → F2) :
    SurfaceCNOT.ZL (dataPatch x) *ᵥ regBasis m u = ((-1 : ℂ) ^ (u x).val) • regBasis m u :=
  onPatch_mulVec_prod_of_eq_smul _ _ _ _ (by
    rw [patchKet_dataPatch]
    exact (surfaceLogicalBlock m).logZ_mulVec_ket _)

omit [DecidableEq κ] in
/-- The logical `Z̄` of the spare patch fixes the encoded basis states. -/
theorem ZL_spareZero_regBasis (m : ℕ) (u : κ → F2) :
    SurfaceCNOT.ZL spareZero *ᵥ regBasis m u = (1 : ℂ) • regBasis m u :=
  onPatch_mulVec_prod_of_eq_smul _ _ _ _ (by
    rw [patchKet_spareZero, one_smul]
    exact ((surfaceLogicalBlock m).logZ_mulVec_ket 0).trans (by simp))

/-- The logical `X̄` of the patch of `x` flips its bit in an encoded basis state. -/
theorem XL_dataPatch_regBasis (m : ℕ) (x : κ) (u : κ → F2) :
    SurfaceCNOT.XL (dataPatch x) *ᵥ regBasis m u =
      (1 : ℂ) • regBasis m (Equiv.addRight (Pi.single x 1) u) := by
  rw [one_smul]
  refine (onPatch_mulVec_prod _ _ _).trans ?_
  rw [patchKet_dataPatch]
  change (fun X => ∏ l, Function.update (patchKet m u) (dataPatch x)
    (Pauli.toMatrix (surfaceLogicalBlock m).logX *ᵥ (surfaceLogicalBlock m).ket (u x)) l
      (getP l X)) = _
  rw [(surfaceLogicalBlock m).logX_mulVec_ket, update_patchKet]
  rfl

omit [DecidableEq κ] in
/-- The logical `X̄` of the spare patch fixes the encoded basis states. -/
theorem XL_sparePlus_regBasis (m : ℕ) (u : κ → F2) :
    SurfaceCNOT.XL sparePlus *ᵥ regBasis m u = (1 : ℂ) • regBasis m (Equiv.refl _ u) :=
  onPatch_mulVec_prod_of_eq_smul _ _ _ _ (by
    rw [patchKet_sparePlus, one_smul]
    exact SurfaceCNOT.XL_plusBar)

/-- The smooth merge of the patches of two logical qubits acts on encoded states as the
measurement of `Z_x Z_y` with the decoded outcome. -/
theorem act_zz (alg : Selection) (x y : κ) (hxy : x ≠ y)
    (θ : Finset (MergeSlot d) × R.Rec) (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, dataPatch y, dataPatch_ne hxy, R.step false alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mzz x y).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  change lift (dataPatch x) (dataPatch y) (Split.parityProj (d - 1) (alg.label (R.o θ.2))) *ᵥ
    regEnc (d - 1) φ = _
  rw [SurfaceCNOT.lift_parityProj_mulVec (dataPatch_ne hxy) _ (regEnc_mem _ φ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_regEnc _ (Equiv.refl _) (ZL_dataPatch_regBasis (d - 1) y),
    mulVec_regEnc _ (Equiv.refl _) (ZL_dataPatch_regBasis (d - 1) x),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, zProj_mulVec, sum_single_add_single_mul, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Equiv.refl_symm, Equiv.refl_apply, ite_mul, one_mul, zero_mul]
  exact half_sgn_mul _ _ _ _

/-- The smooth merge of the patch of a logical qubit with the spare `|0̄⟩` acts on encoded
states as the measurement of `Z_x` with the decoded outcome. -/
theorem act_z (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step false alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mz x).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  change lift (dataPatch x) spareZero (Split.parityProj (d - 1) (alg.label (R.o θ.2))) *ᵥ
    regEnc (d - 1) φ = _
  rw [SurfaceCNOT.lift_parityProj_mulVec (dataPatch_ne_spareZero x) _ (regEnc_mem _ φ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_regEnc _ (Equiv.refl _) (ZL_spareZero_regBasis (d - 1)),
    mulVec_regEnc _ (Equiv.refl _) (ZL_dataPatch_regBasis (d - 1) x),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, zProj_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Equiv.refl_symm, Equiv.refl_apply, ite_mul, one_mul, zero_mul]
  simpa [Pi.single_apply] using half_sgn_mul (u x) 0 (alg.label (R.o θ.2)) (φ u)

/-- The rough merge of the patches of two logical qubits acts on encoded states as the
measurement of `X_x X_y` with the decoded outcome. -/
theorem act_xx (alg : Selection) (x y : κ) (hxy : x ≠ y)
    (θ : Finset (MergeSlot d) × R.Rec) (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, dataPatch y, dataPatch_ne hxy, R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mxx x y).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  have hI : (R.step true alg).ideal θ =
      Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask (d - 1))) (alg.label (R.o θ.2)) :=
    roughMergeSplitStep_ideal ..
  change lift (dataPatch x) (dataPatch y) ((R.step true alg).ideal θ) *ᵥ
    regEnc (d - 1) φ = _
  rw [hI, SurfaceCNOT.lift_roughProj_mulVec (dataPatch_ne hxy) _ (regEnc_mem _ φ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_regEnc _ _ (XL_dataPatch_regBasis (d - 1) y),
    mulVec_regEnc _ _ (XL_dataPatch_regBasis (d - 1) x),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, xProj_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
  have hneg : ∀ v : κ → F2, -v = v := fun v => funext fun k => ZMod.neg_eq_self_mod_two _
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, hneg, one_div, add_assoc]
  rfl

/-- The rough merge of the patch of a logical qubit with the spare `|+̄⟩` acts on encoded
states as the measurement of `X_x` with the decoded outcome. -/
theorem act_x (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, sparePlus, dataPatch_ne_sparePlus x, R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mx x).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  have hI : (R.step true alg).ideal θ =
      Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask (d - 1))) (alg.label (R.o θ.2)) :=
    roughMergeSplitStep_ideal ..
  change lift (dataPatch x) sparePlus ((R.step true alg).ideal θ) *ᵥ regEnc (d - 1) φ = _
  rw [hI, SurfaceCNOT.lift_roughProj_mulVec (dataPatch_ne_sparePlus x) _ (regEnc_mem _ φ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_regEnc _ _ (XL_sparePlus_regBasis (d - 1)),
    mulVec_regEnc _ _ (XL_dataPatch_regBasis (d - 1) x),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, xProj_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
  have hneg : ∀ v : κ → F2, -v = v := fun v => funext fun k => ZMod.neg_eq_self_mod_two _
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Equiv.refl_symm, Equiv.refl_apply, hneg,
    one_div]
  rfl

variable {R} {mass : ℝ} (hmass : 0 < mass) (hR : R.IsComplete mass) (hd : 1 ≤ d) {Δ : ℕ}
  (hΔ : 10 ≤ Δ) {c p : ℝ} (hc : 36 ≤ c) (hp : 0 ≤ p)
  (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)

/-- **The merge-and-split of two patches `i ≠ j` of a register as a patch gadget**, for a
complete enumeration of its records: the recorded bit is the decoded outcome. -/
noncomputable def patchGadget (rough : Bool) (alg : Selection) {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) : PatchGadget n (d - 1) p (uniformBound c Δ p d) where
  Slot := MergeSlot d
  Rec := R.Rec
  decEqSlot := Classical.decEq _
  bit r := alg.label (R.o r)
  pair := ⟨i, j, hij, R.step rough alg⟩
  mass := mass
  mass_pos := hmass
  complete := hR rough alg
  bad := (R.step rough alg).fails
  sound θ h := ⟨h, R.needs_step rough alg θ⟩
  witnessed := R.witnessed_step hd hΔ hc hp hr rough alg

/-- **The gadget of the measurement of `Z_x Z_y`**, `x ≠ y`: the smooth merge-and-split of the
two patches. -/
noncomputable def mzzGadget (alg : Selection) (x y : κ) (hxy : x ≠ y) :
    Gadget (regEnc (d - 1)) (LInstr.mzz x y).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr false alg (dataPatch x) (dataPatch y)
    (dataPatch_ne hxy)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => ⟨1, fun φ => by rw [one_smul]; exact R.act_zz alg x y hxy θ φ⟩

/-- **The gadget of the measurement of `X_x X_y`**, `x ≠ y`: the rough merge-and-split of the
two patches. -/
noncomputable def mxxGadget (alg : Selection) (x y : κ) (hxy : x ≠ y) :
    Gadget (regEnc (d - 1)) (LInstr.mxx x y).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr true alg (dataPatch x) (dataPatch y)
    (dataPatch_ne hxy)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => ⟨1, fun φ => by rw [one_smul]; exact R.act_xx alg x y hxy θ φ⟩

/-- **The gadget of the measurement of `Z_x`**: the smooth merge-and-split of the patch of `x`
with the spare patch in `|0̄⟩`. -/
noncomputable def mzGadget (alg : Selection) (x : κ) :
    Gadget (regEnc (d - 1)) (LInstr.mz x).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr false alg (dataPatch x) spareZero
    (dataPatch_ne_spareZero x)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => ⟨1, fun φ => by rw [one_smul]; exact R.act_z alg x θ φ⟩

/-- **The gadget of the measurement of `X_x`**: the rough merge-and-split of the patch of `x`
with the spare patch in `|+̄⟩`. -/
noncomputable def mxGadget (alg : Selection) (x : κ) :
    Gadget (regEnc (d - 1)) (LInstr.mx x).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr true alg (dataPatch x) sparePlus
    (dataPatch_ne_sparePlus x)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => ⟨1, fun φ => by rw [one_smul]; exact R.act_x alg x θ φ⟩

end MergeRecords

end SurfaceComputation
