/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceBellCircuit

/-!
# Encoded teleportation with a physical output

The two destructive words reveal the two syndromes. We compare
each fine branch with the joint syndrome projector as a matrix,
then account for the Pauli byproduct and both correction masks.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## The resource kernel of a destructive read

An arbitrary pair of input kets induces a matrix on the data. The two
observed words occur only as a Pauli on its right.
-/

section Kernel

variable {I : Type} [Fintype I] [DecidableEq I]

theorem perm_left {A : Type} {p : Triple I → Triple I} (hp : Function.Involutive p)
    (M : Matrix (Triple I) A ℂ) (y : Triple I) (x : A) :
    (perm p * M) y x = M (p y) x := by
  have h (i : Triple I) : y = p i ↔ i = p y := by
    constructor <;> rintro rfl <;> rw [hp]
  simp [Matrix.mul_apply, perm, signed, bitSign, h, ite_mul]

noncomputable def kernel (u v : (I → F2) → ℂ) : Op I :=
  Matrix.of fun b a => u a * v (b + a)

theorem clean_kernel (u v : (I → F2) → ℂ) (r : Mask I) :
    Scales (clean u v r) (kernel u v * pa r) := by
  refine ⟨((Real.sqrt ((2 : ℝ) ^ Fintype.card I) : ℝ) : ℂ)⁻¹, ?_⟩
  ext b x
  rw [clean, Matrix.mul_assoc, Matrix.mul_assoc, read_mul, Matrix.smul_apply, smul_eq_mul,
    pa_right, Finset.sum_eq_single x]
  · rw [perm_left consume_inv, perm_left create_inv, hsign]
    simp only [loadPair, consume, create, kernel, Matrix.of_apply, ↓reduceIte, add_comm r.1 x]
    ring
  · intro i _ hi
    rw [perm_left consume_inv, perm_left create_inv]
    simp [loadPair, create, consume, hi]
  · simp

end Kernel

/-!
## The reset amplitudes

The source consists of the same normalized stabilizer resets used in
the register. In particular it does not assume a perfect encoded
entangled state, nor use a magic reset.
-/

section Kets

open SurfaceUniversal

variable {m : ℕ}

noncomputable def pairKet (m : ℕ) (kind : Target) (x : Early.Word m) :=
  Target.ket m kind (x ∘ Sum.inl) * Target.ket m kind (x ∘ Sum.inr)

theorem pair_norm (m : ℕ) (kind : Target) : mass (pairKet m kind) = 1 := by
  unfold mass
  rw [← (Equiv.sumArrowEquivProdArrow (SurfaceQubit m) (SurfaceQubit m) F2).symm.sum_comp,
    Fintype.sum_prod_type]
  change ∑ x, ∑ y, Complex.normSq (Target.ket m kind x * Target.ket m kind y) = 1
  have h := Target.norm m kind
  unfold mass at h
  simp only [map_mul, ← Finset.mul_sum, h, mul_one]

open scoped Classical in
theorem plus_apply (z : PatchWord m) :
    Target.ket m .plus z = if z ∈ (surfaceCode m).C_Z.dual then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (nX m)⁻¹ else 0 := by
  by_cases hz : z ∈ (surfaceCode m).C_Z.dual
  · rw [Readout.representative (Target.mem m .plus) hz, ite_eq_left hz]
    change (surfaceLogicalBlock m).ketX 0 _ = _
    rw [ketX_apply_smul, zero_mul, show (0 : F2).val = 0 from rfl, pow_zero, mul_one]
  · rw [CSSCode.apply_eq_zero_of_mem_codeSpace _ (Target.mem m .plus) hz, ite_eq_right hz]

open scoped Classical in
theorem zero_apply (z : PatchWord m) :
    Target.ket m .zero z = if z ∈ (surfaceCode m).C_X then (nX m)⁻¹ else 0 := by
  change (surfaceLogicalBlock m).ket 0 z = _
  rw [ket_eq_coset, zero_smul, Pi.smul_apply, CSSCode.cosetState, sub_zero, smul_eq_mul]
  split <;> simp

theorem cap_zero (x : Early.Word m) :
    capH m *ᵥ x = 0 ↔ x ∘ Sum.inl ∈ (surfaceCode m).C_Z.dual ∧
                        x ∘ Sum.inr ∈ (surfaceCode m).C_Z.dual := by
  rw [capH_mulVec, Early.oldWord_blocks, mem_dual_iff_hgpHZ, mem_dual_iff_hgpHZ]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩
  · rintro ⟨h, k⟩
    rw [h, k]
    funext i
    cases i <;> rfl

theorem pair_plus (x : Early.Word m) :
    pairKet m .plus x = if capH m *ᵥ x = 0 then
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (nX m)⁻¹) ^ 2 else 0 := by
  classical
  simp only [pairKet, plus_apply, cap_zero, pow_two]
  split_ifs <;> simp_all

end Kets

/-!
## The row space of the outgoing X checks

The two zero resets have support exactly on this row space, including
on the edges of the two patches.
-/

section Rows

open Time SurfaceUniversal

variable {m : ℕ}

theorem rows_left (c : SurfaceMergeXCheck m → F2) :
    ((mergePatchHX m)ᵀ *ᵥ c) ∘ Sum.inl =
      (c ∘ Sum.inl) ᵥ* hgpHX (openRepCheck m) (openRepCheck m) := by
  rw [Matrix.mulVec_transpose]
  funext q
  simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    ← Matrix.row_apply' (mergePatchHX m), mergePatchHX_row_inl, mergePatchHX_row_inr,
    Sum.elim_inl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

theorem rows_right (c : SurfaceMergeXCheck m → F2) :
    ((mergePatchHX m)ᵀ *ᵥ c) ∘ Sum.inr =
      (c ∘ Sum.inr) ᵥ* hgpHX (openRepCheck m) (openRepCheck m) := by
  rw [Matrix.mulVec_transpose]
  funext q
  simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    ← Matrix.row_apply' (mergePatchHX m), mergePatchHX_row_inl, mergePatchHX_row_inr,
    Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rfl

theorem rows_iff (x : Early.Word m) :
    (∃ g, (mergePatchHX m)ᵀ *ᵥ g = x) ↔
      x ∘ Sum.inl ∈ (surfaceCode m).C_X ∧ x ∘ Sum.inr ∈ (surfaceCode m).C_X := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X,
    LinearCode.mem_ofGenerator, LinearCode.mem_ofGenerator]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨⟨_, (rows_left g).symm⟩, ⟨_, (rows_right g).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨Sum.elim a b, ?_⟩
    funext q
    cases q with
    | inl i => exact congrFun ((rows_left (Sum.elim a b)).trans ha) i
    | inr i => exact congrFun ((rows_right (Sum.elim a b)).trans hb) i

open scoped Classical in
theorem pair_zero (x : Early.Word m) :
    pairKet m .zero x = if ∃ g, (mergePatchHX m)ᵀ *ᵥ g = x then ((nX m)⁻¹) ^ 2 else 0 := by
  simp only [pairKet, zero_apply, rows_iff, pow_two]
  split_ifs <;> simp_all

end Rows

/-!
## The zero X-syndrome projector

The entry on a connected pair of words counts all elements of a fiber,
including possible dependencies among the checks.
-/

section Projector

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def weight (H : Matrix J I F2) :=
  ((2 : ℂ)⁻¹ ^ Fintype.card J) * (∑ g : J → F2, if Hᵀ *ᵥ g = 0 then (1 : ℂ) else 0)

omit [DecidableEq I] in
theorem weight_ne (H : Matrix J I F2) : weight H ≠ 0 := by
  have h : 0 < #{g : J → F2 | Hᵀ *ᵥ g = 0} := by
    apply Finset.card_pos.mpr
    exact ⟨0, by simp⟩
  rw [weight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr h.ne')

open scoped Classical in
theorem xzero (H : Matrix J I F2) (b a : I → F2) :
    xMeas H 0 b a = if ∃ g, Hᵀ *ᵥ g = b + a then weight H else 0 := by
  have h (g : J → F2) : b = a + Hᵀ *ᵥ g ↔ Hᵀ *ᵥ g = b + a := by
    rw [add_comm a, Memory.Extraction.move_flip]
  simp only [xMeas, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, zero_dotProduct,
    bitSign, show (0 : F2).val = 0 from rfl, pow_zero, one_mul, CodeGrowth.shift_apply', h]
  split
  · next hex =>
    obtain ⟨g, hg⟩ := hex
    unfold weight
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun i => ?_
    simp [Matrix.mulVec_add, hg, ← sub_eq_zero, sub_eq_add_neg, ZModModule.neg_eq_self]
  · next hn =>
    push Not at hn
    simp [hn]

end Projector

/-!
## Surface-code Bell words as simultaneous syndromes

First identify the kernel of the two reset blocks with the joint
codespace projector. Moving the observed Pauli byproduct through it
introduces precisely the two syndromes computed from the words.
-/

section Syndromes

open Time Time.Detector SurfaceUniversal
open CodeGrowth (zMeas zMeas_mul_shift zMeas_mul_zph xMeas_mul_shift xMeas_mul_zph)

abbrev Sheet (m : ℕ) := Mask (Patches m)

variable {m : ℕ}

def sz (r : Sheet m) := capH m *ᵥ r.1
def sx (r : Sheet m) := mergePatchHX m *ᵥ r.2

noncomputable def joint (r : Sheet m) := xMeas (mergePatchHX m) (sx r) * zMeas (capH m) (sz r)

theorem reset_kernel (m : ℕ) :
    Scales (kernel (pairKet m .plus) (pairKet m .zero)) (joint (0 : Sheet m)) := by
  classical
  refine ⟨((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (nX m)⁻¹) ^ 2 * ((nX m)⁻¹) ^ 2) /
    weight (mergePatchHX m), ?_⟩
  ext b a
  simp only [kernel, Matrix.of_apply, pair_plus, pair_zero, Matrix.smul_apply, smul_eq_mul,
    joint, sz, sx, Prod.fst_zero, Prod.snd_zero, Matrix.mulVec_zero, zMeas,
    Matrix.mul_diagonal, xzero]
  split_ifs <;> simp [weight_ne]

theorem joint_eq (r : Sheet m) : joint r = xSynProj (sx r) * synProj (sz r) := by
  simp only [joint, xSynProj, zMeas, synProj, capH_mulVec]

theorem byproduct (r : Sheet m) : joint 0 * pa r = pa r * joint r := by
  unfold joint pa CodeGrowth.W sx sz
  simp only [Prod.fst_zero, Prod.snd_zero, Matrix.mulVec_zero]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (zMeas _ _), zMeas_mul_shift, zero_add,
    Matrix.mul_assoc (shift _), zMeas_mul_zph, ← Matrix.mul_assoc, xMeas_mul_shift,
    Matrix.mul_assoc, ← Matrix.mul_assoc (xMeas _ _), xMeas_mul_zph, zero_add]
  simp only [Matrix.mul_assoc]

theorem encoded_clean (r : Sheet m) :
    Scales (clean (pairKet m .plus) (pairKet m .zero) r) (pa r * joint r) := by
  rw [← byproduct]
  exact (clean_kernel ..).trans ((reset_kernel m).right _)

end Syndromes

/-!
## Noisy feedback and the virtual terminal

The operational terminal uses the two reported words and a correction
chosen by the classical decoder. The simultaneous ideal projections
occur only in the comparison operator. The outgoing mask is left on the
live patch and can be nonzero even for a good draw.
-/

section Feedback

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def kick (a : Mask I) := zph a.2 * shift a.1

theorem pa_kick (a : Mask I) : Scales (pa a) (kick a) := ⟨_, shift_mul_zph ..⟩

theorem kick_pa (a : Mask I) : Scales (kick a) (pa a) :=
  ⟨bitSign (a.2 ⬝ᵥ a.1), by
    rw [pa, CodeGrowth.W, shift_mul_zph, smul_smul, sign_sq, one_smul]
    rfl⟩

theorem pa_group {A : Type} (a b : Mask I) (M : Matrix (I → F2) A ℂ) :
    Scales (pa a * (pa b * M)) (pa (a + b) * M) := by
  rw [← Matrix.mul_assoc]
  exact (pa_mul ..).right _

theorem pa_swap {A : Type} (a b : Mask I) (M : Matrix (I → F2) A ℂ) :
    Scales (pa a * (pa b * M)) (pa b * (pa a * M)) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (pa_comm ..).right _

variable {m : ℕ}

noncomputable def virtual (c r : Sheet m) :=
  (zph c.2 * xSynProj (sx r)) * (shift c.1 * Time.synProj (sz r))

theorem virtual_eq (c r : Sheet m) : kick c * joint r = virtual c r := by
  rw [kick, joint_eq, virtual, Matrix.mul_assoc, ← Matrix.mul_assoc (shift _),
    xSynProj, ← CodeGrowth.xMeas_mul_shift]
  simp only [Matrix.mul_assoc]

theorem move_words (r a : Sheet m) :
    Scales (pa (r + a) * joint (r + a)) (pa r * (joint r * pa a)) := by
  rw [← byproduct, ← Matrix.mul_assoc, ← byproduct, Matrix.mul_assoc]
  exact (pa_split ..).left _

namespace Draw

variable (f : Draw (Patches m))

/-- The Pauli byproduct and both corrections share a single feedback layer. -/
noncomputable def terminal (c : Sheet m → Sheet m) (r : Sheet m) :=
  pa f.feedback * (pa (c r + r) * f.measure (pairKet m .plus) (pairKet m .zero) r)

theorem terminal_tp (c : Sheet m → Sheet m) : Kraus.IsTP (f.terminal c) :=
  tp_correct (tp_correct (f.measure_tp (pair_norm m .plus) (pair_norm m .zero))
    (A := fun r => pa (c r + r)) (fun _ => pa_iso _)) (fun _ => pa_iso f.feedback)

theorem terminal_scale (c : Sheet m → Sheet m) (r : Sheet m) :
    Scales (f.terminal c r) (pa f.release * (virtual (c r) r * pa f.arrive)) := by
  have k : c r + r + r = c r :=
    by rw [add_assoc, show r + r = 0 from Prod.ext (F2.vec_add_self _) (F2.vec_add_self _),
      add_zero]
  have h := (f.measure_scale (pairKet m .plus) (pairKet m .zero) r).trans
    (((encoded_clean (r + f.arrive)).trans (move_words r f.arrive)).left _)
  refine ((h.left _).left _).trans ?_
  refine ((pa_swap _ _ _).left _).trans ?_
  refine (pa_group _ _ _).trans ?_
  apply Scales.left
  refine (pa_group _ _ _).trans ?_
  rw [k, ← virtual_eq, Matrix.mul_assoc (kick _)]
  exact (pa_kick _).right _

end Draw

end Feedback

end LatticeSurgery.Seam.Parallel.Bell
