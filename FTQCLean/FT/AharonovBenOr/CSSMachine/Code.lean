/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Verification

/-!
# Punctured self-dual doubly even codes

The CSS codes of Section 4.3 of Aharonov and Ben-Or. Let `C'` be a self-dual binary code whose
weights are divisible by four, and let `C` be the code obtained by deleting one coordinate. Then
`C⊥ ⊆ C`, the code `C` is the union of `C⊥` and `1 + C⊥`, and the encoded states are the uniform
superpositions over these two cosets.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSMachine

open LevelReduction ReversibleArithmetic PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

noncomputable section

/-- The parity of a binary word is the parity of its weight. -/
theorem sum_eq_hammingNorm {J : Type*} [Fintype J] (x : J → ZMod 2) :
    ∑ i, x i = (hammingNorm x : ZMod 2) := by
  rw [hammingNorm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  generalize x i = a
  revert a
  decide

/-- The entries of the Fourier transform of the uniform superposition over a linear code, up to
normalization: the sum over the code vanishes off the dual code. -/
theorem weightedFourier_sum_code {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
    (D : LinearCode (ZMod p) J) (y s : J → ZMod p) [Decidable (y ∈ D.dual)] :
    ∑ x, (weightedFourierCircuit p fun _ : J => 1).op y x *
        syndromeTarget D.toAddSubgroup (x - s) =
      if y ∈ D.dual then ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card J * Nat.card D *
        syndromeAmplitude D.toAddSubgroup * QuditPauli.phaseChar p (y ⬝ᵥ s) else 0 := by
  classical
  have h := ClassicalCode.sum_pairingChar (fun a b => QuditPauli.phaseChar p (a * b))
    (fun a a' b => by rw [add_mul, AddChar.map_add_eq_mul]) (fun b => by simp)
    D.toAddSubgroup y
  have hd : y ∈ ClassicalCode.pairingDual (fun a b => QuditPauli.phaseChar p (a * b))
      (D.toAddSubgroup : Set (J → ZMod p)) ↔ y ∈ D.dual :=
    Set.ext_iff.mp (LinearCode.pairingDual_eq_dual (ZMod.isPrimitive_stdAddChar p) D) y
  simp only [hd, ClassicalCode.pairingChar, AddChar.coe_mk] at h
  let c := ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card J * syndromeAmplitude D.toAddSubgroup *
    QuditPauli.phaseChar p (y ⬝ᵥ s)
  trans c * ∑ x : D.toAddSubgroup, ∏ k, QuditPauli.phaseChar p (x.val k * y k)
  · rw [mul_sum, ← sum_subtype {x | x ∈ D.toAddSubgroup} (by simp)
      fun x => c * ∏ k, QuditPauli.phaseChar p (x k * y k), sum_filter]
    refine (Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_).symm
    rw [Equiv.coe_addRight, add_sub_cancel_right, syndromeTarget, mul_ite, mul_zero]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    simp only [weightedFourierCircuit_op, prod_mul_distrib, prod_const, card_univ,
      ← AddChar.map_sum_eq_prod, Units.val_one, one_mul, Pi.add_apply, mul_add,
      AddChar.map_add_eq_mul, c, dotProduct, mul_comm (x _)]
    ring
  · rw [h, mul_ite, mul_zero, ← Nat.card_eq_fintype_card]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    change _ * (Nat.card D : ℂ) = _
    ring

/-- A self-dual binary code whose weights are divisible by four. The coordinate `none` is the one
that is deleted. -/
structure DoublyEvenCode (I : Type) [Fintype I] [DecidableEq I] where
  code : LinearCode (ZMod 2) (Option I)
  self_dual : code.dual = code
  doubly_even : ∀ x ∈ code, 4 ∣ hammingNorm x

namespace DoublyEvenCode

variable {I : Type} [Fintype I] [DecidableEq I] (C : DoublyEvenCode I)

/-- The word `x` with the letter `a` at the deleted coordinate. -/
def extend (a : ZMod 2) (x : I → ZMod 2) : Option I → ZMod 2 := fun i => i.elim a x

/-- The punctured code. -/
def punctured : LinearCode (ZMod 2) I := C.code.map (LinearMap.funLeft (ZMod 2) (ZMod 2) some)

/-- The dual `C⊥` of the punctured code. -/
def check : LinearCode (ZMod 2) I := C.punctured.dual

/-- The encoder: the column `a` is the uniform superposition over the coset `a + C⊥`. -/
def encode : Matrix (I → ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun x a => syndromeTarget C.check.toAddSubgroup (x - fun _ => a)

theorem mem_code {x : Option I → ZMod 2} : x ∈ C.code ↔ ∀ z ∈ C.code, z ⬝ᵥ x = 0 := by
  conv_lhs => rw [← C.self_dual]
  exact LinearCode.mem_dual

/-- The words of the code have even weight. -/
theorem code_sum {z : Option I → ZMod 2} (hz : z ∈ C.code) : z none + ∑ i, z (some i) = 0 := by
  rw [← Fintype.sum_option, sum_eq_hammingNorm, ZMod.natCast_eq_zero_iff]
  exact dvd_trans (by decide) (C.doubly_even z hz)

omit [Fintype I] [DecidableEq I] in
theorem extend_some (y : Option I → ZMod 2) : extend (y none) (fun i => y (some i)) = y := by
  funext i
  cases i <;> rfl

/-- The word `x` lies in the coset `a + C⊥`. -/
theorem mem_coset {x : I → ZMod 2} {a : ZMod 2} :
    (x - fun _ => a) ∈ C.check ↔ extend a x ∈ C.code := by
  rw [mem_code, check, LinearCode.mem_dual]
  simp only [punctured, Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun z hz => ?_
  have h := C.code_sum hz
  simp only [dotProduct, Fintype.sum_option, LinearMap.funLeft_apply, Pi.sub_apply, mul_sub,
    sum_sub_distrib, ← sum_mul, extend, Option.elim]
  rw [show ∑ i, z (some i) * x i - (∑ i, z (some i)) * a =
    z none * a + ∑ i, z (some i) * x i by linear_combination -a * h]

theorem mem_punctured {x : I → ZMod 2} :
    x ∈ C.punctured ↔ ∃ a, (x - fun _ => a) ∈ C.check := by
  simp only [mem_coset]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y none, by rwa [show LinearMap.funLeft (ZMod 2) (ZMod 2) some y =
      fun i => y (some i) from rfl, extend_some]⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ha, rfl⟩

theorem coset_of_encode {x : I → ZMod 2} {a : ZMod 2} (h : C.encode x a ≠ 0) :
    extend a x ∈ C.code := by
  refine C.mem_coset.mp (Classical.byContradiction fun hx => h ?_)
  exact ite_eq_right hx

theorem sum_of_code {x : I → ZMod 2} {a : ZMod 2} (h : extend a x ∈ C.code) : ∑ i, x i = a := by
  have hs : a + ∑ i, x i = 0 := C.code_sum h
  rw [← sub_eq_zero, CharTwo.sub_eq_add, add_comm, hs]

/-- The encoded bit is the parity of the word. -/
theorem sum_of_encode {x : I → ZMod 2} {a : ZMod 2} (h : C.encode x a ≠ 0) : ∑ i, x i = a :=
  C.sum_of_code (C.coset_of_encode h)

/-- The weights of the words of `C⊥` are divisible by four, and those of `1 + C⊥` are three more
than a multiple of four. -/
theorem weight_of_encode {x : I → ZMod 2} {a : ZMod 2} (h : C.encode x a ≠ 0) :
    hammingNorm x % 4 = if a = 0 then 0 else 3 := by
  have h4 := C.doubly_even _ (C.coset_of_encode h)
  have hn : hammingNorm (extend a x) = (if a = 0 then 0 else 1) + hammingNorm x := by
    simp only [hammingNorm, card_filter, ne_eq, ite_not]
    exact Fintype.sum_option _
  rw [hn] at h4
  split_ifs at h4 ⊢ <;> omega

theorem dot_of_encode {x y : I → ZMod 2} {a b : ZMod 2} (h : C.encode x a ≠ 0)
    (h' : C.encode y b ≠ 0) : ∑ i, x i * y i = a * b := by
  have hs := C.mem_code.mp (C.coset_of_encode h') _ (C.coset_of_encode h)
  rw [dotProduct, Fintype.sum_option] at hs
  rw [← sub_eq_zero, CharTwo.sub_eq_add, add_comm]
  exact hs

theorem encode_supported : SupportedRows C.punctured C.encode := by
  intro x hx a
  by_contra h
  exact hx (C.mem_punctured.mpr ⟨a, C.mem_coset.mpr (C.coset_of_encode h)⟩)

theorem encode_gram : (C.encode)ᴴ * C.encode = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  split_ifs with hab
  · subst hab
    rw [← syndromeTarget_normalized C.check.toAddSubgroup]
    exact Fintype.sum_equiv (Equiv.subRight fun _ => a) _ _ fun _ => rfl
  · refine sum_eq_zero fun x _ => Classical.byContradiction fun h => hab ?_
    exact (C.sum_of_encode (star_ne_zero.mp (left_ne_zero_of_mul h))).symm.trans
      (C.sum_of_encode (right_ne_zero_of_mul h))

/-- The Fourier transform of every bit is the Fourier transform of the encoded bit. -/
theorem encode_fourier : (weightedFourierCircuit 2 fun _ : I => 1).op * C.encode =
    C.encode * weightedFourier 2 1 := by
  classical
  let F := (weightedFourierCircuit 2 fun _ : I => 1).op
  let r : ℝ := (Real.sqrt 2)⁻¹ ^ Fintype.card I * Nat.card C.check * Real.sqrt 2
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hr : 0 ≤ r := by positivity
  have key : F * C.encode = (r : ℂ) • (C.encode * weightedFourier 2 1) := by
    ext y a
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine (weightedFourier_sum_code C.check y fun _ => a).trans ?_
    rw [show C.check.dual = C.punctured from LinearCode.dual_dual _]
    split_ifs with hy
    · obtain ⟨b, hb⟩ := C.mem_punctured.mp hy
      have hs := C.sum_of_code (C.mem_coset.mp hb)
      rw [Fintype.sum_eq_single b fun b' hb' => ?_]
      · have he : C.encode y b = syndromeAmplitude C.check.toAddSubgroup := ite_eq_left hb
        rw [he, weightedFourier_apply, dotProduct, ← sum_mul, hs, Units.val_one, one_mul,
          smul_eq_mul]
        have hc : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
        simp only [r, Nat.cast_ofNat]
        push_cast
        field_simp
      · rw [Classical.byContradiction fun h => hb' ((C.sum_of_encode h).symm.trans hs), zero_mul]
    · rw [sum_eq_zero fun b _ => ?_, smul_zero]
      rw [C.encode_supported y hy, zero_mul]
  have hF : Fᴴ * F = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit 2 _).op_mem_unitaryGroup
  have hW : (weightedFourier 2 1)ᴴ * weightedFourier 2 1 = 1 := (weightedFourier_unitary 2 1).1
  have hg : (F * C.encode)ᴴ * (F * C.encode) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul,
      C.encode_gram]
  have hg' : (C.encode * weightedFourier 2 1)ᴴ * (C.encode * weightedFourier 2 1) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C.encode)ᴴ, C.encode_gram,
      Matrix.one_mul, hW]
  rw [key, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hg'] at hg
  have h1 : r * r = 1 := by simpa [← Complex.ofReal_mul] using congrFun₂ hg 0 0
  refine key.trans ?_
  rw [(mul_self_eq_one_iff.mp h1).resolve_right (by linarith), Complex.ofReal_one, one_smul]

theorem encode_zero : C.encode * freshState (0 : ZMod 2) = uniformColumn C.check := by
  ext x i
  rw [Matrix.mul_apply]
  simp only [freshState, Matrix.of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte]
  change syndromeTarget _ (x - 0) = syndromeTarget _ x
  rw [sub_zero]

theorem encode_uniform : ∃ z : ℂ, uniformColumn C.punctured =
    z • (C.encode * Matrix.of fun (_ : ZMod 2) (_ : Unit) => (1 : ℂ)) := by
  refine ⟨syndromeAmplitude C.punctured.toAddSubgroup / syndromeAmplitude C.check.toAddSubgroup, ?_⟩
  ext x i
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, mul_one, smul_eq_mul]
  by_cases hx : x ∈ C.punctured
  · obtain ⟨a, ha⟩ := C.mem_punctured.mp hx
    have hs := C.sum_of_code (C.mem_coset.mp ha)
    rw [Fintype.sum_eq_single a fun b hb => Classical.byContradiction fun h =>
      hb ((C.sum_of_encode h).symm.trans hs)]
    rw [show C.encode x a = syndromeAmplitude C.check.toAddSubgroup from ite_eq_left ha,
      div_mul_cancel₀ _ (amp_nonzero _)]
    exact ite_eq_left hx
  · rw [sum_eq_zero fun a _ => C.encode_supported x hx a, mul_zero]
    exact ite_eq_right hx

/-- The bit encoded by the corrected word. -/
def read (x : I → ZMod 2) : ZMod 2 := ∑ i, (x - correctionLeader C.punctured x) i

/-- One wrong letter does not change the bit which is read. -/
theorem read_encode (hd : 3 ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)))
    {x : I → ZMod 2} {a : ZMod 2} (h : C.encode x a ≠ 0) {s : Finset I} (hs : s.card ≤ 1)
    {w : I → ZMod 2} (hw : Agrees s x w) : C.read w = a := by
  have hx : x ∈ C.punctured := Classical.byContradiction fun hx => h (C.encode_supported x hx a)
  have hl := correction_agrees (a := 0) (b := 1) hd hs (e := 0) hammingNorm_zero.le
    (by rwa [sub_zero]) hw
  rw [read, hl, zero_add, sub_sub_cancel]
  exact C.sum_of_encode h

end DoublyEvenCode

end

end FTQCLean.AharonovBenOr.CSSMachine
