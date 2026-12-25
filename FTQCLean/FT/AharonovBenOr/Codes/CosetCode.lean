/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Codes.BasicErrors
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndrome
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.KrausMap.KrausFamilyMixture
import QICLean.ManyBody.Sites.Product.ProductFamily
import FTQCLean.Stabilizer.GaloisCodewords

/-!
# Codes from cosets of two linear codes

For linear codes `C₂ ≤ C₁` over a prime field, the quantum code is spanned by the coset states
`∑_{w ∈ C₂} |a + w⟩` with `a ∈ C₁` (`cosetCode`). If `C₁` and the dual of `C₂` both correct `t`
errors, the quantum code corrects `t` errors, with the procedure of the paper (`repair`): correct
bit flips with `C₁`, apply Fourier transforms, correct with the dual of `C₂`, transform back
(`theorem3`). Its dimension is `p ^ (dim C₁ - dim C₂)` (`finrank_cosetCode`). For the polynomial
codes this gives the number of errors in Theorem 4 (`theorem4`). The code is the CSS code
`QuditStabCode.ofCSS` of the library (`cosetCode_eq_codeSpace`).

Source: Aharonov and Ben-Or, SIAM J. Comput. 38 (2008), Section 3, Theorems 3 and 4. "Corrects `t`
errors" for a linear code means here that its minimum distance is at least `2 t + 1`.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.BasicErrors

noncomputable section

open ReversibleArithmetic

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

local notation "Wd" => I → ZMod p
local notation "Op" => Matrix Wd Wd ℂ

/-!
## Correction of bit flips
-/

section

/-- A word of `C` closest to `x`. -/
def nearest (C : LinearCode (ZMod p) I) (x : I → ZMod p) : I → ZMod p := by
  classical
  exact (exists_min_image (univ.filter (· ∈ C)) (hammingDist x)
    ⟨0, mem_filter.mpr ⟨mem_univ _, C.zero_mem⟩⟩).choose

theorem nearest_spec (C : LinearCode (ZMod p) I) (x : I → ZMod p) :
    nearest C x ∈ C ∧ ∀ c ∈ C, hammingDist x (nearest C x) ≤ hammingDist x c := by
  classical
  have h := (exists_min_image (univ.filter (· ∈ C)) (hammingDist x)
    ⟨0, mem_filter.mpr ⟨mem_univ _, C.zero_mem⟩⟩).choose_spec
  exact ⟨(mem_filter.mp h.1).2, fun c hc => h.2 c (mem_filter.mpr ⟨mem_univ _, hc⟩)⟩

/-- A word with at most `t` errors is decoded to its code word. -/
theorem nearest_add {C : LinearCode (ZMod p) I} {t : ℕ}
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p)))
    {c e : I → ZMod p} (hc : c ∈ C) (he : hammingNorm e ≤ t) : nearest C (c + e) = c := by
  obtain ⟨hm, hl⟩ := nearest_spec C (c + e)
  by_contra h
  have h₁ : hammingDist (c + e) c ≤ t := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm]
    rwa [show -c + (c + e) = e by abel]
  have h₂ := ClassicalCode.natCast_le_minDist_iff.mp hd _ hm _ hc h
  have h₃ := hammingDist_triangle (nearest C (c + e)) (c + e) c
  rw [hammingDist_comm (nearest C (c + e)) (c + e)] at h₃
  have := hl c hc
  omega

/-- The map `|x⟩ ↦ |w⟩ ⊗ |x - w⟩` with `w` the closest code word, with the second register
discarded: the operator for the error `e`. -/
def fold (C : LinearCode (ZMod p) I) (e : I → ZMod p) : Matrix (I → ZMod p) (I → ZMod p) ℂ :=
  of fun y x => if nearest C x = y ∧ x - y = e then 1 else 0

/-- Correction of bit flips with the linear code `C`. -/
def flips (C : LinearCode (ZMod p) I) : KrausFamily (I → ZMod p) (I → ZMod p) :=
  ⟨I → ZMod p, fold C⟩

theorem flips_tp (C : LinearCode (ZMod p) I) : (flips C).IsTP := by
  refine KrausFamily.isTP_iff_effect_eq_one.mpr ?_
  change ∑ e, (fold C e)ᴴ * fold C e = 1
  ext x x'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, fold, of_apply]
  rw [sum_comm, Matrix.one_apply]
  by_cases h : x = x'
  · subst h
    rw [ite_eq_left rfl, sum_eq_single (nearest C x) (fun y _ hy => ?_) (by simp)]
    · simp
    · simp [Ne.symm hy]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun y _ => sum_eq_zero fun e _ => ?_
    by_cases h₁ : nearest C x = y ∧ x - y = e
    · have h₂ : ¬(nearest C x' = y ∧ x' - y = e) := fun h₂ =>
        h (sub_left_injective (h₁.2.trans h₂.2.symm))
      rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, star_zero, zero_mul]

/-- The words with all their weight on `C`. -/
def On (C : LinearCode (ZMod p) I) (v : (I → ZMod p) → ℂ) : Prop := ∀ x ∉ C, v x = 0

theorem fold_shift {C : LinearCode (ZMod p) I} {t : ℕ}
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p)))
    {e : I → ZMod p} (he : hammingNorm e ≤ t) (g : I → ZMod p) {v : (I → ZMod p) → ℂ}
    (hv : On C v) : (fold C g *ᵥ fun x => v (x - e)) = if g = e then v else 0 := by
  have key (x : I → ZMod p) (hx : v (x - e) ≠ 0) : nearest C x = x - e := by
    have hm : x - e ∈ C := by_contra fun h => hx (hv _ h)
    simpa using nearest_add hd hm he
  funext y
  rw [mulVec, dotProduct]
  split_ifs with h
  · subst h
    rw [sum_eq_single (y + g) (fun x _ hx => ?_) (by simp), add_sub_cancel_right]
    · by_cases h₀ : v y = 0
      · rw [h₀, mul_zero]
      · have := key (y + g) (by rwa [add_sub_cancel_right])
        rw [add_sub_cancel_right] at this
        simp [fold, this]
    · rw [fold, of_apply, ite_eq_right fun h => hx (by rw [← h.2, add_sub_cancel]), zero_mul]
  · refine sum_eq_zero fun x _ => ?_
    by_cases h₀ : v (x - e) = 0
    · rw [h₀, mul_zero]
    · rw [fold, of_apply, ite_eq_right fun h₁ => h ?_, zero_mul]
      rw [← h₁.2, ← h₁.1, key x h₀, sub_sub_cancel]

end

/-!
## The Fourier transform
-/

section

/-- The Fourier transform on every qudit. -/
def rotate : Matrix (I → ZMod p) (I → ZMod p) ℂ := (weightedFourierCircuit p fun _ : I => 1).op

theorem rotate_unitary : rotate ∈ unitaryGroup (I → ZMod p) ℂ :=
  (weightedFourierCircuit p fun _ : I => 1).op_mem_unitaryGroup

/-- The phase flips `z`. -/
def phases (z : I → ZMod p) (v : (I → ZMod p) → ℂ) : (I → ZMod p) → ℂ :=
  fun x => QuditPauli.phaseChar p (z ⬝ᵥ x) * v x

theorem basicError_mulVec (e z : I → ZMod p) (v : (I → ZMod p) → ℂ) :
    basicError e z *ᵥ v = fun x => phases z v (x - e) := by
  funext x
  refine (GenPauli.toMatrix_mulVec_apply (QuditPauli.phaseChar p) _ v x).trans ?_
  rw [AddChar.map_zero_eq_one, one_mul]
  rfl

theorem rotate_apply (y x : I → ZMod p) : (rotate : Op) y x =
    ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card I * QuditPauli.phaseChar p (y ⬝ᵥ x) := by
  rw [rotate, weightedFourierCircuit_op, prod_mul_distrib, prod_const, card_univ,
    ← AddChar.map_sum_eq_prod]
  simp [dotProduct]

/-- Phase flips become bit flips. -/
theorem rotate_phases (z : I → ZMod p) (v : (I → ZMod p) → ℂ) :
    rotate *ᵥ phases z v = fun x => (rotate *ᵥ v) (x - (-z)) := by
  funext y
  rw [mulVec, mulVec, dotProduct, dotProduct]
  refine sum_congr rfl fun x _ => ?_
  rw [rotate_apply, rotate_apply, phases, sub_neg_eq_add, add_dotProduct, AddChar.map_add_eq_mul]
  ring

/-- A state invariant under translations by `D` is sent to a state on the dual of `D`. -/
theorem rotate_on {D : LinearCode (ZMod p) I} {v : (I → ZMod p) → ℂ}
    (hv : ∀ x, ∀ d ∈ D, v (x - d) = v x) : On D.dual (rotate *ᵥ v) := by
  intro y hy
  obtain ⟨d, hd, h⟩ : ∃ d ∈ D, d ⬝ᵥ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hy h
  have h₁ : phases d (rotate *ᵥ v) = rotate *ᵥ v := by
    funext y
    change QuditPauli.phaseChar p (d ⬝ᵥ y) * ∑ x, (rotate : Op) y x * v x =
      ∑ x, (rotate : Op) y x * v x
    rw [mul_sum, ← Equiv.sum_comp (Equiv.subRight d)]
    refine sum_congr rfl fun x _ => ?_
    rw [Equiv.subRight_apply, hv x d hd, rotate_apply, rotate_apply, dotProduct_comm d,
      show x = d + (x - d) by abel, dotProduct_add, AddChar.map_add_eq_mul, add_sub_cancel_left]
    ring
  have h₂ := congrFun h₁ y
  have h₃ : QuditPauli.phaseChar p (d ⬝ᵥ y) ≠ 1 := fun h' =>
    h (QuditPauli.phaseChar_injective p (h'.trans (AddChar.map_zero_eq_one _).symm))
  by_contra h₀
  exact h₃ (mul_right_cancel₀ h₀ (h₂.trans (one_mul _).symm))

end

/-!
## The code and its correction
-/

section

/-- The span of the coset states `∑_{w ∈ C₂} |a + w⟩`, `a ∈ C₁`. -/
def cosetCode (C₁ C₂ : LinearCode (ZMod p) I) : QCode (I → ZMod p) :=
  Submodule.span ℂ (LinearCode.cosetState C₂ '' (C₁ : Set (I → ZMod p)))

/-- The procedure of the paper: correct with `C₁`, rotate, correct with the dual of `C₂`, rotate
back. -/
def repair (C₁ C₂ : LinearCode (ZMod p) I) : KrausFamily (I → ZMod p) (I → ZMod p) :=
  (KrausFamily.single rotateᴴ).comp
    ((flips C₂.dual).comp ((KrausFamily.single rotate).comp (flips C₁)))

theorem repair_tp (C₁ C₂ : LinearCode (ZMod p) I) : (repair C₁ C₂).IsTP := by
  have h : (KrausFamily.single (rotate : Op)).IsTP :=
    (KrausFamily.isUnitary_single rotate_unitary).isTP
  have h' : (KrausFamily.single (rotate : Op)ᴴ).IsTP :=
    (KrausFamily.isUnitary_single (Unitary.star_mem rotate_unitary)).isTP
  exact h'.comp ((flips_tp _).comp (h.comp (flips_tp _)))

variable {C₁ C₂ : LinearCode (ZMod p) I}

omit [Fintype I] [DecidableEq I] in
theorem code_on (h : C₂ ≤ C₁) {v : (I → ZMod p) → ℂ} (hv : v ∈ cosetCode C₁ C₂) : On C₁ v := by
  classical
  intro x hx
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, rfl⟩ := hv
    rw [LinearCode.cosetState_apply, ite_eq_right]
    exact fun hm => hx (by simpa using C₁.add_mem (h hm) ha)
  | zero => rfl
  | add v w _ _ hv hw => rw [Pi.add_apply, hv, hw, add_zero]
  | smul c v _ hv => rw [Pi.smul_apply, hv, smul_zero]

omit [Fintype I] [DecidableEq I] in
theorem code_invariant {v : (I → ZMod p) → ℂ} (hv : v ∈ cosetCode C₁ C₂) (x : I → ZMod p)
    {d : I → ZMod p} (hd : d ∈ C₂) : v (x - d) = v x := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, rfl⟩ := hv
    exact LinearCode.cosetState_apply_sub C₂ a x hd
  | zero => rfl
  | add v w _ _ hv hw => rw [Pi.add_apply, Pi.add_apply, hv, hw]
  | smul c v _ hv => rw [Pi.smul_apply, Pi.smul_apply, hv]

/-- One operator of the procedure on a code word with bit flips `e` and phase flips `z`. -/
theorem repair_op {t : ℕ} (h : C₂ ≤ C₁)
    (h₁ : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set (I → ZMod p)))
    (h₂ : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂.dual : Set (I → ZMod p)))
    {e z : I → ZMod p} (he : hammingNorm e ≤ t) (hz : hammingNorm z ≤ t)
    (f g : I → ZMod p) {v : (I → ZMod p) → ℂ} (hv : v ∈ cosetCode C₁ C₂) :
    (rotateᴴ * (fold C₂.dual f * (rotate * fold C₁ g))) *ᵥ (basicError e z *ᵥ v) =
      if g = e ∧ f = -z then v else 0 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, basicError_mulVec, fold_shift h₁ he g
    (v := phases z v) (fun x hx => by rw [phases, code_on h hv x hx, mul_zero])]
  by_cases hg : g = e
  · rw [ite_eq_left hg, rotate_phases, fold_shift h₂ (by rwa [hammingNorm_neg]) f
      (rotate_on fun x d hd => code_invariant hv x hd)]
    by_cases hf : f = -z
    · rw [ite_eq_left hf, ite_eq_left ⟨hg, hf⟩, mulVec_mulVec, ← star_eq_conjTranspose,
        mem_unitaryGroup_iff'.mp rotate_unitary, one_mulVec]
    · rw [ite_eq_right hf, ite_eq_right fun h => hf h.2, mulVec_zero]
  · rw [ite_eq_right hg, ite_eq_right fun h => hg h.1, mulVec_zero, mulVec_zero, mulVec_zero]

theorem repair_basic {t : ℕ} (h : C₂ ≤ C₁)
    (h₁ : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set (I → ZMod p)))
    (h₂ : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂.dual : Set (I → ZMod p)))
    {e z e' z' : I → ZMod p} (he : hammingNorm e ≤ t) (hz : hammingNorm z ≤ t)
    (he' : hammingNorm e' ≤ t) (hz' : hammingNorm z' ≤ t) {α β : (I → ZMod p) → ℂ}
    (hα : α ∈ cosetCode C₁ C₂) (hβ : β ∈ cosetCode C₁ C₂) :
    (repair C₁ C₂).map (basicError e z * vecMulVec α (star β) * (basicError e' z')ᴴ) =
      if (e, z) = (e', z') then vecMulVec α (star β) else 0 := by
  have key (f g : I → ZMod p) :
      (rotateᴴ * (fold C₂.dual f * (rotate * fold C₁ g))) *
        (basicError e z * vecMulVec α (star β) * (basicError e' z')ᴴ) *
        (rotateᴴ * (fold C₂.dual f * (rotate * fold C₁ g)))ᴴ =
      if g = e ∧ f = -z then if (e, z) = (e', z') then vecMulVec α (star β) else 0 else 0 := by
    set M := rotateᴴ * (fold C₂.dual f * (rotate * fold C₁ g))
    have h₃ : M * (basicError e z * vecMulVec α (star β) * (basicError e' z')ᴴ) * Mᴴ =
        vecMulVec (M *ᵥ (basicError e z *ᵥ α)) (star (M *ᵥ (basicError e' z' *ᵥ β))) := by
      rw [star_mulVec, star_mulVec, ← vecMulVec_mul, ← vecMulVec_mul, ← mul_vecMulVec,
        ← mul_vecMulVec]
      simp only [Matrix.mul_assoc]
    rw [h₃, repair_op h h₁ h₂ he hz f g hα, repair_op h h₁ h₂ he' hz' f g hβ]
    by_cases hg : g = e ∧ f = -z
    · obtain ⟨rfl, rfl⟩ := hg
      by_cases hq : (g, z) = (e', z')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        simp
      · have hq' : ¬(g = e' ∧ -z = -z') := fun hq' => hq (Prod.ext hq'.1 (neg_inj.mp hq'.2))
        rw [ite_eq_right hq, ite_eq_right hq']
        simp
    · simp [hg]
  have hs : (repair C₁ C₂).map (basicError e z * vecMulVec α (star β) * (basicError e' z')ᴴ) =
      ∑ f, ∑ g, (rotateᴴ * (fold C₂.dual f * (rotate * fold C₁ g))) *
        (basicError e z * vecMulVec α (star β) * (basicError e' z')ᴴ) *
        (rotateᴴ * (fold C₂.dual f * (rotate * fold C₁ g)))ᴴ := by
    refine (Fintype.sum_prod_type (α₁ := Unit) _).trans ((Fintype.sum_unique _).trans ?_)
    refine (Fintype.sum_prod_type (α₁ := Wd) _).trans (sum_congr rfl fun f _ => ?_)
    exact (Fintype.sum_prod_type (α₁ := Unit) _).trans (Fintype.sum_unique _)
  rw [hs]
  simp only [key]
  rw [sum_eq_single (-z) (fun f _ hf => by simp [hf]) (by simp),
    sum_eq_single e (fun g _ hg => by simp [hg]) (by simp)]
  simp

omit [DecidableEq I] in
theorem norm_within {s : Finset I} {t : ℕ} (hs : s.card ≤ t) {e : I → ZMod p} (h : Within s e) :
    hammingNorm e ≤ t :=
  (card_le_card (s := univ.filter (e · ≠ 0)) fun i hi =>
    by_contra fun hn => (mem_filter.mp hi).2 (h i hn)).trans hs

/-- Theorem 3 of Aharonov and Ben-Or, for qudits. Let `C₂ ≤ C₁` be linear codes such that `C₁` and
the dual of `C₂` correct `t` errors. Then the procedure `repair` corrects every noise on any `t`
qudits in the quantum code of the cosets of `C₂` in `C₁`. -/
theorem theorem3 {t : ℕ} (h : C₂ ≤ C₁)
    (h₁ : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set (I → ZMod p)))
    (h₂ : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂.dual : Set (I → ZMod p))) :
    CorrectsNoise (repair C₁ C₂) (cosetCode C₁ C₂) t := by
  refine theorem2 (repair_tp C₁ C₂) ?_ ?_
  · intro s hs e z he hz α hα β hβ
    rw [repair_basic h h₁ h₂ (norm_within hs he) (norm_within hs hz) (norm_within hs he)
      (norm_within hs hz) hα hβ, ite_eq_left rfl]
  · intro s hs e z e' z' he hz he' hz' hn α hα β hβ
    rw [repair_basic h h₁ h₂ (norm_within hs he) (norm_within hs hz) (norm_within hs he')
      (norm_within hs hz') hα hβ, ite_eq_right hn]

/-- The code of Theorem 3 has distance at least `2 t + 1`. -/
theorem cosetCode_distGE {t : ℕ} (h : C₂ ≤ C₁)
    (h₁ : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set (I → ZMod p)))
    (h₂ : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂.dual : Set (I → ZMod p))) :
    QCode.DistGE (X := fun _ : I => ZMod p) (cosetCode C₁ C₂) (2 * t + 1) :=
  (theorem3 h h₁ h₂).distGE (repair_tp C₁ C₂)

/-- The code of Theorem 3 is the CSS code of the library for `C₂` and the dual of `C₁`. -/
theorem cosetCode_eq_codeSpace (h : C₂ ≤ C₁.dual.dual) :
    cosetCode C₁ C₂ = (QuditStabCode.ofCSS h).codeSpace := by
  have hd : C₁.dual ≤ C₂.dual := by
    simpa only [LinearCode.dual_dual] using LinearCode.dual_anti h
  ext ψ
  rw [cosetCode]
  have := GenPauli.fixed_css_iff_mem_span_cosetState (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) (AddChar.map_zero_eq_one _) hd ψ
  rw [LinearCode.dual_dual] at this
  rw [← this]
  exact ⟨fun hψ P hP => hψ P hP.1 hP.2.1 hP.2.2, fun hψ P hx hz hph => hψ P ⟨hx, hz, hph⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- The dimension of the quantum code in Theorem 3. -/
theorem finrank_cosetCode [Finite I] (h : C₂ ≤ C₁) : Module.finrank ℂ (cosetCode C₁ C₂) =
    p ^ (Module.finrank (ZMod p) C₁ - Module.finrank (ZMod p) C₂) := by
  classical
  cases nonempty_fintype I
  let D : Submodule (ZMod p) C₁ := C₂.comap C₁.subtype
  let rep : C₁ ⧸ D → I → ZMod p := fun q => (q.out : C₁)
  let v : C₁ ⧸ D → (I → ZMod p) → ℂ := fun q => LinearCode.cosetState C₂ (rep q)
  have hr (q q' : C₁ ⧸ D) : rep q - rep q' ∈ C₂ ↔ q = q' := by
    have h₀ : q.out - q'.out ∈ D ↔ q = q' := by
      rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_out, Submodule.Quotient.mk_out]
    exact h₀
  have hi : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc q => ?_
    have h₁ := congrFun hc (rep q)
    rw [Finset.sum_apply, sum_eq_single q (fun q' _ hq => ?_) (by simp)] at h₁
    · simpa [v, LinearCode.cosetState_apply] using h₁
    · change c q' • LinearCode.cosetState C₂ (rep q') (rep q) = 0
      rw [LinearCode.cosetState_apply, ite_eq_right fun hm =>
        hq ((hr q q').mp hm).symm, smul_zero]
  have hs : Submodule.span ℂ (Set.range v) = cosetCode C₁ C₂ := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨q, rfl⟩
      exact ⟨rep q, q.out.property, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      let q : C₁ ⧸ D := Submodule.Quotient.mk ⟨a, ha⟩
      have hm : a - rep q ∈ C₂ := by
        have h₀ : (⟨a, ha⟩ : C₁) - q.out ∈ D := by
          rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_out]
        exact h₀
      refine Submodule.subset_span ⟨q, ?_⟩
      have h₁ := LinearCode.cosetState_add_right C₂ (rep q) hm
      rw [add_sub_cancel] at h₁
      exact h₁.symm
  rw [← hs, finrank_span_eq_card hi, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  congr 1
  have h₁ := D.finrank_quotient_add_finrank
  have h₂ : Module.finrank (ZMod p) D = Module.finrank (ZMod p) C₂ :=
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  omega

end

/-!
## Polynomial codes
-/

section

open LinearCode

variable {α : I → ZMod p} {d : ℕ}

/-- The polynomial code of degree `d` at the points `α`: the cosets of the values of polynomials
with constant term zero in the values of all polynomials of degree at most `d`. -/
def polynomialCosets (α : I → ZMod p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) : QCode (I → ZMod p) :=
  cosetCode (reedSolomon α (d + 1)) (lowVanishingCode α h₀ (d + 1) 1)

/-- Theorem 4 of Aharonov and Ben-Or. The polynomial code of degree `d < m` with `m` distinct
nonzero points over `F_p` has dimension `p` and corrects `min ⌊(m - d - 1) / 2⌋ ⌊d / 2⌋` errors. -/
theorem theorem4 (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (hd : d < Fintype.card I) :
    Module.finrank ℂ (polynomialCosets α h₀ d) = p ∧
      CorrectsNoise (repair (reedSolomon α (d + 1)) (lowVanishingCode α h₀ (d + 1) 1))
        (polynomialCosets α h₀ d) (min ((Fintype.card I - d - 1) / 2) (d / 2)) := by
  have hl := lowVanishingCode_le_reedSolomon α h₀ (k₁ := d + 1) (k₂ := 1) (by omega)
  constructor
  · rw [polynomialCosets, finrank_cosetCode hl, finrank_reedSolomon hα hd,
      finrank_lowVanishingCode hα h₀ (by omega), show d + 1 - (d + 1 - 1) = 1 by omega, pow_one]
  · refine theorem3 hl ?_ ?_
    · have h := minDist_reedSolomon hα (k := d + 1) (by omega) hd
      have h₁ : ClassicalCode.minDist (reedSolomon α (d + 1) : Set (I → ZMod p)) =
          ((Fintype.card I - d : ℕ) : ℕ∞) := by
        have h₂ : ((Fintype.card I : ℕ∞) + 1) =
            ((Fintype.card I - d : ℕ) : ℕ∞) + ((d + 1 : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : Fintype.card I + 1 = Fintype.card I - d + (d + 1))
        rw [h₂] at h
        exact WithTop.add_right_cancel (ENat.natCast_ne_top _) h
      rw [h₁]
      exact_mod_cast (by omega)
    · refine (LinearCode.natCast_le_minDist_iff _).mpr fun x hx hn => ?_
      have := le_hammingNorm_of_mem_dual_lowVanishingCode hα hx hn
      omega

/-- The code of Theorem 4 has distance at least `2 t + 1`, for its number `t` of errors. -/
theorem polynomialCosets_distGE (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hd : d < Fintype.card I) :
    QCode.DistGE (X := fun _ : I => ZMod p) (polynomialCosets α h₀ d)
      (2 * min ((Fintype.card I - d - 1) / 2) (d / 2) + 1) :=
  (theorem4 hα h₀ hd).2.distGE (repair_tp _ _)

end

end

end FTQCLean.AharonovBenOr.BasicErrors
