/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.KrausMap.KrausFamilyMixture
import QICLean.ManyBody.Sites.Product.ProductFamily
import FTQCLean.Quantum.Channel.Recovery
import FTQCLean.Stabilizer.Qudit
import QICLean.Channel.KrausMap.KrausFamily

/-!
# From general errors to basic errors

A recovery that corrects and detects the products of bit flips and phase flips on any `t` qudits
corrects every noise on any `t` qudits (`theorem2`). The argument is linear: it holds for every
family of basic errors that spans the operators of the noise (`corrects_noise`). A code in which
some channel corrects every noise on any `t` qudits has distance at least `2 t + 1`
(`CorrectsNoise.distGE`).

Source: Aharonov and Ben-Or, SIAM J. Comput. 38 (2008), Section 3, Theorem 2 and
the definitions before it. The paper states them for qubits and extends them to qudits of prime
dimension in the same section.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.BasicErrors

noncomputable section

/-!
## Any spanning family of errors
-/

section

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Let `R` send `σ e |α⟩⟨β| (σ e')ᴴ` to `|α⟩⟨β|` if `e = e'` and to `0` otherwise, for all `α` and
`β` in the code. Then `R` corrects every noise whose operators are combinations of the `σ e`. The
noise may change the number of qudits. -/
theorem corrects_noise {ι : Type} [Finite ι] [DecidableEq ι] {R : KrausFamily m n}
    (hR : R.IsTP) {C : QCode n} {σ : ι → Matrix m n ℂ}
    (h : ∀ e e', ∀ α ∈ C, ∀ β ∈ C, R.map (σ e * vecMulVec α (star β) * (σ e')ᴴ) =
      if e = e' then vecMulVec α (star β) else 0)
    {N : KrausFamily n m} (hN : N.IsTP) (hs : ∀ i, N.op i ∈ Submodule.span ℂ (Set.range σ))
    {α β : n → ℂ} (hα : α ∈ C) (hβ : β ∈ C) :
    R.map (N.map (vecMulVec α (star β))) = vecMulVec α (star β) := by
  cases nonempty_fintype ι
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hs i)
  let w : ℂ := ∑ i, ∑ e, c i e * star (c i e)
  have hw {α β : n → ℂ} (hα : α ∈ C) (hβ : β ∈ C) :
      R.map (N.map (vecMulVec α (star β))) = w • vecMulVec α (star β) := by
    have h₁ (i : N.Index) : N.op i * vecMulVec α (star β) * (N.op i)ᴴ =
        ∑ e, ∑ e', (c i e * star (c i e')) • (σ e * vecMulVec α (star β) * (σ e')ᴴ) := by
      rw [← hc i, conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
      refine sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_sum]
      refine sum_congr rfl fun e' _ => ?_
      rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
        mul_comm]
    rw [KrausFamily.map_apply N]
    simp only [h₁, map_sum, map_smul, h _ _ α hα β hβ, w, sum_smul]
    simp
  by_cases h₀ : α = 0
  · rw [h₀, zero_vecMulVec, map_zero, map_zero]
  have h₁ := congrArg Matrix.trace (hw hα hα)
  rw [KrausFamily.trace_map hR, KrausFamily.trace_map hN, trace_smul, smul_eq_mul] at h₁
  have h₂ : (vecMulVec α (star α)).trace ≠ 0 := by
    rw [trace_vecMulVec]
    open scoped ComplexOrder in
    exact fun h => h₀ (dotProduct_self_star_eq_zero.mp h)
  have h₃ : w = 1 := mul_right_cancel₀ h₂ (h₁.symm.trans (one_mul _).symm)
  rw [hw hα hβ, h₃, one_smul]

end

/-!
## Bit flips and phase flips
-/

section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

local notation "Wd" => I → ZMod p

/-- The basic error with bit flips `e` and phase flips `z`, the matrix `X^e Z^z`. -/
def basicError (e z : I → ZMod p) : Matrix (I → ZMod p) (I → ZMod p) ℂ :=
  QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)

/-- The words that are zero outside `s`. -/
def Within (s : Finset I) (e : I → ZMod p) : Prop := ∀ i ∉ s, e i = 0

/-- `R` corrects the basic errors of length `t` in `C`. -/
def CorrectsBasic (R : KrausFamily (I → ZMod p) (I → ZMod p)) (C : QCode (I → ZMod p)) (t : ℕ) :
    Prop :=
  ∀ s : Finset I, s.card ≤ t → ∀ e z, Within s e → Within s z → ∀ α ∈ C, ∀ β ∈ C,
    R.map (basicError e z * vecMulVec α (star β) * (basicError e z)ᴴ) = vecMulVec α (star β)

/-- `R` detects the basic errors of length `t` in `C`. -/
def DetectsBasic (R : KrausFamily (I → ZMod p) (I → ZMod p)) (C : QCode (I → ZMod p)) (t : ℕ) :
    Prop :=
  ∀ s : Finset I, s.card ≤ t → ∀ e z e' z', Within s e → Within s z → Within s e' → Within s z' →
    (e, z) ≠ (e', z') → ∀ α ∈ C, ∀ β ∈ C,
      R.map (basicError e z * vecMulVec α (star β) * (basicError e' z')ᴴ) = 0

/-- `R` corrects every noise on any `t` qudits in `C`. -/
def CorrectsNoise (R : KrausFamily (I → ZMod p) (I → ZMod p)) (C : QCode (I → ZMod p)) (t : ℕ) :
    Prop :=
  ∀ s : Finset I, s.card ≤ t → ∀ N : KrausFamily (I → ZMod p) (I → ZMod p), N.IsTP →
    (∀ i, ManyBody.IsSupportedOn (X := fun _ : I => ZMod p) (N.op i) s) → ∀ α ∈ C, ∀ β ∈ C,
      R.map (N.map (vecMulVec α (star β))) = vecMulVec α (star β)

/-- Every operator on the qudits `s` is a combination of the basic errors on `s`. -/
theorem supported_span {s : Finset I} {A : Matrix (I → ZMod p) (I → ZMod p) ℂ}
    (h : ManyBody.IsSupportedOn (X := fun _ : I => ZMod p) A s) :
    A ∈ Submodule.span ℂ (Set.range fun x : {x : Wd × Wd // Within s x.fst ∧ Within s x.snd} =>
      basicError x.val.fst x.val.snd) := by
  change A ∈ Subalgebra.toSubmodule
    (ManyBody.supportedOperators (fun _ : I => ZMod p) s).toSubalgebra at h
  rw [← GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p)] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨P, hP, rfl⟩
  have hs {i : I} (hi : i ∉ s) : P.x i = 0 ∧ P.z i = 0 := by
    simpa [GenPauli.mem_support] using fun h => hi (hP h)
  have he : GenPauli.toMatrix (QuditPauli.phaseChar p) P =
      QuditPauli.phaseChar p P.phase • basicError P.x P.z := by
    ext x y
    change _ = _ * GenPauli.toMatrix (QuditPauli.phaseChar p) _ x y
    rw [GenPauli.toMatrix_apply, GenPauli.toMatrix_apply, AddChar.map_zero_eq_one, one_mul]
    split_ifs <;> simp
  change GenPauli.toMatrix (QuditPauli.phaseChar p) P ∈ _
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨(P.x, P.z), fun i hi => (hs hi).1, fun i hi => (hs hi).2⟩, rfl⟩)

/-- Theorem 2 of Aharonov and Ben-Or, for qudits. If `R` corrects and detects every basic error of
length `t` in the code `C`, it corrects every noise on any `t` qudits in `C`. -/
theorem theorem2 {R : KrausFamily (I → ZMod p) (I → ZMod p)} (hR : R.IsTP)
    {C : QCode (I → ZMod p)} {t : ℕ} (hc : CorrectsBasic R C t) (hd : DetectsBasic R C t) :
    CorrectsNoise R C t := by
  classical
  intro s hs N hN hn α hα β hβ
  refine corrects_noise hR (fun x y α hα β hβ => ?_) hN (fun i => supported_span (hn i)) hα hβ
  split_ifs with h
  · subst h
    exact hc s hs _ _ x.property.1 x.property.2 α hα β hβ
  · exact hd s hs _ _ _ _ x.property.1 x.property.2 y.property.1 y.property.2
      (fun he => h (Subtype.ext he)) α hα β hβ

theorem basicError_supported {s : Finset I} {e z : I → ZMod p} (he : Within s e)
    (hz : Within s z) : ManyBody.IsSupportedOn (X := fun _ : I => ZMod p) (basicError e z) s := by
  change _ ∈ Subalgebra.toSubmodule (ManyBody.supportedOperators (fun _ : I => ZMod p)
      s).toSubalgebra
  rw [← GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p)]
  refine Submodule.subset_span ⟨_, fun i hi => ?_, rfl⟩
  by_contra h
  simp [GenPauli.mem_support, he i h, hz i h] at hi

/-- A code in which some channel corrects every noise on any `t` qudits has distance at least
`2 t + 1`. -/
theorem CorrectsNoise.distGE {R : KrausFamily (I → ZMod p) (I → ZMod p)} (hR : R.IsTP)
    {C : QCode (I → ZMod p)} {t : ℕ} (h : CorrectsNoise R C t) :
    QCode.DistGE (X := fun _ : I => ZMod p) C (2 * t + 1) := by
  rw [QCode.distGE_iff_corrects_siteErrors]
  let 𝓔 : Set (Matrix (I → ZMod p) (I → ZMod p) ℂ) :=
    {E | ∃ s : Finset I, s.card ≤ t ∧ ∃ e z, Within s e ∧ Within s z ∧ E = basicError e z}
  have hs : (ManyBody.weightAtMostOperators (fun _ : I => ZMod p) t : Set (Matrix (I → ZMod p) (I →
      ZMod p) ℂ)) ⊆
      Submodule.span ℂ 𝓔 := by
    refine SetLike.coe_subset_coe.mpr (iSup_le fun s A hA => ?_)
    refine Submodule.span_mono ?_ (supported_span hA)
    rintro _ ⟨x, rfl⟩
    exact ⟨s, s.property, _, _, x.property.1, x.property.2, rfl⟩
  refine (QCode.corrects_span_iff.mpr ?_).mono hs
  obtain ⟨U⟩ := C.nonempty_encoder
  rcases isEmpty_or_nonempty (Fin (Module.finrank ℂ C)) with he | he
  · have hC : C = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using Fin.isEmpty_iff.mp he)
    subst hC
    exact fun E _ F _ => ⟨0, fun ψ hψ φ hφ => by simp [(Submodule.mem_bot ℂ).mp hψ]⟩
  obtain ⟨D, hD, hd⟩ : IsQECC U.toMatrix {(1 : Matrix (I → ZMod p) (I → ZMod p) ℂ)} := by
    refine U.isQECC_iff.mpr ?_
    rintro _ rfl _ rfl
    rw [conjTranspose_one, Matrix.one_mul]
    exact QCode.one_mem_detectable C
  refine U.isQECC_iff.mp ⟨D.comp R, hD.comp hR, ?_⟩
  rintro _ ⟨s, hs, e, z, he, hz, rfl⟩ ψ
  have hm : U.toMatrix *ᵥ ψ ∈ C := U.mulVec_mem ψ
  have hu : (KrausFamily.single (basicError e z)).IsTP :=
    (KrausFamily.isUnitary_single (QuditPauli.toMatrix_mem_unitaryGroup _)).isTP
  have hn := h s hs _ hu (fun _ => basicError_supported he hz) _ hm _ hm
  obtain ⟨c, hc⟩ := hd 1 rfl ψ
  refine ⟨c, ?_⟩
  rw [KrausFamily.map_comp, vecMulVec_mulVec_star]
  rw [KrausFamily.map_single] at hn
  rw [hn, ← hc, one_mulVec]

end

end

end FTQCLean.AharonovBenOr.BasicErrors
