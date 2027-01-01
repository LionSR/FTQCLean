/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameOrbit
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameUniform

/-!
# Two complementary costs of a separated syndrome space

Let `r` be the shared syndrome rank. If `ℓ` directions have unitary
pullback, they force a loss of `2^ℓ` in the score. The remaining
directions force a loss of `2^(r-ℓ)` for any one reported outcome.
The same integer `ℓ` works for all decoders and all frames.
-/

open Matrix Finset Pauli LocalCode

namespace KrausFamily

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {M : B → Pauli ι}
  {C : StabCode ι} {K : KrausFamily (ι → F2) (ι → F2)}
  {dist : ι → ι → ℕ} {w : ℕ} {U V : Finset ι}

private theorem SharpOnPaulis.vanish (hs : K.SharpOnPaulis) (h : K.IsTP)
    (hf : K.FactorsAt dist w) (hd : Disjoint U V) (he : IsSeparated dist w U V)
    {E : Pauli ι} (hv : E.toSymp ∈ Symp.supported ((U ∪ V : Finset ι) : Set ι))
    (hn : cutShift M U E.toSymp ∉ h.unitaryShifts M U) :
    K.adjoint.map (toMatrix E) = 0 := by
  let P := herm (Symp.restrict (U : Set ι) E.toSymp)
  let Q := P⁻¹ * E
  have hp : (toMatrix P).IsSupportedOn U := supported_restriction _ _
  have hq : (toMatrix Q).IsSupportedOn V := by
    apply (isSupportedOn_toMatrix _).mono
    have hqv : Q.toSymp = Symp.restrict (V : Set ι) E.toSymp := by
      unfold Q
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, toSymp_herm]
      exact neg_add_eq_iff_eq_add.mpr (eq_restrict_add_restrict hd (Set.Subset.refl _) hv)
    rw [GenPauli.support_def, hqv]
    exact Symp.mem_supported_iff.mp (Symp.restrict_mem_supported _ _)
  have hz : K.adjoint.map (toMatrix P) = 0 := by
    by_contra hn'
    exact hn (h.mem_unitaryShifts.mpr ⟨P, (cutShift_eq _ _ _).symm, hp, hs P hn'⟩)
  have ho := hf.adjoint_mul_zero he hp hq hz
  rwa [← map_mul, show P * Q = E from mul_inv_cancel_left P E] at ho

/-- **Complementary bounds for framed extraction.** The first bound
allows a separate label for every Kraus operator. The second tests one
fixed target against the entire unconditioned channel. -/
theorem SharpOnPaulis.cut_orbit (hs : K.SharpOnPaulis) (h : K.IsTP)
    (hM : C.IsGeneratedBy M) (hf : K.FactorsAt dist w)
    (hd : Disjoint U V) (he : IsSeparated dist w U V) :
    ∃ ℓ ≤ shiftRank C M U V,
      (∀ (s : K.Index → B → F2) (F : K.Index → Pauli ι),
        2 ^ ℓ * (K.instrumentScore fun i => frameLine M (s i) (F i)) ≤ 1) ∧
      (∀ (s : B → F2) (F : Pauli ι),
        2 ^ shiftRank C M U V * (∑ i, lineWeight (frameLine M s F) (K.op i)) ≤
          (2 : ℝ) ^ ℓ * 2 ^ C.numLogical) := by
  classical
  obtain ⟨L, hL, hn⟩ := exists_shift_section C M U V
  let H := Fin (shiftRank C M U V) → F2
  let T := (cutShift M U).comp L
  let D := (h.unitaryShifts M U).comap T
  let ℓ := Module.finrank F2 D
  let e : D ↪ H := ⟨D.subtype, D.subtype_injective⟩
  have hi : Function.Injective T :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => by_contra fun hn' => hn x hn' hx)
  have hc : Fintype.card D = 2 ^ ℓ := by rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using D.finrank_le
  · intro s F
    have hb := h.unitary_shift_bound hM.isHermitian (T ∘ e) (hi.comp e.injective)
      (U := U) (fun x => x.property) s F
    rwa [hc, Nat.cast_pow, Nat.cast_ofNat] at hb
  intro s F
  let E := fun x => herm (L x)
  have hE (x) : syndrome M (E x) = 0 := by
    rw [hM.syndrome_eq_zero_iff, StabCode.mem_normalizer_iff_toSymp, toSymp_herm]
    exact (hL x).1
  let G (x : H) := univ.map (e.trans (Equiv.addLeft x).toEmbedding)
  have ha (x) : (G x).card = 2 ^ ℓ := by simp only [G, card_map, card_univ, hc]
  have ht (x) : (F * E x * F⁻¹).toSymp = L x := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_inv,
      add_right_comm, add_neg_cancel, zero_add, toSymp_herm]
  have hz (x y) (hy : y ∉ G x) :
      K.adjoint.map ((toMatrix (F * E x * F⁻¹))ᴴ * toMatrix (F * E y * F⁻¹)) = 0 := by
    have hv : ((F * E x * F⁻¹)⁻¹ * (F * E y * F⁻¹)).toSymp = L (-x + y) := by
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, ht, ht, map_add, map_neg]
    rw [conjTranspose_toMatrix, ← map_mul]
    refine hs.vanish h hf hd he (M := M) (hv.symm ▸ (hL _).2) ?_
    rw [hv]
    intro hd'
    apply hy
    refine mem_map.mpr ⟨⟨-x + y, hd'⟩, mem_univ _, ?_⟩
    exact add_neg_cancel_left x y
  have hb := h.frame_orbit hM s F E hE G ha hz
  rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    at hb

end KrausFamily
