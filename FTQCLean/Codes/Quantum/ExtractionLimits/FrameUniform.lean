/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameParity
import FTQCLean.Classical.CharacterSum

/-!
# Uniform byproduct bits as an identity of instruments

A linear section of the shared syndrome space picks independent frame
parities. The joint corrected operation for any one value of these bits
is exactly the ideal operation divided by two to the power of the shift rank.
No assumption is made about the input state, the decoder, or the number of
hidden Kraus operators.
-/

open Matrix Finset Pauli LocalCode

/-- Fourier inversion for a vector-valued measure with no nonconstant binary
Fourier coefficients. -/
theorem F2.uniform_of_parities {I O W : Type} [Fintype O]
    [AddCommMonoid W] [Module ℂ W] (A : Finset I) (b : I → O → F2) (w : I → W)
    (h : ∀ x : O → F2, x ≠ 0 → (∑ i ∈ A, (-1 : ℂ) ^ (x ⬝ᵥ b i).val • w i) = 0)
    (y : O → F2) :
    (2 : ℂ) ^ Fintype.card O • (∑ i ∈ A with b i = y, w i) = ∑ i ∈ A, w i := by
  classical
  calc
    _ = ∑ x : O → F2, (-1 : ℂ) ^ (x ⬝ᵥ y).val •
        (∑ i ∈ A, (-1 : ℂ) ^ (x ⬝ᵥ b i).val • w i) := by
      simp only [smul_sum, smul_smul, ← F2.neg_one_pow_val_add, ← dotProduct_add]
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, F2.sum_neg_one_pow_dotProduct]
      by_cases hby : b i = y
      · simp [hby, F2.vec_add_self]
      simp [F2.vec_add_eq_zero_iff, hby, Ne.symm hby]
    _ = _ := by
      rw [sum_eq_single_of_mem 0 (mem_univ _) (fun x _ hx => by rw [h x hx, smul_zero])]
      simp

namespace LocalCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι]

/-- Independent normalizers dual to a choice of basis for the shared syndrome
space. Only linear combinations with nonzero coefficients are tested. -/
theorem exists_shift_section (C : StabCode ι) (M : B → Pauli ι) (U V : Finset ι) :
    ∃ L : (Fin (shiftRank C M U V) → F2) →ₗ[F2] Symp ι F2,
      (∀ x, L x ∈ normalizersOn C (U ∪ V)) ∧ ∀ x, x ≠ 0 → cutShift M U (L x) ≠ 0 := by
  let N := normalizersOn C (U ∪ V)
  let R := N.map (cutShift M U)
  let f : N →ₗ[F2] R :=
    ((cutShift M U).domRestrict N).codRestrict R fun v => Submodule.mem_map_of_mem v.property
  have hf : LinearMap.range f = ⊤ := by
    refine eq_top_iff.mpr fun ⟨y, hy⟩ _ => ?_
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f hf
  let e := (Module.finBasis F2 R).equivFun.symm
  refine ⟨N.subtype ∘ₗ g ∘ₗ e.toLinearMap, fun x => (g (e x)).property, ?_⟩
  intro x hx hn
  have he : f (g (e x)) = e x := LinearMap.congr_fun hg (e x)
  apply hx
  apply e.injective
  exact he.symm.trans ((Subtype.ext hn).trans e.map_zero.symm)

end LocalCode

namespace KrausFamily.IsFramed

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [DecidableEq (B → F2)]
  {K : KrausFamily (ι → F2) (ι → F2)} {M : B → Pauli ι}
  {s : K.Index → B → F2} {F : K.Index → Pauli ι}

private theorem corrected_sum (h : K.IsFramed M s F) (y : B → F2) (A : K.Index → Prop)
    [DecidablePred A] (hA : ∀ i, A i → s i = y) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    ((K.unframe F).restrict A).map ρ =
      (∑ i ∈ univ.filter A, (K.op i)ᴴ * K.op i) * ρ * (syndromeSpace M y).projMatrix := by
  rw [KrausFamily.map_apply, sum_subtype _ (p := A) (by simp), Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  exact (h.corrected i.val ρ).trans (by rw [hA i.val i.property])

/-- There exists a single linear readout of the symplectic frame giving
`shiftRank` independent unbiased bits in every sector. The identity is for
the whole corrected quantum operation, so correlations with a reference
are included. Neither the decoder nor the frame itself has to be linear. -/
theorem uniform {C : StabCode ι} (hM : C.IsGeneratedBy M) (h : K.IsFramed M s F)
    {dist : ι → ι → ℕ} {r : ℕ} (hf : K.FactorsAt dist r)
    {U V : Finset ι} (hd : Disjoint U V) (he : IsSeparated dist r U V) :
    ∃ b : Symp ι F2 →ₗ[F2] (Fin (shiftRank C M U V) → F2), ∀ y z,
      (2 : ℂ) ^ shiftRank C M U V •
        ((K.unframe F).restrict (fun i : K.Index => s i = y ∧ b (F i).toSymp = z)).map =
          (KrausFamily.single (syndromeSpace M y).projMatrix).map := by
  obtain ⟨L, hL, hn⟩ := exists_shift_section C M U V
  let b := LinearMap.pi fun j => Symp.form (L (Pi.single j 1))
  have hb (x) (v : Symp ι F2) : x ⬝ᵥ b v = Symp.form (L x) v := by
    let g := (Symp.form.flip v).comp L
    have hg := congrArg (fun u => g u) (pi_eq_sum_univ' x)
    simp only [map_sum, map_smul, smul_eq_mul] at hg
    exact hg.symm
  refine ⟨b, fun y z => ?_⟩
  let A := univ.filter fun i => s i = y
  have hzero (x) (hx : x ≠ 0) :
      (∑ i ∈ A, (-1 : ℂ) ^ (x ⬝ᵥ b (F i).toSymp).val • ((K.op i)ᴴ * K.op i)) = 0 := by
    simpa only [hb, AddChar.compAddMonoidHom_apply, phaseChar_toPhase] using
      h.parity hM hf hd he (hL x) (hn x hx) y
  have hu := F2.uniform_of_parities A (fun i => b (F i).toSymp)
    (fun i => (K.op i)ᴴ * K.op i) hzero z
  unfold A at hu
  rw [Fintype.card_fin, filter_filter] at hu
  rw [← h y]
  refine LinearMap.ext fun ρ => ?_
  rw [LinearMap.smul_apply, h.corrected_sum y _ (fun _ hi => hi.1),
    h.corrected_sum y _ (fun _ hi => hi), ← Matrix.smul_mul, ← Matrix.smul_mul, hu]

end KrausFamily.IsFramed
