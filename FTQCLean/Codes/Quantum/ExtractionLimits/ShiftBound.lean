/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeProjection

/-!
# Exponential bound from shared syndrome shifts

Suppose a pair of output regions and a partition of the inputs have independent
transfer coefficients. Every two dimensions of common syndrome shifts divide the
maximum success probability by two. When the partitions agree on the relevant
normalizers, every dimension gives a factor of two.
-/

open Matrix Matrix.IsHSReflection KrausFamily Pauli LocalCode Finset Module
open scoped Matrix.Norms.Frobenius

namespace TransferTest

variable {ι B I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] {M : B → Pauli ι}
  {U V W : Finset ι} {N : Submodule F2 (Symp ι F2)} {Z X : I → QubitOp ι} {c n : ℕ}

/-- One dimension per sign if the two restrictions agree on the test space,
at most two dimensions per sign in general. -/
theorem Independent.shift_bound (h : Independent X U V W Wᶜ) (hz : Targets M U N Z)
    (hs : N ≤ Symp.supported ((U ∪ V : Finset ι) : Set ι)) (hc : 0 < c)
    (hcost : ∀ v ∈ N, Symp.restrict (U : Set ι) v = Symp.restrict (W : Set ι) v ∨ 2 ≤ c)
    (hr : c * n < finrank F2 (N.map (cutShift M U)) + c) :
    2 ^ n * (∑ i, lineWeight (Z i) (X i)) ≤ ∑ i, ‖X i‖ ^ 2 := by
  induction n generalizing X Z N with
  | zero =>
    rw [pow_zero, one_mul]
    exact sum_le_sum fun _ _ => lineWeight_le _ _
  | succ n ih =>
    let χ (u : Symp ι F2) := Symp.form (Symp.restrict (U : Set ι) u) -
      Symp.form (Symp.restrict (W : Set ι) u)
    have hχ (u) (hu : u ∈ N) : χ u = 0 ∨ 2 ≤ c :=
      (hcost u hu).imp_left fun he => by simp only [χ, he, sub_self]
    rw [Nat.mul_succ] at hr
    obtain ⟨u, hu, hne, N', hsub, hind, hdim⟩ :=
      choose_shift N (cutShift M U) χ hc hχ (by omega)
    let P := herm (Symp.restrict (U : Set ι) u)
    let Q := herm (Symp.restrict (V : Set ι) u)
    let R := herm (Symp.restrict (W : Set ι) u)
    have hp : (toMatrix P).IsSupportedOn U := supported_restriction _ _
    have hq : (toMatrix Q).IsSupportedOn V := supported_restriction _ _
    have hfull : (P * Q).toSymp = u := by
      simp only [P, Q, GenPauli.toSymp_mul, toSymp_herm]
      exact (eq_restrict_add_restrict h.output (Set.Subset.refl _) (hs hu)).symm
    have he : (toMatrix (P * Q)).IsHermitian := by
      rw [Matrix.IsHermitian, map_mul, conjTranspose_mul, (isHermitian_toMatrix_herm _).eq,
        (isHermitian_toMatrix_herm _).eq, hp.commute_of_disjoint hq h.output]
    have hsplit := split_matrix W he
    rw [hfull] at hsplit
    obtain ⟨S, hrs, hss, hrH, hr2, hsH, hs2, heq⟩ := hsplit
    let A := twoSided (toMatrix P) (toMatrix R)
    let D := twoSided (toMatrix Q) S
    have ha : IsHSReflection A := reflection_twoSided (isHermitian_toMatrix_herm _)
      (toMatrix_mul_self_of_isHermitian (isHermitian_herm _)) hrH hr2
    have hb : IsHSReflection D := reflection_twoSided (isHermitian_toMatrix_herm _)
      (toMatrix_mul_self_of_isHermitian (isHermitian_herm _)) hsH hs2
    have hl : Local U W A := ⟨_, _, hp, hrs, rfl⟩
    have ht : Local V Wᶜ D := ⟨_, _, hq, hss, rfl⟩
    have hequal (i : I) : A (Z i) = D (Z i) := by
      have hf : A (D (Z i)) = Z i := by
        change (A.comp D) (Z i) = _
        rw [show A.comp D = twoSided (toMatrix (P * Q)) (toMatrix (P * Q)) from by
          unfold A D
          rw [← twoSided_mul, ← map_mul, heq]]
        exact hz.fixed _ (hfull.symm ▸ hu) i
      exact (congrArg A hf.symm).trans (ha.inv _)
    have hpu : syndrome M P = cutShift M U u := (cutShift_eq _ _ _).symm
    have ho (i : I) : hsPair (Z i) (A (Z i)) = 0 :=
      hz.orthogonal u hu hne P hpu (toMatrix R) i
    have hcomm (v) (hv : v ∈ N') : Symp.form P.toSymp v = Symp.form R.toSymp v := by
      simp only [P, R, toSymp_herm]
      exact sub_eq_zero.mp (hind v hv).2
    have hne' := fun v hv => (hind v hv).1
    have hz₁ := hz.keep hu hsub hne' hpu ha hcomm
    have hz₂ : Targets M U N' (keep (-A) Z) := by
      unfold A
      rw [neg_action]
      exact hz.keep hu hsub hne' ((syndrome_neg M P).trans hpu)
        (by rw [← neg_action]; exact ha.neg) (by rwa [GenPauli.toSymp_neg])
    have hcost' := fun v (hv : v ∈ N') => hcost v (hsub hv)
    have hr' : c * n < finrank F2 (N'.map (cutShift M U)) + c := by omega
    rw [pow_succ']
    exact ha.double_bound hb (hl.commute ht h.output h.input) Z X hequal ho
      (h.moment_product ha hb hl ht) (by positivity)
      (ih (h.block ha hb hl ht) hz₁ (hsub.trans hs) hcost' hr')
      (ih (h.block ha.neg hb.neg hl.neg ht.neg) hz₂ (hsub.trans hs) hcost' hr')

end TransferTest

open TransferTest

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {M : B → Pauli ι} {C : StabCode ι}
  {K : KrausFamily (ι → F2) (ι → F2)} {U V W : Finset ι} {r c n : ℕ}

/-- A normalized transfer identity supplies the unnormalized identity needed
when we later condition on one or more local filters. -/
theorem TransferTest.independent_of_factor (hK : K.IsTP) (hd : Disjoint U V)
    (hf : ∀ ⦃P Q R T : QubitOp ι⦄, P.IsSupportedOn U → Q.IsSupportedOn V →
      R.IsSupportedOn W → T.IsSupportedOn Wᶜ →
      (Fintype.card (ι → F2) : ℂ) * K.transfer (P * Q) (R * T) =
        K.transfer P R * K.transfer Q T) : Independent K.op U V W Wᶜ where
  output := hd
  input := disjoint_compl_right
  factor A D ha hb := by
    obtain ⟨P, R, hp, hr, rfl⟩ := ha
    obtain ⟨Q, T, hq, ht, rfl⟩ := hb
    rw [coefficient_id, hK.sum_sq_norm, Complex.ofReal_natCast, ← twoSided_mul,
      ← transfer_eq_coefficient, ← transfer_eq_coefficient, ← transfer_eq_coefficient]
    exact hf hp hq hr ht

/-- For a cut with independent transfer coefficients, `c = 1` suffices if both
cuts restrict each supported normalizer identically. Otherwise `c = 2` suffices. -/
theorem StabCode.IsGeneratedBy.independent_score (hM : C.IsGeneratedBy M)
    (hK : K.IsTP) (hi : Independent K.op U V W Wᶜ) (hc : 0 < c)
    (hcost : ∀ v ∈ normalizersOn C (U ∪ V),
      Symp.restrict (U : Set ι) v = Symp.restrict (W : Set ι) v ∨ 2 ≤ c)
    (hr : c * n < shiftRank C M U V + c) (report : K.Index → B → F2) :
    2 ^ n * (K.instrumentScore fun i => (syndromeSpace M (report i)).projMatrix) ≤ 1 := by
  have hz := syndrome_targets hM
    (show normalizersOn C (U ∪ V) ≤ Symp.dual C.hat from inf_le_left) U report
  have h := hi.shift_bound hz inf_le_right hc hcost hr
  rw [hK.sum_sq_norm] at h
  rw [instrumentScore, ← mul_div_assoc, div_le_one (by positivity)]
  exact h

/-- **Exponential suppression.** Each pair of independent shared syndrome shifts
forces one more binary penalty. The same bound includes the last unpaired shift. -/
theorem StabCode.IsGeneratedBy.shift_score (hM : C.IsGeneratedBy M) (hK : K.IsTP)
    {dist : ι → ι → ℕ} (hf : K.FactorsAt dist r) (hd : Disjoint U V)
    (he : IsSeparated dist r U V) (hr : 2 * n ≤ shiftRank C M U V + 1)
    (report : K.Index → B → F2) :
    2 ^ n * (K.instrumentScore fun i => (syndromeSpace M (report i)).projMatrix) ≤ 1 := by
  obtain ⟨W, hw⟩ := hf he
  exact hM.independent_score hK (independent_of_factor hK hd hw) (c := 2) (by decide)
    (fun _ _ => Or.inr le_rfl) (by omega) report
