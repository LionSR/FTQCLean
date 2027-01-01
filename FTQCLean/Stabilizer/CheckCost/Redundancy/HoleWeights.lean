/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleHoles
import FTQCLean.Stabilizer.CheckCost.Redundancy.LightBasis

/-!
# Measurement cost at the upper end of a check budget

If only seven addresses are left over after the Hamming ball,
every nonidentity check touches exactly `3n/4` or `3n/4+2` sites.
A basis can attain the lower value on all rows simultaneously.
This gives an exact total-incidence minimum even when redundant
generators are allowed.
-/

open Finset F2.WeightFloor

namespace F2.WeightFloor.GramZero

variable {κ : Type*} [Fintype κ]

/-- The binary Fourier coefficient counts the imbalance across the cut. -/
theorem imbalance (T : Finset (κ → F2)) (a : κ → F2) :
    F2.spectrum T a = (#T : ℤ) - 2 * #(cut T a) := by
  have hh (x : κ → F2) : (-1 : ℤ) ^ (a ⬝ᵥ x).val =
      1 - 2 * (if a ⬝ᵥ x = 1 then 1 else 0) := by
    rcases F2.eq_zero_or_eq_one (a ⬝ᵥ x) with he | he <;> rw [he] <;> decide
  simp only [F2.spectrum, hh, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum,
    sum_boole, cut]

end F2.WeightFloor.GramZero

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → Symp ι F2}

/-- A nonzero row combination has exactly half as many
incidences as there are one-bits on the occupied addresses. -/
theorem Separate.weight_cut [DecidableEq κ] (h : Separate g) {a : κ → F2} (ha : a ≠ 0) :
    4 * Symp.weight (combine g a) + 2 * #(GramZero.cut (syndromes g)ᶜ a) =
      2 ^ Fintype.card κ := by
  have hs : F2.spectrum (syndromes g) a + F2.spectrum (syndromes g)ᶜ a = 0 := by
    rw [F2.spectrum, F2.spectrum, sum_add_sum_compl,
      sum_congr rfl (fun x _ => by rw [dotProduct_comm a x]),
      F2.sum_neg_one_pow_dotProduct, ite_eq_right ha]
  rw [h.spectrum, GramZero.imbalance] at hs
  have hc := card_add_card_compl (syndromes g)
  rw [h.card, Fintype.card_fun, ZMod.card] at hc
  omega

/-- The complement Gram condition leaves only two possible
nonidentity check weights. -/
theorem Separate.seven_weight (h : Separate g) (ho : ∀ j k, form (g j) (g k) = 0)
    (hr : 3 ≤ Fintype.card κ) (he : 2 ^ Fintype.card κ = 3 * Fintype.card ι + 8)
    {v : Symp ι F2} (hv : v ∈ Submodule.span F2 (Set.range g)) (hv0 : v ≠ 0) :
    4 * Symp.weight v = 3 * Fintype.card ι ∨
      4 * Symp.weight v = 3 * Fintype.card ι + 8 := by
  classical
  rw [← range_combine] at hv
  obtain ⟨a, rfl⟩ := hv
  have ha : a ≠ 0 := by rintro rfl; simp at hv0
  have hd := card_add_card_compl (syndromes g)
  rw [h.card, Fintype.card_fun, ZMod.card] at hd
  have hc := (h.gram ho).complement hr
  have := hc.split_size (by simpa using zero_mem_syndromes g) a
  have := hc.even a
  have := h.weight_cut ha
  omega

end Symp.Checks

namespace StabCode

open Symp.Checks

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι}

/-- The two possible weights, for all generators and their
products, including degenerate competitors in the hypotheses. -/
theorem seven_check_weight (hd : S.DistGE 3) (hn : 5 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank = 3 * Fintype.card ι + 8) {v : Symp ι F2} (hv : v ∈ S.hat) (h₀ : v ≠ 0) :
    4 * v.weight = 3 * Fintype.card ι ∨ 4 * v.weight = 3 * Fintype.card ι + 8 := by
  have hp : ¬ S.IsDegenerateFor 1 := fun he => by
    have := degenerate_single_margin hn hd he
    omega
  obtain ⟨N, hN⟩ := S.exists_isBasis
  have hl := (hd.singleFits hn).necessary_rank hn
  rw [hN.isGeneratedBy.hat_eq] at hv
  exact (hN.isGeneratedBy.separate hd hp).seven_weight (fun j k =>
    Symp.mem_dual.mp (S.hat_le_dual (toSymp_mem_hat (hN.isGeneratedBy.mem k))) _
      (toSymp_mem_hat (hN.isGeneratedBy.mem j))) (by rw [Fintype.card_fin]; omega)
    (by simpa) hv h₀

theorem IsBasis.seven_weight (h : S.IsBasis M) (hd : S.DistGE 3) (hn : 5 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank = 3 * Fintype.card ι + 8) (j : κ) :
    4 * (M j).weight = 3 * Fintype.card ι ∨ 4 * (M j).weight = 3 * Fintype.card ι + 8 := by
  have hi := GenPauli.isIndependent_iff.mp h.isIndependent
  exact seven_check_weight hd hn hr (toSymp_mem_hat (h.isGeneratedBy.mem j)) (hi.ne_zero j)

/-- Every check can be made as light as the lightest permissible
check, in a single basis. -/
theorem seven_light_basis (hd : S.DistGE 3) (hn : 5 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank = 3 * Fintype.card ι + 8) :
    ∃ M : Fin S.rank → Pauli ι, S.IsBasis M ∧ ∀ j, 4 * (M j).weight = 3 * Fintype.card ι := by
  have hp : ¬ S.IsDegenerateFor 1 := fun he => by
    have := degenerate_single_margin hn hd he
    omega
  obtain ⟨N, hN, hw⟩ := exists_light_basis hd hp
  exact ⟨N, hN, fun j => (hN.seven_weight hd hn hr j).resolve_right
    (fun he => by have := hw j; omega)⟩

/-- In particular a redundant presentation cannot save total
incidences, even with arbitrary row weights. -/
theorem IsGeneratedBy.seven_cost [Fintype κ] (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hn : 5 ≤ Fintype.card ι) (hr : 2 ^ S.rank = 3 * Fintype.card ι + 8) :
    S.rank * (3 * Fintype.card ι) ≤ 4 * ∑ j, (M j).weight := by
  obtain ⟨e, he, hu⟩ := hm.exists_basis_embedding
  apply le_trans _ (Nat.mul_le_mul_left 4 hu)
  rw [mul_sum]
  calc
    _ = ∑ _j : Fin S.rank, 3 * Fintype.card ι := by simp
    _ ≤ _ := sum_le_sum fun j _ => by
      have := he.seven_weight hd hn hr j
      simp only [Function.comp_apply] at this
      omega

end StabCode
