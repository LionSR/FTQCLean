/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.LocalHamming
import FTQCLean.Stabilizer.Bounds.Counting

/-!
# Puncturing pure stabilizer codes and a hybrid packing bound

Puncturing a check space directly keeps the distance test but can destroy
isotropy. Here we puncture the *dual* and take the dual back. For a pure
code, deleting `s < d` sites saves `2s` check bits, adds `s` logical qubits
and costs at most `s` units of distance. The resulting bound for distance
`2t+s+1` is `4^s V_t(n-s) ≤ 2^r`. In particular it retains the extra unit
of distance in the even case.

This is the symplectic puncturing argument for pure stabilizers
(Calderbank, Rains, Shor and Sloane, *Quantum Error Correction via Codes
over GF(4)*, Theorem 6(b)), together with sphere packing.
-/

open Finset Module

namespace Symp

variable {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K] {d : ℕ}

/-- Loss of weight on dropping a patch. -/
theorem weight_le_card_add_puncture [DecidableEq ι] (W : Finset ι) (v : Symp ι K) :
    weight v ≤ #W + weight (puncture W v) := by
  let e := Equiv.sumCompl (· ∈ W)
  let u := reindex e.symm v
  have h : weight (fst u) ≤ #W := (weight_le_card _).trans_eq (Fintype.card_coe W)
  rw [puncture_eq_snd]
  have he : weight v = weight (fst u) + weight (snd u) := by
    rw [← weight_sumElim, sumElim_fst_snd, weight_reindex]
  rw [he]
  exact Nat.add_le_add_right h _

/-- Removing sites from a space of distance `d + s` preserves its
dimension and leaves distance at least `d`, when `d` is positive. -/
theorem pure_puncture [DecidableEq ι] {V : Submodule K (Symp ι K)} (W : Finset ι) (hd : 0 < d)
    (hp : ∀ v ∈ V, weight v < d + #W → v = 0) :
    finrank K (V.map (puncture W)) = finrank K V ∧
      ∀ y ∈ V.map (puncture W), weight y < d → y = 0 := by
  classical
  have h : ∀ v ∈ V, weight (puncture W v) < d → v = 0 := fun v hv hw =>
    hp _ hv (by have := weight_le_card_add_puncture W v; omega)
  constructor
  · have hz : V ⊓ supported (W : Set ι) = ⊥ := by
      rw [← ker_puncture]
      refine eq_bot_iff.mpr fun v hv => ?_
      change v = 0
      apply h _ hv.1
      rw [LinearMap.mem_ker.mp hv.2, weight_zero]
      exact hd
    have hr := finrank_puncture_add V W
    rw [hz] at hr
    simpa using hr
  · rintro _ ⟨v, hv, rfl⟩ hw
    rw [h _ hv hw, map_zero]

omit [DecidableEq K] in
/-- The dual of the punctured dual is isotropic. -/
theorem isIsotropic_dual_puncture_dual [DecidableEq ι] {U : Submodule K (Symp ι K)}
    (hi : IsIsotropic U) (W : Finset ι) :
    IsIsotropic (dual ((dual U).map (puncture W))) := by
  classical
  rw [isIsotropic_iff_le_dual, dual_dual]
  intro v hv
  have hm : padSites W v ∈ dual (dual U) := by
    refine mem_dual.mpr fun x hx => ?_
    rw [form_padSites]
    exact mem_dual.mp hv _ (Submodule.mem_map_of_mem hx)
  rw [dual_dual] at hm
  exact ⟨_, isIsotropic_iff_le_dual.mp hi hm, puncture_padSites _ _⟩

end Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] {S : StabCode ι} {d t s : ℕ}

/-- **Pure puncturing rule** (Calderbank et al., Theorem 6(b), iterated). Given `s` sites, a pure
`[[n,k,≥d+s]]` gives a pure `[[n-s,k+s,≥d]]`. -/
theorem exists_pure_puncture [DecidableEq ι] (W : Finset ι) (hd : 0 < d)
    (hp : ∀ v ∈ Symp.dual S.hat, Symp.weight v < d + #W → v = 0) :
    ∃ T : StabCode {i // i ∉ W}, T.rank + 2 * #W = S.rank ∧
      T.numLogical = S.numLogical + #W ∧ T.DistGE d ∧
      ∀ y ∈ Symp.dual T.hat, Symp.weight y < d → y = 0 := by
  classical
  obtain ⟨T, hT⟩ := exists_hat_eq (Symp.isIsotropic_dual_puncture_dual S.isIsotropic_hat W)
  have hdT : Symp.dual T.hat = (Symp.dual S.hat).map (Symp.puncture W) := by
    rw [hT, Symp.dual_dual]
  obtain ⟨hr, hp'⟩ := Symp.pure_puncture W hd hp
  rw [← hdT] at hr hp'
  have hc : Fintype.card {i // i ∉ W} = Fintype.card ι - #W := by
    rw [Fintype.card_subtype_compl (· ∈ W), Fintype.card_coe]
  have hw := card_le_univ W
  have hS := S.rank_add_numLogical
  have hT' := T.rank_add_numLogical
  have he : T.rank + 2 * #W = S.rank := by
    have h1 := Symp.finrank_add_finrank_dual S.hat
    have h2 := Symp.finrank_add_finrank_dual T.hat
    unfold rank
    omega
  refine ⟨T, he, by omega, distGE_iff_symp.mpr ?_, hp'⟩
  intro y hy hwt
  rw [hp' y hy hwt]
  exact T.hat.zero_mem

/-- **Hybrid Singleton–Hamming bound for pure binary stabilizers.**
At `t = 0` this gives Singleton. At `s = 0` this gives sphere packing.
At `s = 1` it uses all the information in an even distance. -/
theorem hybrid_packing (hs : s ≤ Fintype.card ι)
    (hp : ∀ v ∈ Symp.dual S.hat, Symp.weight v < (2 * t + 1) + s → v = 0) :
    4 ^ s * QCode.volume t (Fintype.card ι - s) ≤ 2 ^ S.rank := by
  classical
  obtain ⟨W, -, hW⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (show s ≤ #(univ : Finset ι) by rwa [card_univ])
  subst s
  obtain ⟨T, hr, _, hT, hp'⟩ := exists_pure_puncture W (Nat.succ_pos _) hp
  have hnd : ¬ T.IsDegenerateFor t := by
    intro h
    obtain ⟨v, hv, hv0, hw⟩ := exists_small_check h
    exact hv0 (hp' v (T.hat_le_dual hv) (by omega))
  have hh := hamming_bound hT hnd
  rw [← T.rank_add_numLogical, pow_add] at hh
  have hc : Fintype.card {i // i ∉ W} = Fintype.card ι - #W := by
    rw [Fintype.card_subtype_compl (· ∈ W), Fintype.card_coe]
  have ht : QCode.volume t (Fintype.card ι - #W) ≤ 2 ^ T.rank := by
    rw [← hc, QCode.volume]
    simpa only [mul_comm, T.rank_add_numLogical] using
      Nat.le_of_mul_le_mul_right hh (by positivity)
  rw [← hr, pow_add, pow_mul]
  exact (Nat.mul_le_mul_left _ ht).trans_eq (by rw [mul_comm]; rfl)

end StabCode
