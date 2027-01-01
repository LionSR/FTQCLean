/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.AccessPair
import FTQCLean.ForMathlib.Combinatorics.DisjointShell

/-!
# Finite error lower bounds for the quantum erasure channel

For each number of erasures, average the two-decoder inequality over
pairs of patterns whose union is as large as possible. In particular,
when at least one qubit is encoded, the infidelity is at least a quarter
of the probability that the erasure count exceeds half the redundancy.
This statement applies to all quantum codes, with no assumption on
the error-correction method or code algebra.
-/

open Finset

namespace Capacity

namespace Access

variable {ι α K : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  [DecidableEq α] [Fintype K] [DecidableEq K] [Nonempty K]

omit [DecidableEq α] in
theorem common_card (L R : Finset ι) :
    Fintype.card (Part (fun _ => α) (fun i => i ∉ L ∧ i ∉ R)) =
      Fintype.card α ^ (Fintype.card ι - (L ∪ R).card) := by
  change Fintype.card ({i // i ∉ L ∧ i ∉ R} → α) = _
  rw [Fintype.card_fun,Fintype.card_subtype,← card_compl]
  have h : univ.filter (fun i => i ∉ L ∧ i ∉ R) = (L ∪ R)ᶜ := by
    ext
    simp
  rw [h]

/-- Finite-error Singleton inequality on two specified erasure patterns. -/
theorem pair {enc : KrausFamily K (ι → α)} (he : enc.IsTP) (L R : Finset ι)
    {D : KrausFamily (Part (fun _ : ι => α) (fun i => i ∉ L)) K} (hd : D.IsTP)
    {E : KrausFamily (Part (fun _ : ι => α) (fun i => i ∉ R)) K} (hf : E.IsTP) :
    score (X := fun _ => α) enc L D + score (X := fun _ => α) enc R E ≤ 1 +
      (Fintype.card α : ℝ) ^ (Fintype.card ι - (L ∪ R).card) / Fintype.card K := by
  have h := @score_add_le ι K _ _ _ _ _ (fun _ => α) (fun _ => inferInstance)
    (fun _ => inferInstance) enc he L R D hd E hf
  rw [common_card,Nat.cast_pow] at h
  exact h

end Access

variable {α : Type} [Fintype α] [DecidableEq α] {p : ℝ} {n M k : ℕ}

/-- Loss forced by a layer of `t` erased sites. -/
noncomputable def erasureFloor (d n M t : ℕ) : ℝ :=
  max 0 ((1 - (d : ℝ) ^ (n - 2 * t) / M) / 2)

/-- **Weighted finite converse.** This improves the uniform quarter bound
beyond the first excess erasure by pricing the entire excess over redundancy. -/
theorem CapacityCode.erasureFloor_le (C : CapacityCode (erasureChannel α p) n M)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ S : Finset (Fin n), erasureWeight p S * erasureFloor (Fintype.card α) n M S.card ≤
      1 - C.fidelity := by
  have : Nonempty (Fin M) := C.isTP_dec.nonempty_target
  let g (S : Finset (Fin n)) := Access.score (X := fun _ => α) C.enc S (Access.restrict C.dec S)
  let u (t : ℕ) := erasureFloor (Fintype.card α) n M t
  have ha : ∀ S, g S ≤ 1 := fun S => Access.score_le_one (X := fun _ => α)
    C.isTP_enc S (Access.restrict_isTP C.isTP_dec S)
  have h : 0 ≤ ∑ S, erasureWeight p S * (1 - g S - u S.card) := by
    apply DisjointShell.total
    intro L R hL hR
    rw [Fintype.card_fin] at hR
    have he : erasureWeight p R = erasureWeight p L := by rw [erasureWeight_eq,
      erasureWeight_eq,hL]
    rw [he,← hL,← mul_add]
    refine mul_nonneg (erasureWeight_nonneg hp hp' L) ?_
    have hh := Access.pair (α := α) (enc := C.enc) C.isTP_enc L R
      (Access.restrict_isTP C.isTP_dec L)
      (Access.restrict_isTP C.isTP_dec R)
    rw [Fintype.card_fin,Fintype.card_fin,hR,show n - min (2*L.card) n = n - 2*L.card by
      omega] at hh
    change g L + g R ≤ _ at hh
    simp only [u,erasureFloor,max_def]
    split <;> linarith [ha L,ha R]
  simp only [mul_sub,mul_one,sum_sub_distrib,sum_erasureWeight] at h
  rw [Access.fidelity_eq hp hp']
  exact sub_nonneg.mp h

/-- If `2t+k>n`, the jointly visible dimension can be chosen
at most half the logical dimension. -/
theorem erasureFloor_quarter (hk : 1 ≤ k) {t : ℕ} (ht : n < 2 * t + k) :
    1 / 4 ≤ erasureFloor 2 n (2 ^ k) t := by
  have he : (2 : ℝ) ^ (n - 2 * t) * 2 ≤ 2 ^ k := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [erasureFloor,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (le_max_right _ _)
  have ha : (2 : ℝ) ^ (n - 2 * t) / 2 ^ k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact he
  linarith

/-- **All qubit codes pay for the binomial tail.** This is the same
half-redundancy cutoff as in random stabilizer achievability. -/
theorem CapacityCode.erasure_tail_le (C : CapacityCode (erasureChannel F2 p) n (2 ^ k))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 1 ≤ k) :
    ∑ S : Finset (Fin n) with n < 2 * S.card + k, erasureWeight p S ≤
      4 * (1 - C.fidelity) := by
  have h := C.erasureFloor_le hp hp'
  rw [show Fintype.card F2 = 2 from ZMod.card _] at h
  have ht : (∑ S : Finset (Fin n) with n < 2 * S.card + k, erasureWeight p S) * (1/4) ≤
      1 - C.fidelity := by
    rw [sum_mul]
    refine le_trans ?_ h
    refine (sum_le_sum fun S hs => mul_le_mul_of_nonneg_left
      (erasureFloor_quarter hk (mem_filter.mp hs).2) (erasureWeight_nonneg hp hp' S)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ =>
      mul_nonneg (erasureWeight_nonneg hp hp' S) (le_max_left _ _)
  linarith

end Capacity
