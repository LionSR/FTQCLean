/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodAmplitudes

/-!
# Amplitudes of fault paths with a set of forced faults

`PeriodAmplitudes.Amplitudes A p K W f` says that the operator `W` of a noise period is a sum
over fault paths `Φ ⊆ A`, and that the paths containing `Q` have a sum of norm at most `p ^ #Q`.
Here some locations, a set `F`, may carry noise of **any** strength. Their fault paths are summed
out: they are faulty in every path, and the bound is only asked for sets `Q ⊆ A` of the other
locations.

This is the form needed for noise whose strength is itself random, for example a classical field
that is large at a few places (`docs/research/baths/quantum_dephasing_bath.md`): for a given value
of the field the large places are forced faults, and the others have a small rate.

## Main definitions

* `ForcedAmplitudes A F p K W f`: the fault paths range over `A`, every amplitude may have errors at
  the locations `F` in addition, and only sets `Q ⊆ A` need the bound `p ^ #Q`.

## Main statements

* `Amplitudes.toForced`: an ordinary family is one with no forced locations.
* `ForcedAmplitudes.sumOut`: **a period with any rate on `F`, followed by a period with the rate
  `p` on a disjoint set `A`, is a family with forced faults at `F` and the rate `p` on `A`.** The
  first period is summed over all its fault paths: it preserves norms, and that is all that is used.
* `ForcedAmplitudes.mul`: periods on disjoint sets of locations compose, and the forced sets add up.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies
open scoped Kronecker

namespace PeriodAmplitudes

variable {S X E : Type} [Fintype S] [DecidableEq S] [Zero X] [DecidableEq X] [Fintype E]
  [DecidableEq E] {n m l : Type} [Fintype n] [Fintype m] [Fintype l]

omit [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] [Fintype n] [Fintype m] in
theorem faultSpan_mono {f : (S → X → ℂ) → Matrix n m ℂ} {Φ Ψ : Finset S} (h : Φ ⊆ Ψ) :
    faultSpan E f Φ ≤ faultSpan E f Ψ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨ω, B, hω, rfl⟩
  exact ⟨ω, B, fun s hs => hω s fun h' => hs (h h'), rfl⟩

variable {R R' : Type} [Fintype R] [Fintype R']

/-- **Amplitudes with forced faults.** The fault paths `Φ` range over the subsets of `A`; every
amplitude may contain errors at the locations of `F` in addition to those of `Φ`; and the sums over
the paths that contain `Q` are bounded by `p ^ #Q` for the sets `Q ⊆ A`. -/
structure ForcedAmplitudes (A F : Finset S) (p : ℝ) (K : Finset S → R → Matrix (n × E) (m × E) ℂ)
    (W : R → Matrix (n × E) (m × E) ℂ) (f : R → (S → X → ℂ) → Matrix n m ℂ) : Prop where
  depends : ∀ r, DependsOn (A ∪ F) (f r)
  inter : ∀ Φ, K (Φ ∩ A) = K Φ
  mem : ∀ Φ r, K Φ r ∈ faultSpan E (f r) (Φ ∩ A ∪ F)
  bounded : ∀ Q ⊆ A, Bounded (p ^ #Q) fun r => ∑ Φ ∈ A.powerset with Q ⊆ Φ, K Φ r
  total : ∀ r, ∑ Φ ∈ A.powerset, K Φ r = W r
  preserves : Preserves W

omit [Fintype S] [DecidableEq E] in
/-- An ordinary family has no forced locations. -/
theorem Amplitudes.toForced {A : Finset S} {p : ℝ} {K : Finset S → R → Matrix (n × E) (m × E) ℂ}
    {W : R → Matrix (n × E) (m × E) ℂ} {f : R → (S → X → ℂ) → Matrix n m ℂ}
    (h : Amplitudes A p K W f) : ForcedAmplitudes A ∅ p K W f where
  depends r := by rw [union_empty]; exact h.depends r
  inter := h.inter
  mem Φ r := by rw [union_empty]; exact h.mem Φ r
  bounded := h.bounded
  total := h.total
  preserves := h.preserves

omit [Fintype S] [DecidableEq E] in
/-- **Summing out a period on the forced locations.** A period on `F` with any rate, followed by a
period on a disjoint set `A` with the rate `p`. -/
theorem ForcedAmplitudes.sumOut {A F : Finset S} (hd : Disjoint F A) {p p' : ℝ}
    {KF : Finset S → R → Matrix (n × E) (m × E) ℂ} {WF : R → Matrix (n × E) (m × E) ℂ}
    {fF : R → (S → X → ℂ) → Matrix n m ℂ}
    {KA : Finset S → R' → Matrix (m × E) (l × E) ℂ} {WA : R' → Matrix (m × E) (l × E) ℂ}
    {fA : R' → (S → X → ℂ) → Matrix m l ℂ}
    (hF : Amplitudes F p' KF WF fF) (hA : Amplitudes A p KA WA fA) :
    ForcedAmplitudes A F p (fun Φ (q : R × R') => WF q.1 * KA Φ q.2) (fun q => WF q.1 * WA q.2)
      fun q v => fF q.1 v * fA q.2 v where
  depends q := by rw [union_comm]; exact (hF.depends q.1).mul (hA.depends q.2)
  inter Φ := by funext q; rw [hA.inter]
  mem Φ q := by
    have hWF : WF q.1 ∈ faultSpan E (fF q.1) ((Φ ∩ A ∪ F) ∩ F) := by
      have e : (Φ ∩ A ∪ F) ∩ F = F := inter_eq_right.2 subset_union_right
      rw [e, ← hF.total q.1]
      exact Submodule.sum_mem _ fun Ψ _ =>
        faultSpan_mono inter_subset_right (hF.mem Ψ q.1)
    have hKA : KA Φ q.2 ∈ faultSpan E (fA q.2) ((Φ ∩ A ∪ F) ∩ A) := by
      have e : (Φ ∩ A ∪ F) ∩ A = Φ ∩ A := by
        rw [union_inter_distrib_right, inter_assoc, inter_self,
          disjoint_iff_inter_eq_empty.1 hd, union_empty]
      rw [e]; exact hA.mem Φ q.2
    exact mul_mem_faultSpan hd (hF.depends q.1) (hA.depends q.2) hWF hKA
  bounded Q hQ := by
    have h := (hF.preserves.bounded).comp (hA.bounded Q hQ)
    rw [one_mul] at h
    refine (funext fun q : R × R' => ?_ : (fun q : R × R' =>
      ∑ Φ ∈ A.powerset with Q ⊆ Φ, WF q.1 * KA Φ q.2) = _) ▸ h
    rw [Matrix.mul_sum]
  total q := by rw [← Matrix.mul_sum, hA.total]
  preserves := hF.preserves.comp hA.preserves

omit [Fintype S] [DecidableEq E] in
/-- **Periods with disjoint locations compose**; the forced sets add up. -/
theorem ForcedAmplitudes.mul {A F A' F' : Finset S} (hd : Disjoint (A ∪ F) (A' ∪ F')) {p : ℝ}
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {f : R → (S → X → ℂ) → Matrix n m ℂ}
    {K' : Finset S → R' → Matrix (m × E) (l × E) ℂ} {g : R' → (S → X → ℂ) → Matrix m l ℂ}
    {W : R → Matrix (n × E) (m × E) ℂ} {W' : R' → Matrix (m × E) (l × E) ℂ}
    (h : ForcedAmplitudes A F p K W f) (h' : ForcedAmplitudes A' F' p K' W' g) :
    ForcedAmplitudes (A ∪ A') (F ∪ F') p (fun Φ (q : R × R') => K Φ q.1 * K' Φ q.2)
      (fun q => W q.1 * W' q.2) fun q v => f q.1 v * g q.2 v := by
  have hdA : Disjoint A A' := hd.mono subset_union_left subset_union_left
  have key : ∀ Q ⊆ A ∪ A', ∀ q : R × R',
      ∑ Φ ∈ (A ∪ A').powerset with Q ⊆ Φ, K Φ q.1 * K' Φ q.2 =
        (∑ Φ ∈ A.powerset with Q ∩ A ⊆ Φ, K Φ q.1) *
          ∑ Φ ∈ A'.powerset with Q ∩ A' ⊆ Φ, K' Φ q.2 := by
    intro Q hQ q
    rw [Matrix.sum_mul, sum_congr rfl fun Φ _ => Matrix.mul_sum _ _ _,
      ← sum_powerset_disjoint hdA hQ fun Φ Φ' => K Φ q.1 * K' Φ' q.2]
    exact sum_congr rfl fun Φ _ => by rw [h.inter, h'.inter]
  refine ⟨fun q => ?_, fun Φ => ?_, fun Φ q => ?_, fun Q hQ => ?_, fun q => ?_,
    h.preserves.comp h'.preserves⟩
  · have e : A ∪ A' ∪ (F ∪ F') = (A ∪ F) ∪ (A' ∪ F') := by
      ext s; simp only [mem_union]; tauto
    rw [e]; exact (h.depends q.1).mul (h'.depends q.2)
  · funext q
    have e1 : Φ ∩ (A ∪ A') ∩ A = Φ ∩ A := by rw [inter_assoc, union_inter_cancel_left]
    have e2 : Φ ∩ (A ∪ A') ∩ A' = Φ ∩ A' := by rw [inter_assoc, union_inter_cancel_right]
    rw [← h.inter (Φ ∩ (A ∪ A')), ← h'.inter (Φ ∩ (A ∪ A')), e1, e2, h.inter, h'.inter]
  · set Ψ := Φ ∩ (A ∪ A') ∪ (F ∪ F') with hΨ
    have e1 : Ψ ∩ (A ∪ F) = Φ ∩ A ∪ F := by
      ext s
      have := fun h : s ∈ A ∪ F => disjoint_left.1 hd h
      simp only [hΨ, mem_inter, mem_union] at this ⊢
      tauto
    have e2 : Ψ ∩ (A' ∪ F') = Φ ∩ A' ∪ F' := by
      ext s
      have := fun h : s ∈ A' ∪ F' => disjoint_right.1 hd h
      simp only [hΨ, mem_inter, mem_union] at this ⊢
      tauto
    have hM : K Φ q.1 ∈ faultSpan E (f q.1) (Ψ ∩ (A ∪ F)) := by rw [e1]; exact h.mem Φ q.1
    have hN : K' Φ q.2 ∈ faultSpan E (g q.2) (Ψ ∩ (A' ∪ F')) := by rw [e2]; exact h'.mem Φ q.2
    exact mul_mem_faultSpan hd (h.depends q.1) (h'.depends q.2) hM hN
  · have hfun : (fun q : R × R' => ∑ Φ ∈ (A ∪ A').powerset with Q ⊆ Φ, K Φ q.1 * K' Φ q.2) =
        fun q => (∑ Φ ∈ A.powerset with Q ∩ A ⊆ Φ, K Φ q.1) *
          ∑ Φ ∈ A'.powerset with Q ∩ A' ⊆ Φ, K' Φ q.2 := funext (key Q hQ)
    have hcard : #Q = #(Q ∩ A) + #(Q ∩ A') := by
      rw [← card_union_of_disjoint (hdA.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, inter_eq_left.2 hQ]
    have b3 := (h.bounded (Q ∩ A) inter_subset_right).comp (h'.bounded (Q ∩ A') inter_subset_right)
    rw [hfun, hcard, pow_add]
    exact b3
  · have h2 := key ∅ (empty_subset _) q
    simp only [empty_subset, filter_true, empty_inter] at h2
    rw [h2, h.total, h'.total]

end PeriodAmplitudes
