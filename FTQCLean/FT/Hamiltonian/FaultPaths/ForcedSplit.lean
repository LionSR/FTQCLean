/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.ForcedAmplitudes
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodHamiltonian

/-!
# A period with forced locations: large one-location terms first, then all small terms

For the bath of `WeylDephasing.lean` a period is the classical kicks `exp(-i φ_l Z_l)` and the Ising
unitary `exp(-i ∑ J_{lm} Z_l Z_m)`. The kicks at the forced locations `F` (`|φ| > η`) are large;
the Ising terms and the other kicks are small, but the Ising terms couple forced and other
locations. The kicks commute with the Ising unitary, so the period is the kicks at `F` followed by
one period with all small terms on `A ∪ F` (`PeriodEvents.amplitudes_pairs` gives its amplitudes).

* `Amplitudes.toForced_split`: **a family on `A ∪ F` with the rate `p` is a family with forced
  locations `F` and the rate `p` on `A`**, by summing out the paths on `F`.
* `forced_kicks_then`: **a period on `F` of any strength, followed by a family on `A ∪ F` with the
  rate `p`, has forced locations `F` and the rate `p` on `A`**, for the errors of a labelling.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies
open scoped Kronecker

namespace PeriodAmplitudes

variable {S X E : Type} [Fintype S] [DecidableEq S] [Zero X] [DecidableEq X] [Fintype E]
  [DecidableEq E] {n m l : Type} [Fintype n] [Fintype m] [Fintype l] {R R' : Type} [Fintype R]
  [Fintype R']

omit [Fintype S] [DecidableEq E] in
/-- **Summing out the paths on `F`.** -/
theorem Amplitudes.toForced_split {A F : Finset S} (hd : Disjoint A F) {p : ℝ}
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {W : R → Matrix (n × E) (m × E) ℂ}
    {f : R → (S → X → ℂ) → Matrix n m ℂ} (h : Amplitudes (A ∪ F) p K W f) :
    ForcedAmplitudes A F p (fun Φ r => ∑ G ∈ F.powerset, K (Φ ∩ A ∪ G) r) W f where
  depends := h.depends
  inter Φ := by funext r; rw [inter_assoc, inter_self]
  mem Φ r := Submodule.sum_mem _ fun G hG => faultSpan_mono (fun s hs => by
      rcases mem_union.1 (mem_inter.1 hs).1 with h1 | h1
      · exact mem_union_left _ h1
      · exact mem_union_right _ (mem_powerset.1 hG h1)) (h.mem _ r)
  bounded Q hQ := by
    have hQ' : Q ⊆ A ∪ F := hQ.trans subset_union_left
    have hQF : Q ∩ F = ∅ := disjoint_iff_inter_eq_empty.1 (hd.mono_left hQ)
    have hQA : Q ∩ A = Q := inter_eq_left.2 hQ
    have e : ∀ r, ∑ Φ ∈ A.powerset with Q ⊆ Φ, ∑ G ∈ F.powerset, K (Φ ∩ A ∪ G) r =
        ∑ Ψ ∈ (A ∪ F).powerset with Q ⊆ Ψ, K Ψ r := fun r => by
      rw [show (∑ Ψ ∈ (A ∪ F).powerset with Q ⊆ Ψ, K Ψ r) =
          ∑ Ψ ∈ (A ∪ F).powerset with Q ⊆ Ψ, K (Ψ ∩ A ∪ Ψ ∩ F) r from
        sum_congr rfl fun Ψ hΨ => by
          rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 (mem_filter.1 hΨ).1)],
        sum_powerset_disjoint hd hQ' fun Φ Φ' => K (Φ ∪ Φ') r, hQA, hQF]
      refine sum_congr rfl fun Φ hΦ => ?_
      rw [inter_eq_left.2 (mem_powerset.1 (mem_filter.1 hΦ).1)]
      simp only [empty_subset, filter_true]
    have hb := h.bounded Q hQ'
    exact (funext e : (fun r => ∑ Φ ∈ A.powerset with Q ⊆ Φ,
      ∑ G ∈ F.powerset, K (Φ ∩ A ∪ G) r) = _) ▸ hb
  total r := by
    have h1 := sum_powerset_disjoint (Q := ∅) hd (empty_subset _) fun Φ Φ' => K (Φ ∪ Φ') r
    simp only [empty_subset, filter_true, empty_inter] at h1
    calc ∑ Φ ∈ A.powerset, ∑ G ∈ F.powerset, K (Φ ∩ A ∪ G) r
        = ∑ Φ ∈ A.powerset, ∑ G ∈ F.powerset, K (Φ ∪ G) r :=
          sum_congr rfl fun Φ hΦ => by rw [inter_eq_left.2 (mem_powerset.1 hΦ)]
      _ = ∑ Ψ ∈ (A ∪ F).powerset, K (Ψ ∩ A ∪ Ψ ∩ F) r := h1.symm
      _ = ∑ Ψ ∈ (A ∪ F).powerset, K Ψ r := sum_congr rfl fun Ψ hΨ => by
          rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hΨ)]
      _ = W r := h.total r
  preserves := h.preserves

end PeriodAmplitudes

namespace PeriodHamiltonian

open PeriodAmplitudes

variable {S X ι E : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] {P : S → X → Pauli ι} {ls : List S}

omit [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [DecidableEq ι] [Fintype E]
  [DecidableEq E] in
/-- The errors of a smaller part of the list, on locations of that part. -/
theorem listPauli_of_support (hP : IsLabelling P) {q qF : S → Prop} [DecidablePred q]
    [DecidablePred qF] (hqF : ∀ s, qF s → q s) {ω : S → X} (hω : ∀ s, ¬ qF s → ω s = 0) :
    listPauli P qF ls ω = listPauli P q ls ω := by
  unfold listPauli
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  by_cases h : qF s
  · simp only [h, hqF s h, ↓reduceIte]
  · by_cases h' : q s
    · simp only [h, h', ↓reduceIte, hω s h, hP.zero]
    · simp only [h, h', ↓reduceIte]

omit [Fintype S] [DecidableEq E] in
/-- **Products of errors of a part and of the whole.** -/
theorem mul_mem_faultSpan_listOp (hP : IsLabelling P) {q qF : S → Prop} [DecidablePred q]
    [DecidablePred qF] (hqF : ∀ s, qF s → q s) {F Ψ : Finset S} (hF : ∀ s ∈ F, qF s)
    {M N : Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    (hM : M ∈ faultSpan E (listOp P qF ls) F) (hN : N ∈ faultSpan E (listOp P q ls) Ψ) :
    M * N ∈ faultSpan E (listOp P q ls) (F ∪ Ψ) := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨ω, B, hω, rfl⟩ := hM
    induction hN using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨ω', B', hω', rfl⟩ := hN
      have h1 : listOp P qF ls (basis ω) = listOp P q ls (basis ω) := by
        rw [listOp_basis, listOp_basis, listPauli_of_support hP hqF fun s hs =>
          hω s fun h => hs (hF s h)]
      obtain ⟨c, hc⟩ := listOp_mul (q := q) (ls := ls) hP ω ω'
      rw [← mul_kronecker_mul, h1, hc, smul_kronecker]
      refine Submodule.smul_mem _ c (mem_faultSpan (fun s hs => ?_) _)
      rw [Pi.add_apply, hω s fun h => hs (mem_union_left _ h),
        hω' s fun h => hs (mem_union_right _ h), add_zero]
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add N N' _ _ h h' => rw [Matrix.mul_add]; exact Submodule.add_mem _ h h'
    | smul c N _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add M M' _ _ h h' => rw [Matrix.add_mul]; exact Submodule.add_mem _ h h'
  | smul c M _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h

variable {R R' : Type} [Fintype R] [Fintype R']

omit [Fintype S] [DecidableEq E] in
/-- **A period on `F` of any strength, followed by a family with forced locations `F`.** The
errors of the first period are those of the part `qF` of the list, and `F` lies in that part. -/
theorem forced_kicks_then (hP : IsLabelling P) {q qF : S → Prop} [DecidablePred q]
    [DecidablePred qF] (hqF : ∀ s, qF s → q s) {A F : Finset S} (hF : ∀ s ∈ F, qF s) {p p' : ℝ}
    {KF : Finset S → R → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    {WF : R → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    {K : Finset S → R' → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    {W : R' → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    (h1 : Amplitudes F p' KF WF fun _ => listOp P qF ls)
    (h2 : ForcedAmplitudes A F p K W fun _ => listOp P q ls) :
    ForcedAmplitudes A F p (fun Φ (r : R × R') => WF r.1 * K Φ r.2) (fun r => WF r.1 * W r.2)
      fun _ => listOp P q ls where
  depends r := h2.depends r.2
  inter Φ := by funext r; rw [h2.inter]
  mem Φ r := by
    have hWF : WF r.1 ∈ faultSpan E (listOp P qF ls) F := by
      rw [← h1.total r.1]
      exact Submodule.sum_mem _ fun Ψ _ => faultSpan_mono inter_subset_right (h1.mem Ψ r.1)
    have h := mul_mem_faultSpan_listOp hP hqF hF hWF (h2.mem Φ r.2)
    rwa [show F ∪ (Φ ∩ A ∪ F) = Φ ∩ A ∪ F by
      rw [union_comm, union_assoc, union_self]] at h
  bounded Q hQ := by
    have h := (h1.preserves.bounded).comp (h2.bounded Q hQ)
    rw [one_mul] at h
    refine (funext fun r : R × R' => ?_ : (fun r : R × R' =>
      ∑ Φ ∈ A.powerset with Q ⊆ Φ, WF r.1 * K Φ r.2) = _) ▸ h
    rw [Matrix.mul_sum]
  total r := by rw [← Matrix.mul_sum, h2.total]
  preserves := h1.preserves.comp h2.preserves

end PeriodHamiltonian
