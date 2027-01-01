/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.BathFamilies

/-!
# Amplitudes of the fault paths in a noise period

In a period of time all locations of a set `A` interact with a common environment, possibly at the
same time. The operator of the period is a sum `∑ Φ, K Φ` over the sets `Φ ⊆ A` of faulty locations.

* `faultSpan f Φ`: the operators on system and environment that are sums of errors on `Φ` times
  operators on the environment. Here `f (basis ω)` is the operator on the system with the errors
  `ω`.
* `Amplitudes A p K W f`: every `K Φ r` is in the span for `Φ`, the sum `W` of all `K Φ` preserves
  norms, and the sum over all `Φ` that contain `Q` is bounded by `p ^ #Q`. This is the local
  boundedness of P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218. The index `r` is
  the outcome of the measurements.
* `Amplitudes.mul`: **periods with different locations can be composed**.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies
open scoped Kronecker

namespace PeriodAmplitudes

variable {S X E : Type} [Fintype S] [DecidableEq S] [Zero X] [DecidableEq X] [Fintype E]
  [DecidableEq E] {n m l : Type} [Fintype n] [Fintype m] [Fintype l]

/-- **Errors on `Φ` with arbitrary operators on the environment.** -/
def faultSpan (E : Type) (f : (S → X → ℂ) → Matrix n m ℂ) (Φ : Finset S) :
    Submodule ℂ (Matrix (n × E) (m × E) ℂ) :=
  Submodule.span ℂ {M | ∃ (ω : S → X) (B : Matrix E E ℂ), (∀ s ∉ Φ, ω s = 0) ∧
    M = f (basis ω) ⊗ₖ B}

omit [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] [Fintype n] [Fintype m] in
theorem mem_faultSpan {f : (S → X → ℂ) → Matrix n m ℂ} {Φ : Finset S} {ω : S → X}
    (h : ∀ s ∉ Φ, ω s = 0) (B : Matrix E E ℂ) : f (basis ω) ⊗ₖ B ∈ faultSpan E f Φ :=
  Submodule.subset_span ⟨ω, B, h, rfl⟩

omit [Fintype S] [DecidableEq E] [Fintype n] [Fintype l] in
/-- Products of errors at different locations. -/
theorem mul_mem_faultSpan {A A' Φ : Finset S} (hd : Disjoint A A')
    {f : (S → X → ℂ) → Matrix n m ℂ} {g : (S → X → ℂ) → Matrix m l ℂ} (hf : DependsOn A f)
    (hg : DependsOn A' g) {M : Matrix (n × E) (m × E) ℂ} {N : Matrix (m × E) (l × E) ℂ}
    (hM : M ∈ faultSpan E f (Φ ∩ A)) (hN : N ∈ faultSpan E g (Φ ∩ A')) :
    M * N ∈ faultSpan E (fun v => f v * g v) Φ := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨ω, B, hω, rfl⟩ := hM
    induction hN using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨ω', B', hω', rfl⟩ := hN
      have h1 : f (basis (merge A ω ω')) = f (basis ω) := hf _ _ fun s hs => by
        unfold basis; rw [merge_left hs]
      have h2 : g (basis (merge A ω ω')) = g (basis ω') := hg _ _ fun s hs => by
        unfold basis; rw [merge_right hd hs]
      rw [← mul_kronecker_mul, ← h1, ← h2]
      refine mem_faultSpan (f := fun v => f v * g v) (fun s hs => ?_) (B * B')
      unfold merge
      split_ifs with hA
      · exact hω s fun h => hs (mem_inter.1 h).1
      · exact hω' s fun h => hs (mem_inter.1 h).1
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add N N' _ _ h h' => rw [Matrix.mul_add]; exact Submodule.add_mem _ h h'
    | smul c N _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add M M' _ _ h h' => rw [Matrix.add_mul]; exact Submodule.add_mem _ h h'
  | smul c M _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h

variable {R R' : Type} [Fintype R] [Fintype R']

/-- **The amplitudes of the fault paths in a period** with the locations `A`, with the rate `p` and
the sum `W`, the operator of the period. -/
structure Amplitudes (A : Finset S) (p : ℝ) (K : Finset S → R → Matrix (n × E) (m × E) ℂ)
    (W : R → Matrix (n × E) (m × E) ℂ) (f : R → (S → X → ℂ) → Matrix n m ℂ) : Prop where
  depends : ∀ r, DependsOn A (f r)
  inter : ∀ Φ, K (Φ ∩ A) = K Φ
  mem : ∀ Φ r, K Φ r ∈ faultSpan E (f r) (Φ ∩ A)
  bounded : ∀ Q ⊆ A, Bounded (p ^ #Q) fun r => ∑ Φ ∈ A.powerset with Q ⊆ Φ, K Φ r
  total : ∀ r, ∑ Φ ∈ A.powerset, K Φ r = W r
  preserves : Preserves W

omit [Fintype S] in
/-- The subsets of a disjoint union. -/
theorem sum_powerset_disjoint {M : Type*} [AddCommMonoid M] {A A' Q : Finset S}
    (hd : Disjoint A A') (hQ : Q ⊆ A ∪ A') (F : Finset S → Finset S → M) :
    ∑ Φ ∈ (A ∪ A').powerset with Q ⊆ Φ, F (Φ ∩ A) (Φ ∩ A') =
      ∑ Φ ∈ A.powerset with Q ∩ A ⊆ Φ, ∑ Φ' ∈ A'.powerset with Q ∩ A' ⊆ Φ', F Φ Φ' := by
  rw [← sum_product']
  have h1 : ∀ {Φ Φ' : Finset S}, Φ ⊆ A → Φ' ⊆ A' → (Φ ∪ Φ') ∩ A = Φ ∧ (Φ ∪ Φ') ∩ A' = Φ' := by
    intro Φ Φ' h h'
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.2 h,
        disjoint_iff_inter_eq_empty.1 (hd.symm.mono_left h'), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.2 h',
        disjoint_iff_inter_eq_empty.1 (hd.mono_left h), empty_union]
  refine sum_nbij' (fun Φ => (Φ ∩ A, Φ ∩ A')) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro Φ hΦ
    obtain ⟨-, h⟩ := mem_filter.1 hΦ
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 inter_subset_right,
      inter_subset_inter_right h⟩, mem_filter.2 ⟨mem_powerset.2 inter_subset_right,
        inter_subset_inter_right h⟩⟩
  · rintro ⟨Φ, Φ'⟩ hq
    obtain ⟨h2, h3⟩ := mem_product.1 hq
    obtain ⟨h4, h5⟩ := mem_filter.1 h2
    obtain ⟨h6, h7⟩ := mem_filter.1 h3
    refine mem_filter.2 ⟨mem_powerset.2 (union_subset_union (mem_powerset.1 h4)
      (mem_powerset.1 h6)), fun s hs => ?_⟩
    rcases mem_union.1 (hQ hs) with h | h
    · exact mem_union_left _ (h5 (mem_inter.2 ⟨hs, h⟩))
    · exact mem_union_right _ (h7 (mem_inter.2 ⟨hs, h⟩))
  · intro Φ hΦ
    have h := mem_powerset.1 (mem_filter.1 hΦ).1
    change Φ ∩ A ∪ Φ ∩ A' = Φ
    rw [← inter_union_distrib_left, inter_eq_left.2 h]
  · rintro ⟨Φ, Φ'⟩ hq
    obtain ⟨h2, h3⟩ := mem_product.1 hq
    obtain ⟨h4, h5⟩ := h1 (mem_powerset.1 (mem_filter.1 h2).1) (mem_powerset.1 (mem_filter.1 h3).1)
    exact Prod.ext h4 h5

omit [Fintype S] [DecidableEq E] in
/-- **Periods with different locations can be composed.** -/
theorem Amplitudes.mul {A A' : Finset S} (hd : Disjoint A A') {p : ℝ}
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {f : R → (S → X → ℂ) → Matrix n m ℂ}
    {K' : Finset S → R' → Matrix (m × E) (l × E) ℂ} {g : R' → (S → X → ℂ) → Matrix m l ℂ}
    {W : R → Matrix (n × E) (m × E) ℂ} {W' : R' → Matrix (m × E) (l × E) ℂ}
    (h : Amplitudes A p K W f) (h' : Amplitudes A' p K' W' g) :
    Amplitudes (A ∪ A') p (fun Φ (q : R × R') => K Φ q.1 * K' Φ q.2) (fun q => W q.1 * W' q.2)
      fun q v => f q.1 v * g q.2 v := by
  have key : ∀ Q ⊆ A ∪ A', ∀ q : R × R',
      ∑ Φ ∈ (A ∪ A').powerset with Q ⊆ Φ, K Φ q.1 * K' Φ q.2 =
        (∑ Φ ∈ A.powerset with Q ∩ A ⊆ Φ, K Φ q.1) *
          ∑ Φ ∈ A'.powerset with Q ∩ A' ⊆ Φ, K' Φ q.2 := by
    intro Q hQ q
    rw [Matrix.sum_mul, sum_congr rfl fun Φ _ => Matrix.mul_sum _ _ _,
      ← sum_powerset_disjoint hd hQ fun Φ Φ' => K Φ q.1 * K' Φ' q.2]
    exact sum_congr rfl fun Φ _ => by rw [h.inter, h'.inter]
  refine ⟨fun q => (h.depends q.1).mul (h'.depends q.2), fun Φ => ?_, fun Φ q => ?_,
    fun Q hQ => ?_, fun q => ?_, h.preserves.comp h'.preserves⟩
  · funext q
    have e1 : Φ ∩ (A ∪ A') ∩ A = Φ ∩ A := by rw [inter_assoc, union_inter_cancel_left]
    have e2 : Φ ∩ (A ∪ A') ∩ A' = Φ ∩ A' := by rw [inter_assoc, union_inter_cancel_right]
    rw [← h.inter (Φ ∩ (A ∪ A')), ← h'.inter (Φ ∩ (A ∪ A')), e1, e2, h.inter, h'.inter]
  · have hM : K Φ q.1 ∈ faultSpan E (f q.1) (Φ ∩ (A ∪ A') ∩ A) := by
      rw [inter_assoc, union_inter_cancel_left]; exact h.mem Φ q.1
    have hN : K' Φ q.2 ∈ faultSpan E (g q.2) (Φ ∩ (A ∪ A') ∩ A') := by
      rw [inter_assoc, union_inter_cancel_right]; exact h'.mem Φ q.2
    have hdf := h.depends q.1
    have hdg := h'.depends q.2
    generalize K Φ q.1 = M at hM
    generalize K' Φ q.2 = N at hN
    generalize f q.1 = f₁ at hM hdf
    generalize g q.2 = g₁ at hN hdg
    have hMN := mul_mem_faultSpan hd hdf hdg hM hN
    exact hMN
  · have hfun : (fun q : R × R' => ∑ Φ ∈ (A ∪ A').powerset with Q ⊆ Φ, K Φ q.1 * K' Φ q.2) =
        fun q => (∑ Φ ∈ A.powerset with Q ∩ A ⊆ Φ, K Φ q.1) *
          ∑ Φ ∈ A'.powerset with Q ∩ A' ⊆ Φ, K' Φ q.2 := funext (key Q hQ)
    have hcard : #Q = #(Q ∩ A) + #(Q ∩ A') := by
      rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, inter_eq_left.2 hQ]
    have b1 := h.bounded (Q ∩ A) inter_subset_right
    have b2 := h'.bounded (Q ∩ A') inter_subset_right
    have b3 := b1.comp b2
    rw [hfun, hcard, pow_add]
    exact b3
  · have h2 := key ∅ (empty_subset _) q
    simp only [empty_subset, filter_true, empty_inter] at h2
    rw [h2, h.total, h'.total]

omit [Fintype S] [DecidableEq E] in
theorem Amplitudes.reindex {A : Finset S} {p : ℝ} {K : Finset S → R → Matrix (n × E) (m × E) ℂ}
    {W : R → Matrix (n × E) (m × E) ℂ} {f : R → (S → X → ℂ) → Matrix n m ℂ}
    (h : Amplitudes A p K W f) (e : R' ≃ R) :
    Amplitudes A p (fun Φ r => K Φ (e r)) (fun r => W (e r)) fun r => f (e r) where
  depends r := h.depends _
  inter Φ := by funext r; rw [h.inter]
  mem Φ r := h.mem Φ _
  bounded Q hQ := (h.bounded Q hQ).reindex e
  total r := h.total _
  preserves := h.preserves.reindex e

omit [Fintype S] in
/-- An ideal operation, for example a measurement with the outcomes `r`. -/
theorem amplitudes_const (p : ℝ) [DecidableEq m] {C : R → Matrix n m ℂ}
    (h : ∑ r, (C r)ᴴ * C r = 1) : Amplitudes (S := S) (X := X) ∅ p
      (fun _ r => C r ⊗ₖ (1 : Matrix E E ℂ)) (fun r => C r ⊗ₖ (1 : Matrix E E ℂ))
      fun r _ => C r where
  depends _ _ _ _ := rfl
  inter _ := rfl
  mem Φ r := mem_faultSpan (f := fun _ => C r) (ω := 0) (fun _ _ => rfl) 1
  bounded Q hQ := by
    obtain rfl := subset_empty.1 hQ
    simpa using (preserves_of_complete (E := E) h).bounded
  total r := by simp
  preserves := preserves_of_complete (E := E) h

omit [DecidableEq E] in
/-- Other names for the locations. -/
theorem Amplitudes.map {S' : Type} [DecidableEq S'] {i : S → S'}
    (hi : Function.Injective i) {A : Finset S} {p : ℝ}
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {W : R → Matrix (n × E) (m × E) ℂ}
    {f : R → (S → X → ℂ) → Matrix n m ℂ}
    (h : Amplitudes A p K W f) : Amplitudes (A.image i) p
      (fun Φ r => K (univ.filter fun s => i s ∈ Φ) r) W fun r v => f r fun s => v (i s) := by
  classical
  have hpre : ∀ Φ : Finset S, (univ.filter fun s => i s ∈ Φ.image i) = Φ := fun Φ => by
    ext s; simp [hi.eq_iff]
  have hsum : ∀ Q ⊆ A.image i, ∀ r, ∑ Φ ∈ (A.image i).powerset with Q ⊆ Φ,
      K (univ.filter fun s => i s ∈ Φ) r =
        ∑ Φ ∈ A.powerset with (univ.filter fun s => i s ∈ Q) ⊆ Φ, K Φ r := by
    intro Q hQ r
    refine sum_nbij' (fun Φ => univ.filter fun s => i s ∈ Φ) (fun Φ => Φ.image i) ?_ ?_ ?_ ?_
      fun _ _ => rfl
    · intro Φ hΦ
      obtain ⟨h1, h2⟩ := mem_filter.1 hΦ
      refine mem_filter.2 ⟨mem_powerset.2 fun s hs => ?_, fun s hs => ?_⟩
      · obtain ⟨t, ht, e⟩ := mem_image.1 (mem_powerset.1 h1 (mem_filter.1 hs).2)
        exact hi e ▸ ht
      · exact mem_filter.2 ⟨mem_univ _, h2 (mem_filter.1 hs).2⟩
    · intro Φ hΦ
      obtain ⟨h1, h2⟩ := mem_filter.1 hΦ
      refine mem_filter.2 ⟨mem_powerset.2 (image_subset_image (mem_powerset.1 h1)), fun s hs => ?_⟩
      obtain ⟨t, -, rfl⟩ := mem_image.1 (hQ hs)
      exact mem_image_of_mem i (h2 (mem_filter.2 ⟨mem_univ _, hs⟩))
    · intro Φ hΦ
      have h1 := mem_powerset.1 (mem_filter.1 hΦ).1
      ext s
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hs
        obtain ⟨t, -, rfl⟩ := mem_image.1 (h1 hs)
        exact ⟨t, hs, rfl⟩
    · exact fun Φ _ => hpre Φ
  refine ⟨fun r v v' hv => h.depends r _ _ fun s hs => hv _ (mem_image_of_mem i hs), fun Φ => ?_,
    fun Φ r => ?_, fun Q hQ => ?_, fun r => ?_, h.preserves⟩
  · have e : (univ.filter fun s => i s ∈ Φ ∩ A.image i) = (univ.filter fun s => i s ∈ Φ) ∩ A := by
      ext s; simp [hi.eq_iff]
    rw [e, h.inter]
  · -- an error on the old locations is one on the new locations
    refine Submodule.span_le.2 ?_ (h.mem _ r)
    rintro _ ⟨ω, B, hω, rfl⟩
    let ω' : S' → X := fun s' => if hs : ∃ s, i s = s' then ω hs.choose else 0
    have h1 : ∀ s, ω' (i s) = ω s := fun s => by
      have hs : ∃ t, i t = i s := ⟨s, rfl⟩
      change (if hs : ∃ t, i t = i s then ω hs.choose else 0) = _
      rw [dite_eq_left hs, hi hs.choose_spec]
    have h2 : (fun s => basis ω' (i s)) = basis ω := by
      funext s; unfold basis; rw [h1]
    rw [← h2]
    refine mem_faultSpan (f := fun v => f r fun s => v (i s)) (ω := ω') (fun s' hs' => ?_) B
    by_cases hs : ∃ s, i s = s'
    · obtain ⟨s, rfl⟩ := hs
      rw [h1]
      refine hω s fun h3 => hs' ?_
      obtain ⟨h4, h5⟩ := mem_inter.1 h3
      exact mem_inter.2 ⟨(mem_filter.1 h4).2, mem_image_of_mem i h5⟩
    · exact dite_eq_right hs
  · simp only [hsum Q hQ]
    have hcard : #Q = #(univ.filter fun s => i s ∈ Q) := by
      rw [← card_image_of_injective _ hi]
      congr 1
      ext s'
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro hs
        obtain ⟨t, -, rfl⟩ := mem_image.1 (hQ hs)
        exact ⟨t, hs, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hcard]
    refine h.bounded _ fun s hs => ?_
    obtain ⟨t, ht, e⟩ := mem_image.1 (hQ (mem_filter.1 hs).2)
    exact hi e ▸ ht
  · have h2 := hsum ∅ (empty_subset _) r
    simp only [empty_subset, filter_true, notMem_empty, filter_false] at h2
    rw [h2, h.total]

end PeriodAmplitudes
