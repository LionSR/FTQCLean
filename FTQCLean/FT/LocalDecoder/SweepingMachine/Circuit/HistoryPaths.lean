/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.FlatCircuit
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.InsertedNoise

/-!
# The fault paths of the circuit with entries in an algebra

The components of the fault paths of the circuit (`insPaths`), with the operators of the periods
in a `ℂ`-algebra `R` (`symPaths`). For the algebra of histories, the components of a period are the
system components times the letters of the period (`docs/research/baths/noncommuting_bath_proof.md`,
Lemmas 4–5).

* `HasTotal A K W`: `K` depends on `Φ ∩ A` only, and its sum over the subsets of `A` is `W`.
* `HasTotal.mul`: products over disjoint index sets.
* `map_symPaths_hom`: an algebra homomorphism maps the components to those of the images.
* `flat_symPaths`: **flattened, the components are `insPaths`**.
* `symPaths_total`: **the sum of the components is the circuit** `symMemory`.
-/

open Finset Matrix

namespace PathTotals

variable {S : Type} [DecidableEq S] {M : Type*} [AddCommMonoid M]

/-- `K` depends on `Φ ∩ A` only, and its sum over the subsets of `A` is `W`. -/
def HasTotal (A : Finset S) (K : Finset S → M) (W : M) : Prop :=
  (∀ Φ, K (Φ ∩ A) = K Φ) ∧ ∑ Φ ∈ A.powerset, K Φ = W

theorem HasTotal.const (C : M) : HasTotal (∅ : Finset S) (fun _ => C) C :=
  ⟨fun _ => rfl, by simp⟩

variable {R : Type*} [Semiring R] {a b c : Type*} [Fintype b]

theorem HasTotal.const_mul {A : Finset S} {K : Finset S → Matrix b c R} {W : Matrix b c R}
    (h : HasTotal A K W) (C : Matrix a b R) : HasTotal A (fun Φ => C * K Φ) (C * W) :=
  ⟨fun Φ => by beta_reduce; rw [h.1], by rw [← Matrix.mul_sum, h.2]⟩

/-- **The product of two families over disjoint index sets.** -/
theorem HasTotal.mul {A A' : Finset S} {K : Finset S → Matrix a b R}
    {K' : Finset S → Matrix b c R} {W : Matrix a b R} {W' : Matrix b c R}
    (hd : Disjoint A A') (h : HasTotal A K W) (h' : HasTotal A' K' W') :
    HasTotal (A ∪ A') (fun Φ => K Φ * K' Φ) (W * W') := by
  have e1 : ∀ Φ : Finset S, Φ ∩ (A ∪ A') ∩ A = Φ ∩ A := fun Φ => by
    rw [inter_assoc, inter_eq_right.2 subset_union_left]
  have e2 : ∀ Φ : Finset S, Φ ∩ (A ∪ A') ∩ A' = Φ ∩ A' := fun Φ => by
    rw [inter_assoc, inter_eq_right.2 subset_union_right]
  refine ⟨fun Φ => by beta_reduce; rw [← h.1, e1, h.1, ← h'.1, e2, h'.1], ?_⟩
  have h1 := PeriodAmplitudes.sum_powerset_disjoint (Q := ∅) hd (empty_subset _)
    (fun Φ Φ' => K Φ * K' Φ')
  simp only [empty_subset, filter_true_of_mem, empty_inter, implies_true] at h1
  rw [← h.2, ← h'.2, Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  rw [← h1]
  exact sum_congr rfl fun Φ _ => by rw [h.1, h'.1]

theorem HasTotal.map {M' : Type*} [AddCommMonoid M'] {A : Finset S} {K : Finset S → M} {W : M}
    (h : HasTotal A K W) (f : M →+ M') : HasTotal A (fun Φ => f (K Φ)) (f W) :=
  ⟨fun Φ => by beta_reduce; rw [h.1], by rw [← map_sum, h.2]⟩

/-- **Reindexing by an injective map of the locations.** -/
theorem HasTotal.reindex {S' : Type} [Fintype S] [DecidableEq S'] {A : Finset S}
    {K : Finset S → M} {W : M} (h : HasTotal A K W) {i : S → S'} (hi : Function.Injective i) :
    HasTotal (A.image i) (fun Φ => K (univ.filter fun s => i s ∈ Φ)) W := by
  have hpre : ∀ Φ : Finset S, (univ.filter fun s => i s ∈ Φ.image i) = Φ := fun Φ => by
    ext s
    simp [hi.eq_iff]
  refine ⟨fun Φ => ?_, ?_⟩
  · beta_reduce
    rw [← h.1, eq_comm, ← h.1]
    congr 1
    ext s
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_image, hi.eq_iff, exists_eq_right]
    tauto
  · rw [← h.2]
    refine sum_nbij' (fun Φ => univ.filter fun s => i s ∈ Φ) (fun Φ => Φ.image i)
      ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro Φ hΦ
      refine mem_powerset.2 fun s hs => ?_
      obtain ⟨t, ht, e⟩ := mem_image.1 (mem_powerset.1 hΦ (mem_filter.1 hs).2)
      rw [← hi e]
      exact ht
    · intro Φ hΦ
      exact mem_powerset.2 (image_subset_image (mem_powerset.1 hΦ))
    · intro Φ hΦ
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro hx
        obtain ⟨s, -, rfl⟩ := mem_image.1 (mem_powerset.1 hΦ hx)
        exact ⟨s, hx, rfl⟩
    · intro Φ _
      exact hpre Φ

end PathTotals

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant PathTotals
open Toric.Extraction (Anc Bits Slot prepK readK matchK dataOperator recordEquiv)

variable {L : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The components of the fault paths of the circuit with entries in `R`**: the circuit of the
components `P t k` of the periods, for the slices of `Φ` in every round. -/
noncomputable def symPaths : ∀ {T : ℕ},
    (Fin T → ℕ → Finset (Slot L) → Matrix (Bits L × Unit) (Bits L × Unit) R) →
    (Fin T → Finset (Slot L) → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R) →
    Finset (Fin T × Slot L) → (Fin (T + 1) → Anc L → F2) →
      Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R
  | 0, _, _, _, rs => ideal (R := R) (dataOperator ((recordEquiv L).symm (rs 0)))
  | _ + 1, P, PD, Φ, rs =>
    symPaths (fun t => P t.succ) (fun t => PD t.succ) (univ.filter fun l => (l.1.succ, l.2) ∈ Φ)
        (fun t => rs t.succ) *
      symRound (fun k => P 0 k (univ.filter fun s => (0, s) ∈ Φ))
        (PD 0 (univ.filter fun s => (0, s) ∈ Φ)) (rs 0)

section Hom

variable {R' : Type*} [Ring R'] [Algebra ℂ R'] (ψ : R →ₐ[ℂ] R')

theorem map_symPaths_hom : ∀ {T : ℕ}
    (P : Fin T → ℕ → Finset (Slot L) → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (PD : Fin T → Finset (Slot L) →
      Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R)
    (Φ : Finset (Fin T × Slot L)) (rs : Fin (T + 1) → Anc L → F2),
    (symPaths P PD Φ rs).map ψ =
      symPaths (fun t k Φ => (P t k Φ).map ψ) (fun t Φ => (PD t Φ).map ψ) Φ rs
  | 0, _, _, _, rs => by simp only [symPaths, map_ideal_hom]
  | _ + 1, P, PD, Φ, rs => by
    rw [symPaths, symPaths, map_mul_hom, map_symPaths_hom, map_symRound_hom]

end Hom

theorem periodRound_congr {E : Type} [Fintype E] [DecidableEq E]
    {U U' : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ}
    (h : ∀ k < 6, U k = U' k) (D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (r : Anc L → F2) : periodRound U D r = periodRound U' D r := by
  simp only [periodRound, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num),
    h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num)]

/-- **Flattened, the components are those of `insPaths`.** -/
theorem flat_symPaths {E : Type} [Fintype E] [DecidableEq E] {p : ℝ} : ∀ {T : ℕ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L E p (F t) (G t))
    (P : Fin T → ℕ → Finset (Slot L) → Matrix (Bits L × Unit) (Bits L × Unit) (Matrix E E ℂ))
    (PD : Fin T → Finset (Slot L) →
      Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Matrix E E ℂ)),
    (∀ t k Φ, k < 6 → flat (P t k Φ) = (N t).pathU k Φ) → (∀ t Φ, flat (PD t Φ) = (N t).pathD Φ) →
    ∀ (Φ : Finset (Fin T × Slot L)) (rs : Fin (T + 1) → Anc L → F2),
    flat (symPaths P PD Φ rs) = insPaths N Φ rs
  | 0, _, _, _, _, _, _, _, _, rs => by simp only [symPaths, insPaths, flat_ideal]
  | _ + 1, _, _, N, P, PD, hP, hD, Φ, rs => by
    rw [symPaths, insPaths, flat_mul, flat_symPaths (fun t => N t.succ) _ _
      (fun t k Φ hk => hP t.succ k Φ hk) (fun t Φ => hD t.succ Φ), flat_symRound, hD]
    exact congrArg _ (periodRound_congr (fun k hk => hP 0 k _ hk) _ _)

/-- The components of a round sum to the round. -/
theorem symRound_total {F : Finset (Slot L)}
    {P : ℕ → Finset (Slot L) → Matrix (Bits L × Unit) (Bits L × Unit) R}
    {PD : Finset (Slot L) → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R}
    {U : ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R}
    {D : Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R}
    (hP : ∀ k < 6, HasTotal (stepSet L k \ F) (P k) (U k))
    (hD : HasTotal (stepSet L 6 \ F) PD D) (r : Anc L → F2) :
    HasTotal (univ \ F) (fun Φ => symRound (fun k => P k Φ) (PD Φ) r) (symRound U D r) := by
  have step : ∀ k < 6, ∀ {X : Finset (Slot L) →
      Matrix (Bits L × Unit) ((Toric.Edge L → F2) × Unit) R} {W},
      HasTotal (before L k \ F) X W →
        HasTotal (before L (k + 1) \ F) (fun Φ => P k Φ * X Φ) (U k * W) := by
    intro k hk X W h
    rw [← (stepSet_union_before k F).1]
    exact (hP k hk).mul (disjoint_stepSet_before' k F ∅ |>.mono subset_union_left
      subset_union_left) h
  have h0 : HasTotal (before L 0 \ F) (fun _ => ideal (R := R) (prepK L)) (ideal (prepK L)) := by
    rw [before_zero, empty_sdiff]
    exact HasTotal.const _
  have h1 := step 5 (by norm_num) <| (step 4 (by norm_num) <| (step 3 (by norm_num) <|
    (step 2 (by norm_num) <| (step 1 (by norm_num) <| (step 0 (by norm_num) h0).const_mul
      (ideal (R := R) (matchK L .east))).const_mul (ideal (R := R) (matchK L .north))).const_mul
      (ideal (R := R) (matchK L .south))).const_mul (ideal (R := R) (matchK L .west)))
  have h2 := hD.mul (disjoint_stepSet_before' 6 F ∅ |>.mono subset_union_left subset_union_left)
    (h1.const_mul (ideal (R := R) (readK r)))
  rw [(stepSet_union_before 6 F).1, before_seven] at h2
  exact h2

/-- **The components of the fault paths sum to the circuit.** -/
theorem symPaths_total : ∀ {T : ℕ} {F : Fin T → Finset (Slot L)}
    {P : Fin T → ℕ → Finset (Slot L) → Matrix (Bits L × Unit) (Bits L × Unit) R}
    {PD : Fin T → Finset (Slot L) →
      Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R}
    {U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R}
    {D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R},
    (∀ t, ∀ k < 6, HasTotal (stepSet L k \ F t) (P t k) (U t k)) →
    (∀ t, HasTotal (stepSet L 6 \ F t) (PD t) (D t)) → ∀ rs : Fin (T + 1) → Anc L → F2,
    HasTotal (univ \ forcedLocs F) (fun Φ => symPaths P PD Φ rs) (symMemory U D rs)
  | 0, F, _, _, _, _, _, _, rs => by
    have hu : (univ : Finset (Fin 0 × Slot L)) = ∅ := by ext ⟨t, _⟩; exact t.elim0
    rw [hu, empty_sdiff]
    exact HasTotal.const _
  | T + 1, F, P, PD, U, D, hP, hD, rs => by
    classical
    have ih := symPaths_total (F := fun t => F t.succ) (P := fun t => P t.succ)
      (PD := fun t => PD t.succ) (U := fun t => U t.succ) (D := fun t => D t.succ)
      (fun t => hP t.succ) (fun t => hD t.succ) (fun t => rs t.succ)
    let i₁ : Fin T × Slot L → Fin (T + 1) × Slot L := fun l => (l.1.succ, l.2)
    let i₀ : Slot L → Fin (T + 1) × Slot L := fun s => (0, s)
    have hi₁ : Function.Injective i₁ := fun a b h => by
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.succ_injective _ h4) h5
    have hi₀ : Function.Injective i₀ := fun a b h => (Prod.mk.inj h).2
    have h := (ih.reindex hi₁).mul ?_ ((symRound_total (hP 0) (hD 0) (rs 0)).reindex hi₀)
    · have hA : (univ \ forcedLocs fun t => F t.succ).image i₁ ∪ (univ \ F 0).image i₀ =
          univ \ forcedLocs F := by
        ext ⟨t, s⟩
        simp only [mem_union, mem_image, mem_sdiff, mem_univ, true_and, forcedLocs, mem_filter,
          i₁, i₀, Prod.mk.injEq]
        refine Fin.cases ?_ (fun t => ?_) t
        · simp [Fin.succ_ne_zero]
        · simp only [Fin.succ_inj, (Fin.succ_ne_zero t).symm, false_and]
          simp
      rw [hA] at h
      exact h
    · refine Finset.disjoint_left.2 fun x h h' => ?_
      obtain ⟨l, -, rfl⟩ := mem_image.1 h
      obtain ⟨s, -, e⟩ := mem_image.1 h'
      exact Fin.succ_ne_zero _ (Prod.mk.inj e).1.symm

end LocalDecoder.Sweep.Circuit
