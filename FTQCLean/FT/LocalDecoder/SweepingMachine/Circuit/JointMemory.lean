/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.PlaneMemory

/-!
# Both types of errors of the toric code

The qubits are the edges `(x, i)` of the torus `(ℤ/L)²`. Errors of the first type have their
syndrome at the vertices. Errors of the second type have their syndrome at the plaquettes: the
plaquette `y` has the edges `(y, 0)`, `(y + e₁, 0)`, `(y, 1)`, `(y + e₀, 1)`. The bijection `dual`
turns plaquettes into vertices (`relBd_dual`), so that a second copy of the machine corrects the
second type.

* `Place`: the places of faults, a qubit in a round, the outcome of a vertex, or the outcome of a
  plaquette. A faulty qubit may have any Pauli error, so that both types of errors may occur
  together.
* `JointFails`: for some choice of errors at the faulty places one of the two copies fails.
* `joint_fails_le`: if a machine fails with probability at most `ε` for all local stochastic noise
  of rate `p` on one type, then two copies fail with probability at most `2 ε` for all local
  stochastic noise of rate `p` on the places. The two types may be correlated.
* `toric_invariant_memory_joint`: two copies of the sweeping machine protect the toric code against
  all Pauli errors with probability at least `1 - 2 (T+1) L² exp(-A L^(1/7) / 7)`.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Sweep

open Torus Memory Memory.Invariant

variable {L T : ℕ}

/-- The place of a fault: a qubit in a round, or a wrong outcome of a vertex or of a plaquette. -/
abbrev Place (L T : ℕ) : Type :=
  ((Site 2 L × Fin 2) × Fin (T + 1)) ⊕ ((Site 2 L × Fin T) ⊕ (Site 2 L × Fin T))

/-- **The dual edge**: the edge that joins the two plaquettes at a qubit. -/
def dual : Site 2 L × Fin 2 ≃ Site 2 L × Fin 2 where
  toFun e := if e.2 = 0 then (e.1 - Pi.single 1 1, 1) else (e.1 - Pi.single 0 1, 0)
  invFun e := if e.2 = 0 then (e.1 + Pi.single 0 1, 1) else (e.1 + Pi.single 1 1, 0)
  left_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp
  right_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp

/-- **The syndrome of the dual chain is the syndrome of the plaquettes.** -/
theorem relBd_dual [NeZero L] (w : Site 2 L × Fin 2 → F2) (y : Site 2 L) :
    relBd ends noOpen (fun e => w (dual.symm e)) y =
      w (y, 0) + w (y + Pi.single 1 1, 0) + (w (y, 1) + w (y + Pi.single 0 1, 1)) := by
  rw [relBd_torus, Fin.sum_univ_two]
  have h1 : ∀ x : Site 2 L, dual.symm (x, 0) = (x + Pi.single 0 1, 1) := fun _ => rfl
  have h2 : ∀ x : Site 2 L, dual.symm (x, 1) = (x + Pi.single 1 1, 0) := fun _ => rfl
  simp only [h1, h2, sub_add_cancel]
  ring

/-- The place of a fault of the first type. -/
def place₁ : Fault 2 L T → Place L T
  | .inl (e, s) => .inl (e, s)
  | .inr a => .inr (.inl a)

/-- The place of a fault of the second type, which is given on the dual edges. -/
def place₂ : Fault 2 L T → Place L T
  | .inl (e, s) => .inl (dual.symm e, s)
  | .inr a => .inr (.inr a)

theorem place₁_injective : Function.Injective (place₁ (L := L) (T := T)) := by
  rintro (⟨e, s⟩ | a) (⟨e', s'⟩ | a') h <;> simp_all [place₁]

theorem place₂_injective : Function.Injective (place₂ (L := L) (T := T)) := by
  rintro (⟨e, s⟩ | a) (⟨e', s'⟩ | a') h <;> simp_all [place₂]

/-- **Some errors at the faulty places `Φ` are not corrected**: `X` are faults of the first type and
`Z` faults of the second type at these places, and one of the two copies of the machine fails. -/
def JointFails [NeZero L] {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) (Φ : Finset (Place L T)) :
    Prop :=
  ∃ X Z : Finset (Fault 2 L T), (∀ f ∈ X, place₁ f ∈ Φ) ∧ (∀ f ∈ Z, place₂ f ∈ Φ) ∧
    (RunFails M ℓ (F2.indicator X) ∨ RunFails M ℓ (F2.indicator Z))

/-- **Faults chosen at faulty places are local stochastic** with the same rate. -/
theorem _root_.IsLocalStochastic.choose_at {Loc Loc' : Type*} [Fintype Loc] [DecidableEq Loc]
    [Fintype Loc'] [DecidableEq Loc'] {w : Finset Loc → ℝ} {p : ℝ}
    (h : IsLocalStochastic w fun _ => p) (place : Loc' → Loc) (hinj : Function.Injective place)
    (g : Finset Loc → Finset Loc') (hg : ∀ Φ, ∀ f ∈ g Φ, place f ∈ Φ) :
    IsLocalStochastic (pathPushWeight g w) fun _ => p where
  nonneg Φ' := sum_nonneg fun Φ _ => by split_ifs; exacts [h.nonneg Φ, le_rfl]
  sum_eq_one := by
    have h1 := sum_pathPushWeight g w fun _ => True
    simp only [filter_true] at h1
    rw [h1, h.sum_eq_one]
  sum_superset_le S := by
    rw [sum_pathPushWeight]
    refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ).trans
      ((h.sum_superset_le (S.image place)).trans (le_of_eq ?_))
    · refine mem_filter.2 ⟨mem_univ _, fun l hl => ?_⟩
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hl
      exact hg Φ f ((mem_filter.1 hΦ).2 hf)
    · rw [prod_const, prod_const, card_image_of_injective _ hinj]

/-- Some faults at the faulty places `Φ` are not corrected. -/
def SomeFail [NeZero L] {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {Loc : Type*}
    (place : Fault 2 L T → Loc) (Φ : Finset Loc) : Prop :=
  ∃ X : Finset (Fault 2 L T), (∀ f ∈ X, place f ∈ Φ) ∧ RunFails M ℓ (F2.indicator X)

open Classical in
/-- **The worst choice of faults at faulty places** fails with the same probability. -/
theorem exists_fails_le [NeZero L] {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ} {p ε : ℝ}
    (hM : ∀ w : Finset (Fault 2 L T) → ℝ, IsLocalStochastic w (fun _ => p) →
      ∑ Φ with RunFails M ℓ (F2.indicator Φ), w Φ ≤ ε) {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    {w : Finset Loc → ℝ} (h : IsLocalStochastic w fun _ => p) (place : Fault 2 L T → Loc)
    (hinj : Function.Injective place) :
    ∑ Φ with SomeFail M ℓ place Φ, w Φ ≤ ε := by
  let g : Finset Loc → Finset (Fault 2 L T) := fun Φ =>
    if h : SomeFail M ℓ place Φ then h.choose else ∅
  have hg : ∀ Φ, ∀ f ∈ g Φ, place f ∈ Φ := by
    intro Φ f hf
    by_cases hex : SomeFail M ℓ place Φ
    · have h1 : g Φ = hex.choose := dite_eq_left hex
      exact hex.choose_spec.1 f (h1 ▸ hf)
    · have h1 : g Φ = ∅ := dite_eq_right hex
      rw [h1] at hf
      exact absurd hf (notMem_empty _)
  have h2 := hM _ (h.choose_at place hinj g hg)
  rw [sum_pathPushWeight] at h2
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ) h2
  have hex := (mem_filter.1 hΦ).2
  have h1 : g Φ = hex.choose := dite_eq_left hex
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [h1]
  exact hex.choose_spec.2

open Classical in
/-- **Two copies correct both types**, with twice the failure probability. -/
theorem joint_fails_le [NeZero L] {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ} {p ε : ℝ}
    (hM : ∀ w : Finset (Fault 2 L T) → ℝ, IsLocalStochastic w (fun _ => p) →
      ∑ Φ with RunFails M ℓ (F2.indicator Φ), w Φ ≤ ε)
    {w : Finset (Place L T) → ℝ} (h : IsLocalStochastic w fun _ => p) :
    ∑ Φ with JointFails M ℓ Φ, w Φ ≤ 2 * ε := by
  have h1 := exists_fails_le hM h place₁ place₁_injective
  have h2 := exists_fails_le hM h place₂ place₂_injective
  rw [two_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← sum_union_inter]
  refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
    fun Φ _ _ => h.nonneg Φ) (sum_nonneg fun Φ _ => h.nonneg Φ)
  obtain ⟨X, Z, hX, hZ, hf | hf⟩ := (mem_filter.1 hΦ).2
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, X, hX, hf⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, Z, hZ, hf⟩)

open Classical in
/-- **A translation-invariant memory for the toric code, for all Pauli errors.** For every
`L ≥ 5000` there is one machine without positions and without a clock, with at most `2 (log₂ L)²`
bits for every site and latency at most `L`, such that for every number `T` of rounds and all local
stochastic noise of rate `exp(-A)`, `A ≥ 92`, on the qubits and the outcomes, two copies of it, one
for each type of errors, fail with probability at most `2 (T+1) L² exp(-A L^(1/7) / 7)`. -/
theorem toric_invariant_memory_joint [NeZero L] (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 92 ≤ A → ∀ w : Finset (Place L T) → ℝ,
        IsLocalStochastic w (fun _ => Real.exp (-A)) →
          ∑ Φ with JointFails M ℓ Φ, w Φ ≤
            2 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 7))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := toric_invariant_memory hL
  exact ⟨B, hB, M, ℓ, h1, h2, fun T A hA w h => joint_fails_le (h3 T A hA) h⟩

end LocalDecoder.Sweep
