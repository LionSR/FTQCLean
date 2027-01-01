/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.TeleportNoise
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Threshold

/-!
# Both sectors of the four-dimensional toric code

Qubits are on the faces of `(ℤ/L)^4`. The syndrome of the `Z` errors is on the edges, that of the
`X` errors on the 3-cells. The map `dualCell` takes a cell with the directions `S` to the cell with
the directions `Sᶜ`, so faces to faces and 3-cells to edges. It takes the second sector to the
first one.

* `coboundary`, `coerrors`: the syndrome and the noisy process of the second sector. The rule is a
  rule of the class `IsEroding` for the dual lattice.
* `threshold_first`, `threshold_second`: the threshold for each sector.
* `threshold_both`: **the four-dimensional toric code with a local rule of Toom type in both
  sectors is a quantum memory**, for one joint local stochastic distribution of all errors of the
  qubits and all measurement errors.
* `threshold_toomRule`: the same for Toom's rule.

## Sources and comparison

* E. Dennis, A. Kitaev, A. Landahl and J. Preskill, arXiv:quant-ph/0110143, Section X, propose the
  four-dimensional toric code with local rules and argue for a threshold. Their isotropic random
  rule is **not** covered here; for rules of Toom type they say that such rules are possible.
* C. Ahn (thesis, 2004) studied Toom's rule for this code. We did not have access to the thesis.
  N. Drechsler, Y. Oreg and D. Aharonov, arXiv:2610.05589, quote the rule (Definition 6.2,
  `toomRule` here) and an exponential bound (Proposition 6.4), which they use without proof.
* D. Ponarovsky, arXiv:2610.38847, Theorem 6.3, claims a threshold for a different local rule, also
  with logical gates. The faults there are between the cycles of the correction; errors of the
  measurement records are not mentioned separately.
-/

open Finset hiding restrict
open ConstantOverheadTeleport

namespace SweepRule.Dim

variable {d L T : ℕ}

/-! ### The dual lattice -/

/-- The dual cell. -/
def dualCell (c : Cell d L) : Cell d L := (-c.1, c.2ᶜ)

theorem dualCell_dualCell (c : Cell d L) : dualCell (dualCell c) = c := by simp [dualCell]

/-- The chain on the dual lattice. -/
def dual (E : Cell d L → F2) (c : Cell d L) : F2 := E (dualCell c)

theorem dual_dual (E : Cell d L → F2) : dual (dual E) = E :=
  funext fun c => congrArg E (dualCell_dualCell c)

theorem dual_add (E E' : Cell d L → F2) : dual (E + E') = dual E + dual E' := rfl

/-- The coboundary of a chain: the syndrome of `X` errors. -/
def coboundary (E : Cell d L → F2) (c : Cell d L) : F2 :=
  ∑ i ∈ c.2, (E (c.1, c.2.erase i) + E (c.1 + e i, c.2.erase i))

theorem boundary_dual (E : Cell d L → F2) : boundary (dual E) = dual (coboundary E) := by
  funext ⟨v, S⟩
  refine sum_congr rfl fun i _ => ?_
  simp only [dual, dualCell, compl_insert, neg_sub, neg_add_eq_sub]

theorem dual_boundary (E : Cell d L → F2) : dual (boundary E) = coboundary (dual E) := by
  rw [← dual_dual (coboundary (dual E)), ← boundary_dual, dual_dual]

/-- **The noisy process of the second sector.** The syndrome is the coboundary, and the rule is
applied on the dual lattice. -/
def coerrors (φ : ℕ → (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2)
    (N M : ℕ → Cell d L → F2) : ℕ → Cell d L → F2
  | 0 => 0
  | t + 1 => coerrors φ N M t + N t +
      dual (correction (φ t) (dual (coboundary (coerrors φ N M t + N t) + M t)))

theorem dual_coerrors (φ : ℕ → (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2)
    (N M : ℕ → Cell d L → F2) (t : ℕ) :
    dual (coerrors φ N M t) = errors φ (fun t => dual (N t)) (fun t => dual (M t)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [coerrors, dual_add, dual_dual, dual_add, dual_add, ← boundary_dual, dual_add, ih, errors]

/-! ### Both sectors in dimension four -/

/-- The locations of faults for both sectors: `false` for the first one, with `Z` errors on faces
and measurement errors on edges, `true` for the second one, with `X` errors on faces and measurement
errors on 3-cells. -/
abbrev Loc₂ (T L : ℕ) := Fin T × Bool × Cell 4 L

/-- The faults of the first sector. -/
def first (l : Loc T 4 L) : Loc₂ T L := (l.1, false, l.2)

/-- The faults of the second sector, on the dual lattice. -/
def second (l : Loc T 4 L) : Loc₂ T L := (l.1, true, dualCell l.2)

theorem first_injective : Function.Injective (first (T := T) (L := L)) := by
  rintro ⟨t, c⟩ ⟨t', c'⟩ h
  simpa [first] using h

theorem second_injective : Function.Injective (second (T := T) (L := L)) := by
  rintro ⟨t, c⟩ ⟨t', c'⟩ h
  simp only [second, Prod.mk.injEq, true_and] at h
  exact Prod.ext h.1 (by rw [← dualCell_dualCell c, h.2, dualCell_dualCell])

/-- The errors of the kind `b` on the cells with `k` directions. -/
noncomputable def faults (b : Bool) (k : ℕ) (Φ : Finset (Loc₂ T L)) (t : ℕ) (c : Cell 4 L) : F2 :=
  open Classical in if #c.2 = k ∧ ∃ h : t < T, (⟨t, h⟩, b, c) ∈ Φ then 1 else 0

variable [NeZero L]

theorem mem_first {Φ : Finset (Loc₂ T L)} {l : Loc T 4 L} :
    l ∈ restrict first Φ ↔ (l.1, false, l.2) ∈ Φ :=
  ConstantOverheadTeleport.mem_restrict

theorem mem_second {Φ : Finset (Loc₂ T L)} {l : Loc T 4 L} :
    l ∈ restrict second Φ ↔ (l.1, true, dualCell l.2) ∈ Φ :=
  ConstantOverheadTeleport.mem_restrict

theorem newErrors_restrict_first (Φ : Finset (Loc₂ T L)) :
    newErrors (restrict first Φ) = faults false 2 Φ := by
  funext t c
  classical
  exact if_congr (and_congr_right' (exists_congr fun _ => mem_first)) rfl rfl

theorem measurementErrors_restrict_first (Φ : Finset (Loc₂ T L)) :
    measurementErrors (restrict first Φ) = faults false 1 Φ := by
  funext t c
  classical
  exact if_congr (and_congr_right' (exists_congr fun _ => mem_first)) rfl rfl

omit [NeZero L] in
theorem card_dualCell (c : Cell 4 L) {k j : ℕ} (h : k + j = 4) :
    #(dualCell c).2 = k ↔ #c.2 = j := by
  have h1 := card_compl_add_card c.2
  rw [Fintype.card_fin] at h1
  change #c.2ᶜ = k ↔ _
  omega

theorem newErrors_restrict_second (Φ : Finset (Loc₂ T L)) :
    newErrors (restrict second Φ) = fun t => dual (faults true 2 Φ t) := by
  funext t c
  classical
  exact if_congr (and_congr (card_dualCell c (k := 2) (j := 2) rfl).symm
    (exists_congr fun _ => mem_second)) rfl rfl

theorem measurementErrors_restrict_second (Φ : Finset (Loc₂ T L)) :
    measurementErrors (restrict second Φ) = fun t => dual (faults true 3 Φ t) := by
  funext t c
  classical
  exact if_congr (and_congr (card_dualCell c (k := 3) (j := 1) rfl).symm
    (exists_congr fun _ => mem_second)) rfl rfl

/-- The errors of the first sector are a stabilizer: a boundary of 3-cells. -/
def Success₁ (φ : ℕ → (Cell 4 L → F2) → Vertex 4 L → Finset (Fin 4) → F2)
    (Φ : Finset (Loc₂ T L)) (n : ℕ) : Prop :=
  ∃ C, IsChain 3 C ∧ boundary C = errors φ (faults false 2 Φ) (faults false 1 Φ) n

/-- The errors of the second sector are a stabilizer: a coboundary of edges. -/
def Success₂ (ψ : ℕ → (Cell 4 L → F2) → Vertex 4 L → Finset (Fin 4) → F2)
    (Φ : Finset (Loc₂ T L)) (n : ℕ) : Prop :=
  ∃ C, IsChain 1 C ∧ coboundary C = coerrors ψ (faults true 2 Φ) (faults true 3 Φ) n

variable {φ ψ : ℕ → (Cell 4 L → F2) → Vertex 4 L → Finset (Fin 4) → F2}

/-- The second sector is the first sector of the dual lattice. -/
theorem success₂_of_dual {Φ : Finset (Loc₂ T L)} {n : ℕ}
    (h : ∃ C, IsChain 3 C ∧ boundary C = errors ψ (newErrors (restrict second Φ))
      (measurementErrors (restrict second Φ)) n) : Success₂ ψ Φ n := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨dual C, fun c hc => (card_dualCell c (k := 3) rfl).1 (hC _ hc), ?_⟩
  rw [← dual_boundary, h, newErrors_restrict_second, measurementErrors_restrict_second,
    ← dual_coerrors, dual_dual]

variable {P : Finset (Loc₂ T L) → ℝ} {p : ℝ}

/-- The bound of `threshold` for the failure probability in dimension four. -/
noncomputable def failureBound (T L : ℕ) (p : ℝ) : ℝ :=
  T * L ^ 4 * (p / thresholdRate 4) ^ (((L / 4 : ℕ) : ℝ) / (2 * rate 4 * placeCount 4))

open Classical in
/-- **The threshold for the first sector**, for a joint distribution of all faults. -/
theorem threshold_first (hL : 8 ≤ L) (hφ : ∀ t, IsEroding (φ t))
    (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p) (hp0 : p ≤ thresholdRate 4) :
    ∑ Φ with ¬ Success₁ φ Φ (T + L), P Φ ≤ failureBound T L p := by
  have h := threshold (by norm_num) hL hφ
    (isLocalStochastic_fiberWeight_restrict hP first_injective) hp hp0
  rw [sum_fiberWeight_filter] at h
  unfold failureBound
  refine (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun Φ _ h1 h2 => h1 ?_)
    fun Φ _ _ => hP.nonneg Φ).trans h
  rw [newErrors_restrict_first, measurementErrors_restrict_first] at h2
  exact h2

open Classical in
/-- **The threshold for the second sector**, for a joint distribution of all faults. -/
theorem threshold_second (hL : 8 ≤ L) (hψ : ∀ t, IsEroding (ψ t))
    (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p) (hp0 : p ≤ thresholdRate 4) :
    ∑ Φ with ¬ Success₂ ψ Φ (T + L), P Φ ≤ failureBound T L p := by
  have h := threshold (by norm_num) hL hψ
    (isLocalStochastic_fiberWeight_restrict hP second_injective) hp hp0
  rw [sum_fiberWeight_filter] at h
  unfold failureBound
  exact (sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ fun Φ _ h1 h2 => h1 (success₂_of_dual h2))
    fun Φ _ _ => hP.nonneg Φ).trans h

open Classical in
/-- The union bound for two failures. -/
theorem sum_not_and_le (hP : ∀ Φ, 0 ≤ P Φ) (A B : Finset (Loc₂ T L) → Prop) :
    ∑ Φ with ¬ (A Φ ∧ B Φ), P Φ ≤ ∑ Φ with ¬ A Φ, P Φ + ∑ Φ with ¬ B Φ, P Φ := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun Φ _ => ?_
  have := hP Φ
  by_cases hA : A Φ <;> by_cases hB : B Φ <;> simp [hA, hB, this]

open Classical in
/-- **The four-dimensional toric code with local rules of Toom type is a quantum memory.**

The qubits are on the faces of `(ℤ/L)^4`, `L ≥ 8`. In each of `T` rounds there are new errors of
the qubits, all checks are measured once with errors, and in each sector one deterministic local
rule of the class `IsEroding` is applied once, without any memory of earlier records. `L` rounds
without faults follow. The faults of both sectors have any joint distribution with
`P(S ⊆ Φ) ≤ p ^ #S`, `p ≤ thresholdRate 4`. Then the probability that the remaining error of one of
the sectors is not a stabilizer is at most
`2 T L^4 (p / thresholdRate 4) ^ (⌊L/4⌋ / const)`.

A `Y` error is two faults here. If every qubit has a `Y` error with probability `q`, the hypothesis
holds with `p = √q`, not with `p = q`.

Dennis, Kitaev, Landahl and Preskill (arXiv:quant-ph/0110143, Section X) argue for such a
threshold for another, isotropic rule; that rule is not in the class. For Toom's rule
(`isEroding_toomRule`) arXiv:2610.05589 imports a bound of this kind, Proposition 6.4, from Ahn's
thesis, which we have not read. That bound is for one round, given that there was no failure before,
and it reads the class with a decoder and not with `L` rounds without faults.

The rules sweep in the direction `(1, …, 1)` of the lattice and of the dual lattice, the positive
orientation of Definition 6.2. The other directions follow by reflections; this is not
formalized. -/
theorem threshold_both (hL : 8 ≤ L) (hφ : ∀ t, IsEroding (φ t)) (hψ : ∀ t, IsEroding (ψ t))
    (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p) (hp0 : p ≤ thresholdRate 4) :
    ∑ Φ with ¬ (Success₁ φ Φ (T + L) ∧ Success₂ ψ Φ (T + L)), P Φ ≤ 2 * failureBound T L p := by
  rw [two_mul]
  exact (sum_not_and_le hP.nonneg _ _).trans
    (add_le_add (threshold_first hL hφ hP hp hp0) (threshold_second hL hψ hP hp hp0))

open Classical in
/-- **Toom's rule in both sectors**, the rule that arXiv:2610.05589 quotes in Definition 6.2. -/
theorem threshold_toomRule (hL : 8 ≤ L) (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p)
    (hp0 : p ≤ thresholdRate 4) :
    ∑ Φ with ¬ (Success₁ (fun _ => toomRule) Φ (T + L) ∧ Success₂ (fun _ => toomRule) Φ (T + L)),
      P Φ ≤ 2 * failureBound T L p :=
  threshold_both hL (fun _ => isEroding_toomRule) (fun _ => isEroding_toomRule) hP hp hp0

end SweepRule.Dim
