/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.FiniteVLightCone
import FTQCLean.FT.LocalDecoder.Lake.FiniteVDecouple
import FTQCLean.FT.LocalDecoder.Lake.Background

/-!
# Background clearing at finite speed, given erosion

The multi-scale (Gács-type) clearing of `FTQCLean.FT.LocalDecoder.Lake.Background` carried over to
Lake's decoder at speed `v`. The erosion of an isolated set is taken as an explicit hypothesis,
`LakeFin.ErosionV`: the 1D form of Lake's Corollary 4.6, clearing in `C · width + C₀` steps from any
messages.

## Main results

* `LakeFin.Covered.phaseV`, **one phase**. Each island of level `k` is cleared. The full run agrees
  with the run of the island's neighbourhood alone (`LakeFin.Agree.iterate`, the light cone of
  width `v + 2` per step), and that run is cleared by erosion.
* `LakeFin.iterate_eq_empty_of_islandsV`: multi-scale clearing for any schedule `LakeFin.ScheduleV`.
* `LakeFin.iterate_eq_empty_of_islandsV'`, **explicit constants**: let `Q ≥ 2C + 2`, widths
  `2 Q^k` and isolation `μ Q^k` with `μ = μV v C C₀`. Then clearing takes `2 B Q^K` steps with
  `B = BV C C₀`, from any messages.

## Not proved here

`ErosionV` itself is a hypothesis, and as stated here it is **false**: `LakeFin.not_erosionV`
(`FiniteVErosionFalse.lean`) gives, for every `v ≥ 2` and all `C, C₀`, an island of width `v + 1`
whose stale messages keep it alive for as many steps as they are large. So the theorems of this file
hold only vacuously. Lake's Corollary 4.6 is not contradicted: it is proved for messages capped at
`⌈log₂ L⌉` (Sec. 4, eq. 13) and for the modified feedback rules (Def. 4.3), while `St` has uncapped
messages and the original rule (`docs/research/lake/lake_erosion_stale.md`). No "inside message"
hypothesis is needed: the light cone replaces the zone lemma.
-/

open Finset

namespace LakeFin

open LakeInf

/-- **Erosion at speed `v`, from arbitrary messages** (modelled on the 1D form of Lake's
Corollary 4.6, taken here as a hypothesis): an error set inside `[c, d)`, with any messages, is
cleared after `C (d - c) + C₀` steps. False for uncapped messages: `LakeFin.not_erosionV`. -/
def ErosionV (v C C₀ : ℕ) : Prop :=
  ∀ s : St, ∀ c d : ℤ, s.E ⊆ Ico c d → ∀ t : ℕ, (C : ℤ) * (d - c) + C₀ ≤ t →
    (runFrom v s t).E = ∅

/-- After `t` steps every error lies within distance `t` of an initial error. -/
theorem exists_near_runFrom (v : ℕ) (s : St) (t : ℕ) {e : ℤ} (he : e ∈ (runFrom v s t).E) :
    ∃ e' ∈ s.E, e - t ≤ e' ∧ e' ≤ e + t := by
  induction t generalizing e with
  | zero => exact ⟨e, by simpa [runFrom] using he, by simp, by simp⟩
  | succ t ih =>
    have hrun : runFrom v s (t + 1) = stepF v (runFrom v s t) := by
      simp only [runFrom]; rw [Function.iterate_succ_apply']
    rw [hrun] at he
    have h1 : ∃ e₁ ∈ (runFrom v s t).E, e - 1 ≤ e₁ ∧ e₁ ≤ e + 1 := by
      simp only [stepF, mem_union, mem_sdiff] at he
      rcases he with ⟨he, -⟩ | ⟨hf, -⟩
      · exact ⟨e, he, by omega, by omega⟩
      · exact near_of_mem_flipsF hf
    obtain ⟨e₁, he₁, h2, h3⟩ := h1
    obtain ⟨e', he', h4, h5⟩ := ih he₁
    exact ⟨e', he', by push_cast; omega, by push_cast; omega⟩

theorem runFrom_add (v : ℕ) (s : St) (a b : ℕ) :
    runFrom v s (a + b) = runFrom v (runFrom v s a) b := by
  simp only [runFrom]
  rw [add_comm, Function.iterate_add_apply]

section Islands

variable {ι : Type*} {lev : ι → ℕ} {c d : ι → ℤ} {P : ι → Finset ℤ}

/-- The schedule at speed `v`: phase `k` lasts `τ k` steps, long enough for the erosion bound on a
set of width `w k + 2 D k`. The isolation `M k` leaves a margin `g = M k - 2 D k` wider than the
light cone of the phase. -/
structure ScheduleV (v C C₀ : ℕ) (w M D : ℕ → ℤ) (τ : ℕ → ℕ) : Prop where
  D_zero : D 0 = 0
  D_succ : ∀ k, D (k + 1) = D k + τ k
  w_nonneg : ∀ k, 0 ≤ w k
  long : ∀ k, (C : ℤ) * (w k + 2 * D k) + C₀ ≤ τ k
  far : ∀ k, 2 * D k + (τ k : ℤ) * (v + 3) + 1 ≤ M k

theorem ScheduleV.D_nonneg {v C C₀ : ℕ} {w M D : ℕ → ℤ} {τ : ℕ → ℕ}
    (hs : ScheduleV v C C₀ w M D τ) (k : ℕ) : 0 ≤ D k := by
  induction k with
  | zero => rw [hs.D_zero]
  | succ k ih => rw [hs.D_succ]; omega

/-- **One phase at speed `v`.** Every island of level `k` is cleared, by comparing the full run with
the run of the island's neighbourhood alone (light cone) and the erosion hypothesis. -/
theorem Covered.phaseV {v C C₀ : ℕ} {w M D : ℕ → ℤ} {τ : ℕ → ℕ} (hE : ErosionV v C C₀)
    (hI : Islands lev c d P w M) (hs : ScheduleV v C C₀ w M D τ) {k : ℕ} {s : St}
    (hC : Covered lev P D k s.E) : Covered lev P D (k + 1) (runFrom v s (τ k)).E := by
  intro e he
  obtain ⟨e₀, he₀, h1, h2⟩ := exists_near_runFrom v s (τ k) he
  obtain ⟨j, hj, e', he', h3, h4⟩ := hC e₀ he₀
  rcases hj.lt_or_eq with hj | hj
  · exact ⟨j, hj, e', he', by rw [hs.D_succ]; omega, by rw [hs.D_succ]; omega⟩
  · exfalso
    have hD := hs.D_nonneg k
    have hw := hI.width j
    have hl := hI.le j
    have hfar := hs.far k
    have hlong := hs.long k
    have hCn : (0 : ℤ) ≤ C := by positivity
    have he'j := mem_Ico.1 (hI.sub j he')
    rw [← hj] at hw
    -- the neighbourhood of island `j`
    set lo := c j + D k - M k
    set hi := d j - D k + M k
    set s' : St := ⟨s.E.filter fun x => c j - D k ≤ x ∧ x < d j + D k,
      fun r => if lo ≤ r ∧ r < hi then s.mp r else 0,
      fun r => if lo ≤ r ∧ r < hi then s.mm r else 0⟩
    have hag : Agree s s' lo hi := by
      refine ⟨fun x hx1 hx2 => ?_, fun r h1 h2 => by simp [s', h1, h2],
        fun r h1 h2 => by simp [s', h1, h2]⟩
      simp only [s', mem_filter]
      constructor
      · intro hx
        refine ⟨hx, ?_⟩
        obtain ⟨i, hi', e'', he'', h5, h6⟩ := hC x hx
        rcases hI.iso j i ⟨e', he'⟩ (by omega) e'' he'' with h | h | h
        · have := mem_Ico.1 (hI.sub j h); omega
        · rw [← hj] at h; omega
        · rw [← hj] at h; omega
      · exact fun hx => hx.1
    -- the neighbourhood alone is cleared
    have hgone : (runFrom v s' (τ k)).E = ∅ := by
      refine hE s' (c j - D k) (d j + D k) (fun x hx => ?_) (τ k) ?_
      · simp only [s', mem_filter] at hx; exact mem_Ico.2 hx.2
      · have : (C : ℤ) * (d j + D k - (c j - D k)) ≤ C * (w k + 2 * D k) :=
          mul_le_mul_of_nonneg_left (by omega) hCn
        omega
    -- light cone: the full run agrees with it near the island
    have hcone := hag.iterate (v := v) (τ k)
    have hin := hcone.E e (by nlinarith) (by nlinarith)
    have : e ∈ (runFrom v s' (τ k)).E := hin.1 he
    rw [hgone] at this
    exact notMem_empty e this

/-- After phases `0, …, k - 1`, every error lies within `D k` of an error of an island of level at
least `k`. -/
theorem Covered.iterateV {v C C₀ : ℕ} {w M D : ℕ → ℤ} {τ : ℕ → ℕ} (hE : ErosionV v C C₀)
    (hI : Islands lev c d P w M) (hs : ScheduleV v C C₀ w M D τ) {s : St}
    (hC : Covered lev P D 0 s.E) (k : ℕ) :
    Covered lev P D k (runFrom v s (∑ j ∈ range k, τ j)).E := by
  induction k with
  | zero => simpa [runFrom] using hC
  | succ k ih =>
    rw [sum_range_succ, runFrom_add]
    exact LakeFin.Covered.phaseV hE hI hs ih

/-- **Multi-scale clearing at speed `v`, given erosion.** An error set made of the errors of
islands of levels `≤ K`, with the separations of `Islands` and a schedule as in `ScheduleV`, run
from any messages, is cleared after `∑_{k ≤ K} τ k` steps. -/
theorem iterate_eq_empty_of_islandsV {v C C₀ : ℕ} {w M D : ℕ → ℤ} {τ : ℕ → ℕ}
    (hE : ErosionV v C C₀) (hI : Islands lev c d P w M) (hs : ScheduleV v C C₀ w M D τ) {K : ℕ}
    (hK : ∀ i, (P i).Nonempty → lev i ≤ K) {s : St} (hcov : ∀ e ∈ s.E, ∃ j, e ∈ P j) :
    (runFrom v s (∑ j ∈ range (K + 1), τ j)).E = ∅ := by
  have h0 : Covered lev P D 0 s.E := fun e he => by
    obtain ⟨j, h1⟩ := hcov e he
    exact ⟨j, Nat.zero_le _, e, h1, by rw [hs.D_zero]; omega, by rw [hs.D_zero]; omega⟩
  rw [eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨j, hj, e', he', -, -⟩ := LakeFin.Covered.iterateV hE hI hs h0 (K + 1) e he
  have := hK j ⟨e', he'⟩
  omega

end Islands

/-! ### An explicit schedule -/

section Explicit

variable (v C C₀ Q : ℕ)

/-- `D (k + 1) = D k + τ k` with `τ k = C (2 Q^k + 2 D k) + C₀`. -/
def DV : ℕ → ℤ
  | 0 => 0
  | k + 1 => DV k + (C * (2 * (Q : ℤ) ^ k + 2 * DV k) + C₀)

/-- The phase length. -/
def τV (k : ℕ) : ℕ := ((C : ℤ) * (2 * (Q : ℤ) ^ k + 2 * DV C C₀ Q k) + C₀).toNat

/-- The isolation. -/
def MV (k : ℕ) : ℤ := 2 * DV C C₀ Q k + (τV C C₀ Q k : ℤ) * (v + 3) + 1

variable {C C₀ Q}

theorem DV_nonneg (k : ℕ) : 0 ≤ DV C C₀ Q k := by
  induction k with
  | zero => simp [DV]
  | succ k ih => simp only [DV]; positivity

theorem τV_eq (k : ℕ) : (τV C C₀ Q k : ℤ) = C * (2 * (Q : ℤ) ^ k + 2 * DV C C₀ Q k) + C₀ := by
  unfold τV
  have := DV_nonneg (C := C) (C₀ := C₀) (Q := Q) k
  rw [Int.toNat_of_nonneg (by positivity)]

theorem scheduleV : ScheduleV v C C₀ (fun k => 2 * (Q : ℤ) ^ k) (MV v C C₀ Q) (DV C C₀ Q)
    (τV C C₀ Q) where
  D_zero := rfl
  D_succ k := by rw [τV_eq]; rfl
  w_nonneg k := by positivity
  long k := by rw [τV_eq]
  far k := by simp only [MV]; omega

/-- With `Q ≥ 2 C + 2` the displacement is at most `(2 C + C₀) Q^k`. -/
theorem DV_le (hQ : 2 * C + 2 ≤ Q) (k : ℕ) :
    DV C C₀ Q k ≤ (2 * C + C₀ : ℤ) * (Q : ℤ) ^ k := by
  have hQ' : (2 * C + 2 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hC : (0 : ℤ) ≤ C := by positivity
  have hC0 : (0 : ℤ) ≤ C₀ := by positivity
  induction k with
  | zero => simp only [DV, pow_zero, mul_one]; positivity
  | succ k ih =>
    simp only [DV, pow_succ]
    set q : ℤ := (Q : ℤ) ^ k
    set A : ℤ := 2 * C + C₀
    have h1 : (1 : ℤ) ≤ q := one_le_pow₀ (by omega)
    have hA : 0 ≤ A * q := by positivity
    have h2 : (1 + 2 * (C : ℤ)) * DV C C₀ Q k ≤ (1 + 2 * C) * (A * q) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have h3 : (2 * (C : ℤ) + 2) * (A * q) ≤ (Q : ℤ) * (A * q) :=
      mul_le_mul_of_nonneg_right hQ' hA
    have h4 : (C₀ : ℤ) ≤ C₀ * q := le_mul_of_one_le_right hC0 h1
    nlinarith

/-- The constant of the phase lengths. -/
def BV (C C₀ : ℕ) : ℕ := 2 * C + 2 * C * (2 * C + C₀) + C₀

/-- The isolation constant. -/
def μV (v C C₀ : ℕ) : ℕ := 2 * (2 * C + C₀) + BV C C₀ * (v + 3) + 1

theorem τV_le (hQ : 2 * C + 2 ≤ Q) (k : ℕ) : (τV C C₀ Q k : ℤ) ≤ BV C C₀ * (Q : ℤ) ^ k := by
  rw [τV_eq]
  have hD := DV_le (C₀ := C₀) hQ k
  have h1 : (1 : ℤ) ≤ (Q : ℤ) ^ k := one_le_pow₀ (by omega)
  have hC : (0 : ℤ) ≤ C := by positivity
  have hC0 : (0 : ℤ) ≤ C₀ := by positivity
  have h2 : (C : ℤ) * DV C C₀ Q k ≤ C * ((2 * C + C₀) * (Q : ℤ) ^ k) :=
    mul_le_mul_of_nonneg_left hD hC
  have h4 : (C₀ : ℤ) ≤ C₀ * (Q : ℤ) ^ k := le_mul_of_one_le_right hC0 h1
  simp only [BV]
  push_cast
  nlinarith

theorem MV_le (hQ : 2 * C + 2 ≤ Q) (k : ℕ) : MV v C C₀ Q k ≤ μV v C C₀ * (Q : ℤ) ^ k := by
  have hD := DV_le (C₀ := C₀) hQ k
  have hτ := τV_le (C₀ := C₀) hQ k
  have h1 : (1 : ℤ) ≤ (Q : ℤ) ^ k := one_le_pow₀ (by omega)
  have h3 : (τV C C₀ Q k : ℤ) * (v + 3) ≤ (BV C C₀ * (Q : ℤ) ^ k) * (v + 3) :=
    mul_le_mul_of_nonneg_right hτ (by positivity)
  simp only [MV, μV]
  push_cast
  nlinarith

theorem sum_τV_le (hQ : 2 * C + 2 ≤ Q) (K : ℕ) :
    (∑ k ∈ range (K + 1), (τV C C₀ Q k : ℤ)) ≤ 2 * BV C C₀ * (Q : ℤ) ^ K := by
  have hQ2 : (2 : ℤ) ≤ Q := by exact_mod_cast (by omega : 2 ≤ Q)
  have hB : (0 : ℤ) ≤ BV C C₀ := by positivity
  induction K with
  | zero =>
    have := τV_le (C₀ := C₀) hQ 0
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one] at this ⊢
    linarith
  | succ K ih =>
    rw [sum_range_succ]
    have := τV_le (C₀ := C₀) hQ (K + 1)
    have hq : (0 : ℤ) ≤ (Q : ℤ) ^ K := by positivity
    have h5 : 2 * (BV C C₀ : ℤ) * (Q : ℤ) ^ K * 2 ≤ 2 * BV C C₀ * (Q : ℤ) ^ K * Q :=
      mul_le_mul_of_nonneg_left hQ2 (by positivity)
    rw [pow_succ] at this ⊢
    nlinarith

end Explicit

theorem runFrom_empty (v : ℕ) (s : St) (hs : s.E = ∅) (t : ℕ) : (runFrom v s t).E = ∅ := by
  induction t with
  | zero => simpa [runFrom] using hs
  | succ t ih =>
    have hrun : runFrom v s (t + 1) = stepF v (runFrom v s t) := by
      simp only [runFrom]; rw [Function.iterate_succ_apply']
    rw [hrun]
    simp only [stepF, ih]
    have : anyons (∅ : Finset ℤ) = ∅ := by ext x; simp [mem_anyons]
    simp [this, flipsF]

/-- **Multi-scale clearing at speed `v`, explicit constants, given erosion.** Let erosion hold with
constants `C, C₀`, and let `Q ≥ 2 C + 2`. Islands of level `k` have boxes of width at most
`2 Q^k`, and isolation `μ Q^k` with `μ = μV v C C₀`. Then an error set made of the errors of islands
of level at most `K`, run from any messages, is cleared after `2 B Q^K` steps, `B = BV C C₀`. -/
theorem iterate_eq_empty_of_islandsV' {v C C₀ Q : ℕ} (hE : ErosionV v C C₀) (hQ : 2 * C + 2 ≤ Q)
    {ι : Type*} {lev : ι → ℕ} {c d : ι → ℤ} {P : ι → Finset ℤ}
    (hI : Islands lev c d P (fun k => 2 * (Q : ℤ) ^ k) (fun k => μV v C C₀ * (Q : ℤ) ^ k)) {K : ℕ}
    (hK : ∀ i, (P i).Nonempty → lev i ≤ K) {s : St} (hcov : ∀ e ∈ s.E, ∃ j, e ∈ P j) {t : ℕ}
    (ht : 2 * BV C C₀ * Q ^ K ≤ t) : (runFrom v s t).E = ∅ := by
  have hI' := hI.mono (M := MV v C C₀ Q) fun k => MV_le (v := v) (C₀ := C₀) hQ k
  have h0 := iterate_eq_empty_of_islandsV hE hI' (scheduleV v (C := C) (C₀ := C₀) (Q := Q)) hK hcov
  have hT : ∑ j ∈ range (K + 1), τV C C₀ Q j ≤ t := by
    have := sum_τV_le (C₀ := C₀) hQ K
    have ht' : (2 * BV C C₀ * (Q : ℤ) ^ K : ℤ) ≤ t := by exact_mod_cast ht
    have h2 : ((∑ j ∈ range (K + 1), τV C C₀ Q j : ℕ) : ℤ) ≤ t := by push_cast; omega
    exact_mod_cast h2
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [runFrom_add]
  exact runFrom_empty v _ h0 u

end LakeFin
