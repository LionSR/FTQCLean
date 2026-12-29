/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.WireScore

/-!
# How many Rydberg gates does a quantum memory need?

An arbitrary time window of a successful extraction is also a quantum
memory. Charge the interval between consecutive interactions on each
atom. Each interval contributes at most a constant times the coherence
time, irrespective of the number of single-qubit operations within it.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {l σ r : List (Op A)} {ν : PhaseNoise A}
  {tr : Trace (Machine params A)} {M : B → Pauli δ} {C : StabCode δ}
  {T₂ η b u : ℝ} {τ : Op A → ℕ} {g f : δ ↪ A} {a : A → F2}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

private theorem wire_budget (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c (l ++ σ ++ r) = some tr)
    (hM : C.IsGeneratedBy M) (hb : 1 ≤ b) (hb' : b ≤ 2) (hη : 0 < η)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    {K m : ℝ} (hcap : ∀ x : ℝ, 0 ≤ x → x * log (1 + (b - 1) * exp (-x)) ≤ K + x * m) :
    ((σ.map τ).sum : ℝ) * (C.numLogical * log b + log η - Fintype.card A * m) ≤
      (Fintype.card A + 2 * ((σ.map czCount).sum : ℝ)) * (T₂ * K) := by
  have h := event_time coupled τ hT (fun x => log (1 + (b - 1) * exp (-x))) l σ r
    (D := C.numLogical * log b + log η) hcap (by
      intro u v he
      rw [he] at hs
      exact hν.wire_log hT hM hb hb' hη hs)
  rw [count_coupled hr, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

/-- The elementary majorant is tight at `x = u`. -/
private theorem exp_tangent {x : ℝ} (hx : 0 ≤ x) (hu : u ≤ 1) :
    x * exp (-x) ≤ exp (-u) * (u ^ 2 + (1 - u) * x) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x - u))
    (add_nonneg (sq_nonneg u) (mul_nonneg (sub_nonneg.mpr hu) hx))
  have he : x ≤ exp (x - u) * (u ^ 2 + (1 - u) * x) := by
    linarith only [h, mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x - u))]
  rw [exp_sub] at he
  rw [exp_neg, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
  exact he.trans_eq (by ring)

/-- **Entangling-gate volume.** At fixed positive rate and success bounded
away from zero, long windows require order `k T / T₂` individual CZs.
Use any base between one and two. Taking the base down towards one
as the code grows improves the leading constant at fixed success. -/
theorem DephasesFor.cz_volume (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c (l ++ σ ++ r) = some tr)
    (hM : C.IsGeneratedBy M) (hb : 1 ≤ b) (hb' : b ≤ 2) (hη : 0 < η)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F)) :
    ((σ.map τ).sum : ℝ) * (C.numLogical * log b + log η) ≤
      (Fintype.card A + 2 * ((σ.map czCount).sum : ℝ)) * (T₂ * ((b - 1) * exp (-1))) := by
  suffices hcap : ∀ x : ℝ, 0 ≤ x →
      x * log (1 + (b - 1) * exp (-x)) ≤ (b - 1) * exp (-1) + x * 0 by
    simpa only [mul_zero, sub_zero] using wire_budget hν hT hr hM hb hb' hη hs hcap
  intro x hx
  have hb₀ := sub_nonneg.mpr hb
  have h := log_le_sub_one_of_pos (by positivity : 0 < 1 + (b - 1) * exp (-x))
  rw [add_sub_cancel_left] at h
  refine (mul_le_mul_of_nonneg_left h hx).trans ?_
  rw [mul_zero, add_zero, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hb₀
  simpa using exp_tangent hx (le_refl 1)

private theorem log_shift {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    log (1 + w) ≤ log (1 + z) + (w - z) / (1 + z) := by
  have hp : 0 < 1 + z := by positivity
  have hw' : 0 < 1 + w := by positivity
  have h := log_le_sub_one_of_pos (div_pos hw' hp)
  rw [log_div hw'.ne' hp.ne', div_sub_one hp.ne', add_sub_add_left_eq_sub] at h
  exact sub_le_iff_le_add'.mp h

private theorem log_tangent {x : ℝ} (hx : 0 ≤ x) (hu : u ≤ 1) (hb : 1 ≤ b) :
    let z := (b - 1) * exp (-u)
    x * log (1 + (b - 1) * exp (-x)) ≤
      u ^ 2 * (z / (1 + z)) + x * (log (1 + z) - u * (z / (1 + z))) := by
  let z := (b - 1) * exp (-u)
  have hb₀ := sub_nonneg.mpr hb
  have hz : 0 ≤ z := mul_nonneg hb₀ (exp_pos _).le
  have hh : x * ((b - 1) * exp (-x) - z) ≤ z * (u ^ 2 - u * x) := by
    rw [mul_sub, mul_left_comm]
    refine (sub_le_sub (mul_le_mul_of_nonneg_left (exp_tangent hx hu) hb₀) le_rfl).trans_eq ?_
    unfold z
    ring
  refine (mul_le_mul_of_nonneg_left
    (log_shift hz (mul_nonneg hb₀ (exp_pos _).le)) hx).trans ?_
  rw [mul_add, ← mul_div_assoc]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 1 + z))).trans_eq ?_
  change _ = u ^ 2 * (z / (1 + z)) + x * (log (1 + z) - u * (z / (1 + z)))
  ring

/-- **Short intervals at high rate.** If the mean charged duration per
interaction interval is at least `u T₂` with `0 ≤ u ≤ 1`, the test is no
better than the corresponding generating function for `N` independent
wires all of duration `u T₂`. Readout and local gate counts are arbitrary. -/
theorem DephasesFor.cz_threshold (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c (l ++ σ ++ r) = some tr)
    (hM : C.IsGeneratedBy M) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (ht : 0 < (σ.map τ).sum) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hmean : (Fintype.card A + 2 * ((σ.map czCount).sum : ℝ)) * T₂ * u ≤
      Fintype.card A * ((σ.map τ).sum : ℝ)) (g f : δ ↪ A) (a : A → F2)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    b ^ C.numLogical * ν.average params c (l ++ σ ++ r) (wordScore M g f a s F) ≤
      (1 + (b - 1) * exp (-u)) ^ Fintype.card A := by
  let z := (b - 1) * exp (-u)
  have hb₀ := zero_lt_one.trans_le hb
  have hz : 0 ≤ z := mul_nonneg (sub_nonneg.mpr hb) (exp_pos _).le
  by_contra! h
  have hη := pos_of_mul_pos_right (lt_trans (pow_pos (by positivity : 0 < 1 + z) _) h)
    (by positivity)
  have hx := log_lt_log (by positivity : 0 < (1 + z) ^ Fintype.card A) h
  rw [log_mul (by positivity) hη.ne', log_pow, log_pow] at hx
  have hw := wire_budget hν hT hr hM hb hb' hη le_rfl
    (fun _ h₀ => log_tangent h₀ hu' hb)
  have hi := mul_le_mul_of_nonneg_right hmean (by positivity : 0 ≤ u * (z / (1 + z)))
  have hlt := mul_lt_mul_of_pos_left hx (by exact_mod_cast ht : (0 : ℝ) < (σ.map τ).sum)
  unfold z at *
  linarith only [hw, hi, hlt]

end AtomArray.Transport.PhaseNoise
