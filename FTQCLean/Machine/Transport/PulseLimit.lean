/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.WireScore
import FTQCLean.Machine.Transport.FramedTime

/-!
# A pulse clock that cannot be reset by single-qubit control

During a string without nonempty Rydberg pulses every wire accrues
at least the entire charged duration. The constraint on such a string
does not depend on the number of moves, Raman operations or measured bits.
-/

open Finset Real

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ η : ℝ} {τ : Op A → ℕ}
  {ν : PhaseNoise A} {g f : δ ↪ A} {r : A → F2} {t u v e R d a q z : ℕ}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

/-- Dephasing on moves suffices for every charged-window bound. -/
theorem PhaseNoise.MovesDephase.dephasesFor (h : ν.MovesDephase T₂) :
    ν.DephasesFor T₂ moving := by
  intro o ho
  cases o with
  | move q t => exact h q t
  | _ => exact (ho rfl).elim

omit [Fintype A] [DecidableEq A] in
private theorem sum_between {L : ℕ}
    (h : ∀ l m r, σ = l ++ m ++ r → (∀ o ∈ m, pulsing o = 0) → (m.map moving).sum ≤ L) :
    (σ.map moving).sum ≤ ((σ.map pulsing).sum + 1) * L := by
  suffices aux : ∀ l m r, σ = l ++ m ++ r → (∀ o ∈ m, pulsing o = 0) →
      (m.map moving).sum + (r.map moving).sum ≤ ((r.map pulsing).sum + 1) * L by
    simpa using aux [] [] σ rfl (by simp)
  intro l m r
  induction r generalizing l m with
  | nil =>
    intro he hm
    simpa using h l m [] he hm
  | cons o r ih =>
    intro he hm
    by_cases ho : pulsing o = 0
    · have hu := ih l (m ++ [o]) (by simpa using he) (by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hm _ hb
        rw [List.mem_singleton.mp hb]
        exact ho)
      simpa [ho, add_assoc] using hu
    have hz : moving o = 0 := by cases o <;> first | rfl | exact (ho rfl).elim
    have hh := h l m (o :: r) he hm
    have hu := ih (l ++ m ++ [o]) [] (by simpa using he) (by simp)
    simp only [List.map_nil, List.sum_nil, zero_add] at hu
    rw [List.map_cons, List.sum_cons, hz, zero_add, List.map_cons, List.sum_cons,
      add_assoc, add_mul]
    exact Nat.add_le_add (hh.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ho))) hu

private theorem free_interval {l m r : List (Op A)}
    (hr : Schedule.run (Machine params A) c (l ++ m ++ r) = some tr)
    (hm : ∀ o ∈ m, pulsing o = 0) (τ : Op A → ℕ) (i : A) :
    (m.map τ).sum ≤ remaining coupled τ (m ++ r) i := by
  have h (o : Op A) (ho : o ∈ m) : coupled o = ∅ := by
    have hz := hm o ho
    have hc : czCount o = 0 := by
      cases o with
      | rydberg ps =>
        cases ps with
        | nil => rfl
        | cons => exact False.elim (one_ne_zero hz)
      | _ => rfl
    have h' : o ∈ l ++ m ++ r := by simp [ho]
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h'
    apply card_eq_zero.mp
    rw [← hk] at hc ⊢
    exact (card_coupled (Schedule.run_all_valid _ _ _ hr k)).trans
      ((congrArg (2 * ·) hc).trans (mul_zero _))
  clear hr hm
  induction m with
  | nil => exact Nat.zero_le _
  | cons o m ih =>
    rw [List.map_cons, List.sum_cons, List.cons_append, remaining_cons, carry,
      h o List.mem_cons_self, ite_eq_right (notMem_empty i), Pi.add_apply]
    exact Nat.add_le_add_left (ih fun _ hg => h _ (List.mem_cons_of_mem _ hg)) _

/-- Even a sequence of arbitrarily short moves with interleaved local
controls cannot exceed this uninterrupted phase-storage limit. -/
theorem PhaseNoise.DephasesFor.free_window (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    {l m r' : List (Op A)}
    (hr : Schedule.run (Machine params A) c (l ++ m ++ r') = some tr)
    (hM : C.IsGeneratedBy M) (hm : ∀ o ∈ m, pulsing o = 0)
    (g f : δ ↪ A) (r : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) :
    2 ^ C.numLogical * ν.average params c (l ++ m ++ r') (wordScore M g f r s F) ≤
      (1 + exp (-((m.map τ).sum / T₂))) ^ Fintype.card A := by
  rw [List.append_assoc]
  refine le_trans ?_ (pow_le_pow_right₀ (le_add_of_nonneg_right (exp_pos _).le)
    (card_le_univ (activeWires g f l (m ++ r'))))
  rw [← prod_const]
  refine (hν.wire_score hT hM (by norm_num : (1 : ℝ) ≤ 2) le_rfl
    g f r s F params c l (m ++ r')).trans ?_
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
  have hi := (free_interval hr hm τ i).trans (Nat.le_add_left _ (elapsed coupled τ l i))
  exact add_le_add le_rfl (exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) hT.le)))

/-- Maximum total motion per gap between nonempty global pulses for
an overhead of at most `q` atoms per logical qubit. -/
noncomputable def pulseGap (T₂ : ℝ) (q : ℕ) : ℕ :=
  ⌊T₂ * log (2 * q / log 2)⌋₊

theorem PhaseNoise.MovesDephase.pulse_gap (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hN : Fintype.card A ≤ q * C.numLogical)
    (ht : 2 * (t + 1) ≤ C.numLogical) (hη : 1 < 2 ^ (t + 1) * η)
    (hs : η ≤ ν.average params c σ (wordScore M g f r s F)) :
    (σ.map moving).sum ≤ ((σ.map pulsing).sum + 1) * pulseGap T₂ q := by
  apply sum_between
  intro l m r' he hm
  rw [he] at hr hs
  let x : ℝ := (m.map moving).sum / T₂
  have hx := exp_pos (-x)
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  have hη' := pos_of_mul_pos_right (zero_lt_one.trans hη) (by positivity)
  have hw := (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 ^ C.numLogical)).trans
    (hν.dephasesFor.free_window hT hr hM hm g f r s F)
  have hw' := log_le_log (by positivity) hw
  rw [log_mul (by positivity) hη'.ne', log_pow, log_pow] at hw'
  have hl := log_lt_log zero_lt_one hη
  rw [log_one, log_mul (by positivity) hη'.ne', log_pow] at hl
  have hd : (C.numLogical : ℝ) * log 2 ≤ 2 * (Fintype.card A * exp (-x)) := by
    have hm' : 2 * ((t + 1 : ℕ) : ℝ) ≤ C.numLogical := by exact_mod_cast ht
    have hp : log (1 + exp (-x)) ≤ exp (-x) := by
      simpa using log_le_sub_one_of_pos (by positivity : 0 < 1 + exp (-x))
    linarith only [hw', hl, mul_le_mul_of_nonneg_right hm' h₂.le,
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]
  have hn : (Fintype.card A : ℝ) ≤ q * (C.numLogical : ℝ) := by exact_mod_cast hN
  have hk : 0 < (C.numLogical : ℝ) := by exact_mod_cast (by omega : 0 < C.numLogical)
  have hg : exp x ≤ 2 * q / log 2 := by
    rw [le_div_iff₀ h₂]
    apply le_of_mul_le_mul_left _ hk
    rw [exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ (exp_pos x)] at hd
    linarith only [hd, hn]
  have hg' := log_le_log (exp_pos x) hg
  rw [log_exp] at hg'
  unfold x at hg'
  exact Nat.le_floor ((div_le_iff₀' hT).mp hg')

/-- **A pulse count, independent of total elapsed time.** Let `P` be the
number of nonempty Rydberg matchings. With bounded overhead and fixed
physical parameters, sub-square-root `P` forces exponential failure on
positive-rate, linear-distance codes. Neither the duration of idle steps
nor the number of local gates and classical records is restricted. -/
theorem few_pulses_failure (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (he : 0 < e) (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (ha : Fintype.card δ ≤ a * C.numLogical) (hz : Fintype.card δ ≤ z * d)
    (hN : Fintype.card A ≤ q * C.numLogical)
    (ht : 4 * z * (t + 1) ≤ C.numLogical)
    (hP : let P := (σ.map pulsing).sum
      let W := overheadSpeed params v e T₂ q
      432 * a * q * z * (W * ((P + 1) * pulseGap T₂ q) + u * R * P) ^ 2 <
        u ^ 2 * Fintype.card δ)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    2 ^ (t + 1) * ν.average params c σ (wordScore M g f r s F) ≤ 1 := by
  by_contra! hη
  have hn := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hP)
  have hz' := Nat.pos_of_mul_pos_right (hn.trans_le hz)
  have ht' := (Nat.mul_le_mul_right (t + 1) (show 2 ≤ 4 * z by omega)).trans ht
  have hgap := hν.pulse_gap hT hr hM hN ht' hη le_rfl
  have hc := (framed_motion hp hsep hr hM hd hd' he hm hR hν hT ha hz hN ht hη le_rfl).1
  refine hP.not_ge (hc.trans ?_)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hgap) _) _)

end AtomArray.Transport
