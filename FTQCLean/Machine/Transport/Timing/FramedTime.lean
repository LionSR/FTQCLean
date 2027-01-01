/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.FramedCost
import FTQCLean.Machine.Transport.Timing.Good

/-!
# Exponential converse with unlimited classical processing

The only geometric clock in the main result is the sum of movement
time at the coherence-limited speed and gate reach per global pulse.
The conversion to an elapsed-time bound is separate. In particular a
large number of local measurements does not buy any extra transport.
-/

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {M : B → Pauli δ} {C : StabCode δ} {η T₂ : ℝ}
  {ν : PhaseNoise A} {g f : δ ↪ A} {r : A → F2} {t u v e R d a q z : ℕ}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

/-- The elapsed-time bound for a general power-law move limit.
It also applies when dephasing is absent. -/
theorem framed_time (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (he : 0 < e) (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hη : 1 < 2 ^ (t + 1) * η)
    (hs : η ≤ ν.average params c σ (wordScore M g f r s F)) :
    u ^ 2 * retained C d t ^ 2 * d ≤
      108 * Fintype.card δ * Fintype.card A * v ^ 2 * tr.totalDur ^ (2 * e) :=
  cost_time (framed_budget hp hsep hr hM hd hd' hη hs) (budget_le_time hr he hm hR hg)

omit [DecidableEq δ] in
private theorem good_budget {N H : ℕ} (hn : 0 < Fintype.card δ)
    (ha : Fintype.card δ ≤ a * C.numLogical) (hz : Fintype.card δ ≤ z * d)
    (hN : N ≤ q * C.numLogical) (ht : 4 * z * (t + 1) ≤ C.numLogical)
    (hb : retained C d t ^ 2 * d ≤ 108 * Fintype.card δ * N * H ^ 2) :
    Fintype.card δ ≤ 432 * a * q * z * H ^ 2 := by
  let n := Fintype.card δ
  let k := C.numLogical
  have hk : 0 < k := Nat.pos_of_mul_pos_left (hn.trans_le ha)
  have hz' := Nat.pos_of_mul_pos_right (hn.trans_le hz)
  have hd := Nat.pos_of_mul_pos_left (hn.trans_le hz)
  have hl : max 1 (2 * n / d) ≤ 2 * z := max_le (by omega) (by
    apply Nat.div_le_of_le_mul
    rw [mul_comm d, mul_assoc]
    exact Nat.mul_le_mul_left _ hz)
  have hl' : 2 * (max 1 (2 * n / d) * t) ≤ k := calc
    _ ≤ 2 * (2 * z * t) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right t hl)
    _ = 4 * z * t := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.le_succ t)).trans ht
  have hk' : k ≤ 2 * retained C d t := by
    change k ≤ 2 * (k - max 1 (2 * n / d) * t)
    omega
  apply le_of_mul_le_mul_right _ (pow_pos hk 2)
  calc
    _ ≤ z * d * (2 * retained C d t) ^ 2 := Nat.mul_le_mul hz (Nat.pow_le_pow_left hk' _)
    _ = 4 * z * (retained C d t ^ 2 * d) := by ring
    _ ≤ 4 * z * (108 * n * N * H ^ 2) := Nat.mul_le_mul_left _ hb
    _ ≤ 4 * z * (108 * (a * k) * (q * k) * H ^ 2) := by gcongr
    _ = _ := by ring

/-- **Movement or global pulses.** Above threshold, the two together
must have square-root scale. This does not require any relation between
the gate radius and the duration of a pulse. -/
theorem framed_motion (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (he : 0 < e) (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (ha : Fintype.card δ ≤ a * C.numLogical) (hz : Fintype.card δ ≤ z * d)
    (hN : Fintype.card A ≤ q * C.numLogical)
    (ht : 4 * z * (t + 1) ≤ C.numLogical)
    (hη : 1 < 2 ^ (t + 1) * η)
    (hs : η ≤ ν.average params c σ (wordScore M g f r s F)) :
    let w := overheadSpeed params v e T₂ q
    u ^ 2 * Fintype.card δ ≤
      432 * a * q * z * (w * (σ.map moving).sum + u * R * (σ.map pulsing).sum) ^ 2 ∧
    (u * R ≤ w * params.tRydberg →
      u ^ 2 * Fintype.card δ ≤ 432 * a * q * z * w ^ 2 * tr.totalDur ^ 2) := by
  by_cases hn : 0 < Fintype.card δ
  · have hA := hn.trans_le (Fintype.card_le_of_embedding g)
    have hz' := Nat.pos_of_mul_pos_right (hn.trans_le hz)
    have ht' := (Nat.mul_le_mul_right (t + 1) (show 4 ≤ 4 * z by omega)).trans ht
    have hb := good_budget hn ha hz hN ht (framed_budget hp hsep hr hM hd hd' hη hs)
    let w := overheadSpeed params v e T₂ q
    have hw := coherentSpeed_le (params := params) (v := v) (e := e) (q := (q : ℝ))
      hT hA (by exact_mod_cast hN) ht' hη
    have hh := (hν.linear hT hM (by omega) (dyadic_above_floor (by omega) hη)
      he hm (show u * 0 ≤ v * params.tRydberg ^ e by simp) hs).1
    have hm' : MovesWithin params c σ u (fun τ => w * τ ^ 1) := by
      intro i
      have hi := hh i
      cases ho : σ[i.val] with
      | move q τ =>
        rw [ho] at hi
        exact fun j => (hi j).trans (Nat.mul_le_mul_right _ hw)
      | _ => trivial
    have cost (L : ℕ) (hl : u * budget params c σ ≤ L) :
        u ^ 2 * Fintype.card δ ≤ 432 * a * q * z * L ^ 2 := by
      refine (Nat.mul_le_mul_left _ hb).trans ?_
      rw [mul_left_comm (u ^ 2), ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)
    refine ⟨cost _ (budget_le_active hr hm' hR), fun hg => ?_⟩
    have ht'' := budget_le_time hr (by decide : 0 < 1) hm' hR (by rwa [pow_one])
    rw [pow_one] at ht''
    simpa only [mul_pow, mul_assoc] using cost _ ht''
  simp [Nat.eq_zero_of_not_pos hn]

/-- **Unlimited record length and arbitrary Pauli frames.** At positive
rate and relative distance and bounded atom overhead, a time below this
square-root threshold forces exponentially small reference-test success. -/
theorem fast_frame_failure (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (he : 0 < e) (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (ha : Fintype.card δ ≤ a * C.numLogical) (hz : Fintype.card δ ≤ z * d)
    (hN : Fintype.card A ≤ q * C.numLogical)
    (ht : 4 * z * (t + 1) ≤ C.numLogical)
    (hg : u * R ≤ overheadSpeed params v e T₂ q * params.tRydberg)
    (hfast : 432 * a * q * z * overheadSpeed params v e T₂ q ^ 2 * tr.totalDur ^ 2 <
      u ^ 2 * Fintype.card δ) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) :
    2 ^ (t + 1) * ν.average params c σ (wordScore M g f r s F) ≤ 1 := by
  by_contra! hη
  exact hfast.not_ge ((framed_motion hp hsep hr hM hd hd' he hm hR hν hT ha hz hN ht hη
    le_rfl).2 hg)

end AtomArray.Transport
