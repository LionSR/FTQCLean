/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.Memory

/-!
# Dephasing turns an acceleration bound into a speed bound

An uninterrupted move longer than the storage horizon is ruled out
by the measured quality of extraction. This linearizes any power-law
motion cap. A gate has its own time scale and remains covered even if
its duration exceeds the storage horizon.
-/

open Finset KrausFamily LocalCode

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ η : ℝ}
  {ν : PhaseNoise A} {g f : δ ↪ A} {a : A → F2} {t u v e d R : ℕ}

/-- Conversion of the motion coefficient to the linear regime at cutoff `L`. -/
def speed (params : Params) (v e L : ℕ) : ℕ :=
  v * (max params.tRydberg L) ^ (e - 1)

private theorem speed_le {L τ : ℕ} (he : 0 < e) (ht : τ ≤ max params.tRydberg L) :
    v * τ ^ e ≤ speed params v e L * τ ^ 1 := by
  have h : τ ^ e = τ ^ (e - 1) * τ := by rw [← pow_succ, Nat.sub_add_cancel he]
  rw [h, speed, pow_one, mul_assoc]
  exact Nat.mul_le_mul_left v (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _))

/-- Bound every checked movement and the gate radius by the same speed. -/
theorem MovesWithin.linear {L : ℕ} (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (he : 0 < e) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hs : ∀ q τ, .move q τ ∈ σ → τ ≤ L) :
    MovesWithin params c σ u (fun τ => speed params v e L * τ ^ 1) ∧
      u * R ≤ speed params v e L * params.tRydberg ^ 1 := by
  refine ⟨fun i => ?_, hg.trans (speed_le he (le_max_left _ _))⟩
  have h := hm i
  have ho : σ[i.val] ∈ σ := List.getElem_mem i.isLt
  cases hσ : σ[i.val] with
  | move q τ =>
    rw [hσ] at h ho
    exact fun j => (h j).trans (speed_le he ((hs _ _ ho).trans (le_max_right _ _)))
  | _ => trivial

/-- The velocity certified by a success probability of at least `η`. -/
noncomputable def coherentSpeed (params : Params) (v e : ℕ) (T₂ : ℝ) (N k : ℕ) (η : ℝ) : ℕ :=
  speed params v e (horizon T₂ N (phaseDemand (2 ^ k) η))

theorem PhaseNoise.MovesDephase.linear (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (hk : 0 < C.numLogical) (hη : 1 < 2 ^ C.numLogical * η)
    (he : 0 < e) (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hg : u * R ≤ v * params.tRydberg ^ e)
    {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}
    (hs : η ≤ ν.average params c σ (wordScore M g f a s F)) :
    let w := coherentSpeed params v e T₂ (Fintype.card A) C.numLogical η
    MovesWithin params c σ u (fun τ => w * τ ^ 1) ∧ u * R ≤ w * params.tRydberg ^ 1 :=
  hm.linear he hg fun _ _ ho => le_horizon hT
    (phaseDemand_pos (one_lt_pow₀ (by norm_num) hk.ne') hη) (hν.cost hM hk ho hη.le hs)

theorem dyadic_above_floor {k : ℕ} (ht : t < k) (hη : 1 < 2 ^ (t + 1) * η) :
    1 < 2 ^ k * η :=
  hη.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) ht)
    (nonneg_of_mul_nonneg_right (zero_lt_one.trans hη).le (by positivity)))

/-- **Coherence-limited propagation without an output frame.** Use `b = 2`
for unrestricted output positions, `b = 1` if the data labels are fixed.
The reporting rule may use even the discarded ancilla bits. -/
theorem noisy_time_bound {b : ℕ} (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hν : ν.MovesDephase T₂) (hT : 0 < T₂) (ht : t < C.numLogical) (hη : 1 < 2 ^ (t + 1) * η)
    (hb : 0 < b) (hc : g = f ∨ 2 ≤ b) {s : List F2 → Outside f → B → F2}
    (hs : η ≤ ν.average params c σ (wordScore M g f a s (fun _ _ => 1))) :
    ShiftTime C d u (coherentSpeed params v e T₂ (Fintype.card A) C.numLogical η)
      1 tr.totalDur (b * t) := by
  obtain ⟨hm', hg'⟩ := hν.linear hT hM (Nat.zero_le t |>.trans_lt ht)
    (dyadic_above_floor ht hη) he hm hg hs
  obtain ⟨m, h, _, hx⟩ := ν.realized hr (wordScore M g f a s (fun _ _ => 1))
  have hx' : 1 < 2 ^ (t + 1) * syndromeScore M m g f a (fun r => s (List.ofFn r)) := by
    have hh := hη.trans_le (mul_le_mul_of_nonneg_left (hs.trans hx) (by positivity))
    simpa only [wordScore, frameScore_eq, Pauli.frameLine, map_one, Matrix.one_mul,
      syndromeScore] using hh
  have hc' := hc.imp
    (show g = f → ∀ i, span (c.pos (g i), (Conf.pos tr.finalConf) (f i)) ≤ radius params c σ
      from fun hgf i => by rw [hgf]; exact h.travel _) id
  exact time_of_rank hp hsep hr hM hd hd' (by decide : 0 < 1) hm' hR hg'
    (h.shiftRank_le hM hb hc' hx')

/-- **Coherence-limited propagation with a Pauli frame.** The measured
bits determine both the report and the frame. Each success factor of two
can save at most two of the extra measurement bits in the planar bound. -/
theorem noisy_readout_time_bound (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hν : ν.MovesDephase T₂) (hT : 0 < T₂) (ht : t < C.numLogical) (hη : 1 < 2 ^ (t + 1) * η)
    {s : List F2 → B → F2} {F : List F2 → Pauli δ}
    (hs : η ≤ ν.average params c σ (wordScore M g f a (fun r _ => s r) (fun r _ => F r))) :
    let b := tr.moments.flatten.numMeas + 2 * t
    C.rank ≤ b ∧ ShiftTime C d u
      (coherentSpeed params v e T₂ (Fintype.card A) C.numLogical η)
        1 tr.totalDur (b - C.rank) := by
  obtain ⟨hm', hg'⟩ := hν.linear hT hM (Nat.zero_le t |>.trans_lt ht)
    (dyadic_above_floor ht hη) he hm hg hs
  obtain ⟨m, h, hl, hx⟩ := ν.realized hr (wordScore M g f a (fun r _ => s r) (fun r _ => F r))
  have hh : 1 < 2 ^ (t + 1) * readoutScore M m g f a (fun r => s (List.ofFn r))
      (fun r => F (List.ofFn r)) :=
    hη.trans_le (mul_le_mul_of_nonneg_left (hs.trans hx) (by positivity))
  refine time_of_bits (f := f) hp hsep hr hM hd hd' (by decide : 0 < 1) hm' hR hg' ?_
  rw [← hl]
  exact fun _ _ => h.readout_bits hM hh

end AtomArray.Transport
