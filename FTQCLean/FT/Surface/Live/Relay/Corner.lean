/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Certified
import FTQCLean.FT.Surface.Live.Relay.Execution

/-!
# An off-code packet and a correct adaptive law on the same draw

The only possible fault is a final feedback pulse on the first
candidate of a designated factory. The rejected records are included
in the joint sampling law. The packet offered at that index has a
nontrivial syndrome with positive probability. No cleanup is needed
to use it in the adaptive program.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Corner

open Memory.Extraction (DeviceDraw)
open Bell.LastPulse (corner_seen)
open Sweep.Latency.Concurrent.Live (q rate small)
open Sweep.Latency (selectSite)

variable {K r n k : ℕ} {Y : Type} [DecidableEq Y]

/-- Every positive joint record delivers the actual off-code packet,
even when all the other reserved factories are run alongside it. -/
theorem delivered (pay : budget K (r + 1) n k < rate) (j : Fin (8 * k))
    {i : Fin 4} {l : List (Fin 4)} (last : (univ : Finset (Fin 4)).toList = i :: l) :
    let f := path K r n j i
    let L := labels K r n k
    (roots f L true).Ensures (fun R => Packet.Good (ends f L true) (R j) ∧
      Target.supply (R j).ket .t ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) := by
  intro f L
  have ok := certified pay j i true
  have hit := shipped K r n j i l last ok
  have each (a : Fin (8 * k)) : (root f L true a).Ensures (fun v =>
      a = j → v.ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) := by
    intro t ht he
    subst a
    exact hit t ht
  have all := Draw.ensures_all (F := root f L true) (P := fun a v =>
    a = j → v.ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) each
  intro t ht
  refine ⟨all_good f L ok t ht j, ?_⟩
  rw [Packet.supply_t]
  exact all t ht j rfl

theorem correct (pay : budget K (r + 1) n k < rate) (j : Fin (8 * k)) (i : Fin 4)
    (hn : 0 < n) (P : Logical.Circuit n Y k) (p : ℝ) (ψ : Logical.State n) :
    output (path K r n j i) (labels K r n k) hn P (bernoulliWeight p) ψ = P.law ψ := by
  funext y
  unfold output
  rw [Fintype.sum_bool, evaluate_eq _ _ hn P (certified pay j i true),
    evaluate_eq _ _ hn P (certified pay j i false), ← add_mul]
  simp [bernoulliWeight]

/-- The atom where the pulse fires has mass p, counting all private
records. Its selected packet is off-code. The fully averaged output
law is exactly the ideal adaptive law, for any Bernoulli parameter. -/
theorem experiment (hn : 0 < n) (hk : 0 < k) :
    ∃ (K r : ℕ) (i : Fin 4), ∀ (j : Fin (8 * k)) (p : ℝ), 0 < p → p ≤ 1 →
      let f := path K r n j i
      let L := labels K r n k
      let S := roots f L true
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      (∑ t, bernoulliWeight p true * S.weight t) = p ∧
      S.Ensures (fun R => Packet.Good (ends f L true) (R j) ∧
        Target.supply (R j).ket .t ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) ∧
      ∀ {Z : Type} [DecidableEq Z] (P : Logical.Circuit n Z k),
        (∀ b, Clock.Executes hn K (Timing.ticks K (r + 1)) k (driver f L b)
          (root f L b) (P.compile selectSite) 0 (evaluate f L hn P b)) ∧
        ∀ ψ, output f L hn P (bernoulliWeight p) ψ = P.law ψ := by
  obtain ⟨K, r, pay⟩ := fit n k hk
  obtain ⟨i, l, last⟩ := first_probe
  refine ⟨K, r, i, ?_⟩
  intro j p hp h1 f L S
  refine ⟨LastPulse.coin _ hp.le h1, ?_, delivered pay j last, ?_⟩
  · rw [← Finset.mul_sum, S.total, mul_one]
    rfl
  · intro Z _ P
    exact ⟨scheduled f L hn P, correct pay j i hn P p⟩

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
