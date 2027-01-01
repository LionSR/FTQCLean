/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Extract
import FTQCLean.FT.Surface.Trellis.Controller.Selection

/-!
# A preparation certificate and the actual circuit on one draw

Select any data reservation. With probability above 1 - ε the old
fixed-lookahead overflow alarm fires there and the streaming machine
on this same draw has the ideal output law for every controller and
basis input of the chosen size. The unconditional compiled output
is also ε-close. This tests the certificate, not the logical effect
of the old decoder when the alarm fires.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

namespace Comparison

open SignedNoise (ind)
open Filter
open scoped Topology

variable {p ε : ℝ}

theorem opposite {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (pos : ∀ s, 0 ≤ μ s)
    (total : ∑ s, μ s = 1) (A B E : Ω → Prop) [DecidablePred B]
    (ha : ∑ s, μ s * SignedNoise.ind (¬A s) < ε / 2) (hb : ∑ s with B s, μ s ≤ ε / 2)
    (he : ∀ s, A s → ¬B s → E s) : 1 - ε < ∑ s, μ s * SignedNoise.ind (E s) := by
  have point (s : Ω) :
      μ s ≤ μ s * SignedNoise.ind (¬A s) +
          (if B s then μ s else 0) + μ s * SignedNoise.ind (E s) := by
    have hn (P : Prop) := mul_nonneg (pos s) (ToggleLaw.unit P).1
    by_cases h : B s
    · rw [ite_eq_left h]
      linarith [hn (¬A s), hn (E s)]
    rw [ite_eq_right h]
    by_cases g : A s
    · rw [SignedNoise.ind_true (he s g h), mul_one]
      linarith [hn (¬A s)]
    rw [SignedNoise.ind_true g, mul_one]
    linarith [hn (E s)]
  have h := sum_le_sum (s := univ) fun s _ => point s
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, total] at h
  linarith

theorem independent {I : Type} [Fintype I] [DecidableEq I] (hp : 0 < p) (hu : p ≤ 1) :
    IsLocalStochastic (fiberWeight (id : Finset I → _) (faultWeight (fun _ => p))) (fun _ => p) :=
        by
  have e : fiberWeight (id : Finset I → _) (faultWeight (fun _ => p)) =
      faultWeight (fun _ => p) := by
    funext s
    simp [fiberWeight, sum_filter]
  rw [e]
  exact isLocalStochastic_faultWeight (fun _ => hp.le) (fun _ => hu)

theorem rate_half : Prepared.rate ≤ 1 / 2 := by
  rw [Prepared.rate_eq]
  have h := Sweep.Latency.Concurrent.Live.rate_pos
  have u := effective_le
  exact (Initialization.physical_le (r := Sweep.Latency.Concurrent.Live.rate / 2)
    (by positivity) (by linarith)).trans (by linarith)

open Relay (RowIndex)
open Buffered.Compiled (encode)

variable {K r n k : ℕ}

def overflow (i : RowIndex K r n k) (b : ℕ) (S : Draws K r n k) :=
  (square (K + 1)).overflow false b (Basis.pulses id (Timed.fuse (label K r n k)) S i)

def exact_draw (K r n : ℕ) (hk : 0 < k) (S : Finset (Timed.Space K r n k)) : Prop :=
  ∀ {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k) (x : Logical.Bits n),
    Compiled.run x hk P (encode S (label K r (Timed.Pad.width n) k S)) =
      P.law (Logical.ket x)

theorem successful {hk : 0 < k} (S : Finset (Timed.Space K r n k))
    (ok : ¬ Bad id (Timed.fuse (label K r (Timed.Pad.width n) k)) S) :
    exact_draw K r n hk S := by
  intro Y _ P x
  rw [← show id S = S from rfl]
  rw [Compiled.agrees (K := K) (r := r) id (label K r (Timed.Pad.width n) k) x hk P S]
  exact ideal _ _ _ _ _ ok

noncomputable def separation (hk : 0 < k) (i : RowIndex K r (Timed.Pad.width n) k)
    (b : ℕ) (p : ℝ) :=
  ∑ S : Finset (Timed.Space K r n k), faultWeight (fun _ => p) S *
    SignedNoise.ind (overflow i b S ∧ exact_draw K r n hk S)

/-- The physical draw, including all the gates outside the selected
preparation, is common to both assertions. No postselection. -/
theorem contrast (hp : 0 < p) (hu : p ≤ Prepared.rate) (b n : ℕ) (hk : 0 < k)
    (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ K r, (∀ i : RowIndex K r (Timed.Pad.width n) k, 1 - ε < separation hk i b p) ∧
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : Logical.Circuit n Y k) (x : Logical.Bits n),
        let actual := Compiled.law (K := K) (r := r) id (label K r (Timed.Pad.width n) k)
          x hk P (faultWeight (fun _ => p))
        IsProbDist actual ∧ statDist actual (P.law (Logical.ket x)) ≤ ε := by
  classical
  obtain ⟨D, hD⟩ := eventually_atTop.1
    ((Initialization.Patch.sparse_limit hp (hu.trans rate_half) b false).eventually
      (gt_mem_nhds (half_pos hε)))
  obtain ⟨K, r, hd, pay⟩ := above (Timed.Pad.width n) D hk (half_pos hε) (by linarith)
  have u : p ≤ 1 := (hu.trans rate_half).trans (by norm_num)
  have pos := faultWeight_nonneg (fun _ : Timed.Space K r n k => hp.le) (fun _ => u)
  have noise := independent (I := Timed.Space K r n k) hp u
  let L := label K r (Timed.Pad.width n) k
  refine ⟨K, r, ?_, ?_⟩
  · intro i
    have ha : passes i b p < ε / 2 := by rw [passes_eq]; exact hD _ (by omega)
    have hb := Witnessed.prob_le pos noise (witnessed id (Timed.fuse L)
      noise.rate_nonneg (fun _ => hu))
    exact opposite pos (sum_faultWeight _) (overflow i b) (Bad id (Timed.fuse L))
      (fun S => overflow i b S ∧ exact_draw K r n hk S) ha (hb.trans pay)
      (fun S h ok => ⟨h, successful S ok⟩)
  intro Y _ _ P x actual
  have a := Streaming.bound id L x hk P pos noise (fun _ => hu)
  unfold actual
  rw [Compiled.agrees_law, forget]
  exact ⟨a.1, a.2.2.trans (pay.trans (by linarith))⟩

end Comparison


end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
