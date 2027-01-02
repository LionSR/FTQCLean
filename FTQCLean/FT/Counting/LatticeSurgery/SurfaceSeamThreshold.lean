/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.Cluster
import FTQCLean.FT.AlgorithmicFT.Propagation
import FTQCLean.FT.Counting.Peierls

/-!
# A phenomenological threshold for incoming ZZ surgery parity

Histories have binary data increments on both patches and on live bridges,
noisy reports on all inherited and seam rows, and a charged outgoing patch
increment after the split. Their exact supports may be correlated. A bad
history admits at least one incorrect nonzero fixed branch; the estimate
uses only the observed tape. The counting bound is uniform over gauge words,
split outcomes and encoded inputs. It does not correct the outgoing frame.
-/

open Finset Matrix Filter
open LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent (shift)

namespace LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}

/-- Two exact selectors on the same minimum-cost class. -/
inductive Selection where
  | raw
  | detector

noncomputable def Selection.label (alg : Selection) (o : Tape m T) : F2 :=
  match alg with
  | .raw => decode o
  | .detector => localDecode o

/-- A history is bad if any attainable latent seam word can be decoded
with the wrong incoming parity. -/
def Bad (alg : Selection) (h : History m T) : Prop := ∃ s : Rows m, alg.label (tape h s) ≠ bit s

theorem bad_iff_branch (alg : Selection) (h : History m T) :
    Bad alg h ↔ ∃ (o : Tape m T) (t : Fin m → F2) (a b : F2),
      finished h o t *ᵥ basis m a b ≠ 0 ∧ alg.label o ≠ a + b := by
  constructor
  · rintro ⟨s,bad⟩
    refine ⟨tape h s,0,bit s,0,(basis_support ..).2 ?_,by simpa using bad⟩
    simp [seed_tape]
  · rintro ⟨o,t,a,b,live,bad⟩
    obtain ⟨fit,p⟩ := (basis_support h o t a b).1 live
    exact ⟨seed h o,by rwa [← fit,p]⟩

/-- On every compatible branch of a good history, the decoded projector
is the incoming one on every reference column. The outgoing physical X
is explicit, including on histories with no erroneous parity. -/
theorem good_reference {R : Type} (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) (h : History m T) (alg : Selection)
    (good : ¬ Bad alg h)
    (s : Rows m) (t : Fin m → F2) :
    finished h (tape h s) t * Ψ = Split.scalar (s + syndrome (lastData h)) t •
      (shift (outgoing h) * (Split.parityProj m (alg.label (tape h s)) * Ψ)) := by
  rw [show alg.label (tape h s) = bit s from by_contra fun ne => good ⟨s,ne⟩,← Matrix.mul_assoc]
  ext x j
  have eq := congrFun (finished_tape h s t (enc j)) x
  rw [Matrix.mulVec_mulVec] at eq
  exact eq

open scoped Classical in
noncomputable def failureMass (alg : Selection) (w : Finset (Slot m T) → ℝ) : ℝ :=
  ∑ Φ with Bad alg (history (F2.indicator Φ)), w Φ

open scoped Classical in
/-- Finite-duration bound. All first/last faults are charged in the same
support law. The volume occurs once in front of a geometric tail. -/
theorem failureMass_le (alg : Selection) {w : Finset (Slot m T) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w (fun _ => p))
    (small : 2 * Real.exp 1 * 10 * Real.sqrt p < 1) :
    failureMass alg w ≤ (Fintype.card (Slot m T) : ℝ) / (Real.exp 1 * 10) *
      (2 * Real.exp 1 * 10 * Real.sqrt p) ^ distance m T /
        (1 - 2 * Real.exp 1 * 10 * Real.sqrt p) := by
  classical
  let G := (problem m T).adjGraph
  calc
    failureMass alg w ≤ ∑ Φ with ∃ C : Finset (Slot m T), distance m T ≤ C.card ∧
        G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card, w Φ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun Φ _ _ => noise.nonneg Φ)
      intro Φ mem
      obtain ⟨s,wrong⟩ : Bad alg (history (F2.indicator Φ)) := (mem_filter.mp mem).2
      have wit : ∃ C : Finset (Slot m T), distance m T ≤ C.card ∧
          G.IsConnectedFinset C ∧
          C.card ≤ 2 * (C ∩ F2.support (pack (history (F2.indicator Φ)))).card := by
        cases alg with
        | raw =>
          obtain ⟨C,e⟩ := witness _ s wrong
          exact ⟨C,e.size,e.connected,e.half⟩
        | detector =>
          obtain ⟨C,e⟩ := local_witness _ s wrong
          exact ⟨C,e.size,e.connected,e.half⟩
      obtain ⟨C,size,conn,half⟩ := wit
      rw [pack_history,F2.support_indicator] at half
      exact mem_filter.mpr ⟨mem_univ _,C,size,conn,half⟩
    _ ≤ _ := G.prob_exists_halfFaulty_connected_le (Δ := 10) degree_le (by decide)
      (by simp [distance]) noise small

theorem card_slots (m T : ℕ) :
    Fintype.card (Slot m T) =
      (T + 1) * (2 * ((m + 1) ^ 2 + m ^ 2) + m + 2 * ((m + 1) * m) + (m + 1)) +
        2 * ((m + 1) ^ 2 + m ^ 2) := by
  simp [Slot,Point,Data,Patches,SurfaceMergeQubit,SurfaceMergeZCheck,SurfaceQubit,
    Fintype.card_sum,Fintype.card_prod]
  ring

theorem card_slots_le (m T : ℕ) :
    Fintype.card (Slot m T) ≤ 12 * (T + 1) * (m + 1) ^ 2 := by
  rw [card_slots]
  ring_nf
  omega

open scoped Classical in
/-- For at least one round per unit of distance and polynomially many
rounds, the probability of any wrong incoming-parity branch tends to zero.
In particular the finite schedule of exactly m+1 noisy rounds suffices. -/
theorem failureMass_tendsto_zero (alg : Selection) {roundIndex : ℕ → ℕ}
    (w : (n : ℕ) → Finset (Slot n (roundIndex n)) → ℝ) {p c : ℝ} {d : ℕ}
    (hp : 0 ≤ p) (noise : ∀ n, IsLocalStochastic (w n) (fun _ => p))
    (small : p < ((2 * Real.exp 1 * 10) ^ 2)⁻¹)
    (long : ∀ n, n ≤ roundIndex n)
    (time : ∀ n, ((roundIndex n + 1 : ℕ) : ℝ) ≤ c * ((n + 1 : ℕ) : ℝ) ^ d) :
    Tendsto (fun n => failureMass alg (w n)) atTop (nhds 0) := by
  classical
  have hr := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (Δ := 10) (by decide) hp small
  apply squeeze_zero (fun n => sum_nonneg fun Φ _ => (noise n).nonneg Φ)
    (fun n => failureMass_le alg (noise n) hr)
  have dist (n : ℕ) : distance n (roundIndex n) = n + 1 := min_eq_left (by have := long n; omega)
  simp_rw [dist]
  apply AFT.tendsto_zero_of_poly_in_dist (Δ := 10) (A := 12 * c) (a := d + 2)
    (by decide) (by positivity) hr (fun _ => by positivity)
  · intro n
    calc
      _ ≤ 12 * ((roundIndex n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast card_slots_le n (roundIndex n)
      _ ≤ 12 * (c * ((n + 1 : ℕ) : ℝ) ^ d) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        gcongr
        exact time n
      _ = _ := by rw [pow_add]; ring
  · exact tendsto_add_atTop_nat 1

end LatticeSurgery.Seam.Time.Detector
