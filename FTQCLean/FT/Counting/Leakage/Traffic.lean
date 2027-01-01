/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Partial
import FTQCLean.FT.Counting.Leakage.FlagSizing
import FTQCLean.FT.Noise.Reports.Codec
import Mathlib.Logic.Equiv.Fin.Basic
import FTQCLean.FT.Noise.Models.Majority

/-!
# A fixed classical communication budget for leakage flags

The flag set itself has a local-stochastic law. Encode it as a single
fixed-length word for the run. The detector need not send one bit for
every block. Report reconstruction errors and decoder errors may be
correlated, so we charge their union. This applies to ordinary faults,
reported leakage and missed leakage.
-/

open Finset IsLocalStochastic SparseReports

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
  {p q ε η : ℝ} {w : Ω → ℝ} {b : ℕ}

/-- Marginalizing to just the heralded coordinates preserves their
local-stochastic rate. -/
theorem IsLocalStochastic.report_law {M : Ω → Finset (Bool × X)}
    (hw : ∀ ω, 0 ≤ w ω)
    (hn : IsLocalStochastic (fiberWeight M w) (erasurePauliRate q p)) :
    IsLocalStochastic (fiberWeight (fun ω => erasureSet (M ω)) w) (fun _ => q) := by
  refine ⟨fun E => sum_nonneg fun ω _ => hw ω, ?_, ?_⟩
  · have hh : ∑ ω, w ω = 1 := by
      simpa [hn.sum_eq_one] using (sum_fiberWeight_filter M w (fun _ => True)).symm
    simpa [hh] using sum_fiberWeight_filter (fun ω => erasureSet (M ω)) w (fun _ => True)
  intro S
  have h := hn.sum_superset_le (S.image (Prod.mk false))
  rw [sum_fiberWeight_filter, prod_image (by intro x _ y _ he; exact (Prod.mk.inj he).2)] at h
  rw [sum_fiberWeight_filter]
  have eq (ω) : S ⊆ erasureSet (M ω) ↔ S.image (Prod.mk false) ⊆ M ω := by
    simp [Finset.subset_iff, mem_erasureSet]
  simpa only [eq, erasurePauliRate_false] using h

open Classical in
/-- Add the report risk to the decoder risk, with no independence
assumption between the two failure events. -/
theorem SparseReports.Code.Reliable.composed {C : Code X b} (hc : C.Reliable q ε)
    (F : Ω → Finset X) (hw : ∀ ω, 0 ≤ w ω) (hn : IsLocalStochastic (fiberWeight F w) (fun _ => q))
    (P : Ω → Finset X → Prop) (hp : ∑ ω with P ω (F ω), w ω ≤ η) :
    ∑ ω with P ω (C.read (C.send (F ω))), w ω ≤ η + ε := by
  have he := hc _ hn
  rw [sum_fiberWeight_filter] at he
  refine le_trans ?_ (add_le_add hp he)
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases hs : C.read (C.send (F ω)) = F ω
  · simp [hs]
  · simp only [hs, ne_eq, not_false_eq_true, ite_true]
    have := hw ω
    split_ifs <;> linarith

namespace Toric.Extraction.Leakage

variable {T L ℓ k u v : ℕ} {pL h : ℝ}

namespace Flags

/-- Time-major numbering. Only the current block and the reports
from that block are needed to generate the next ordered indices. -/
def timeOrder (L T ℓ : ℕ) : Block L T ℓ ≃ Fin (((T + ℓ - 1) / ℓ) * (L * L)) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)

theorem timeOrder_mono {i j : Block L T ℓ} (h : i.2 < j.2) :
    (timeOrder L T ℓ i).val < (timeOrder L T ℓ j).val := by
  have hl : i.2.val + 1 ≤ j.2.val := h
  change (finProdFinEquiv i.1).val + L * L * i.2.val <
    (finProdFinEquiv j.1).val + L * L * j.2.val
  have hb := Nat.mul_le_mul_left (L * L) hl
  rw [Nat.mul_succ] at hb
  have ha := (finProdFinEquiv i.1).isLt
  omega

/-- The receiver knows the ordinary record and a `b`-bit message. -/
noncomputable def fromWord (hL : 2 ≤ L) (C : Code (Block L T ℓ) b) (x : Fin (2 ^ b)) :=
  recover hL (C.read x)

open Classical in
/-- **Compressed flag theorem with a free budget split.** The sender only needs the set of
block flags. Charge the reconstruction and
decoder risks separately. -/
theorem compressed_add (hℓ : 1 ≤ ℓ)
    (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (he : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    (hp : 0 ≤ p) (hl : 0 ≤ pL)
    (hn : IsLocalStochastic (fiberWeight M w) (rate p pL))
    (huv : u < v) (hr : ratio ℓ p pL ≤ (u : ℝ) / v)
    (fit : Fits u v ((T + ℓ - 1) / ℓ) k L)
    {C : Code (Block L T ℓ) b} (hc : C.Reliable (4 * ℓ * pL) ε) :
    ∑ ω with RecordFailure fit.1 (A ω) (fromWord fit.1 C (C.send (flags hℓ (M ω)))), w ω ≤
      1 / 2 ^ k + ε := by
  have hd := failure_le_of_fits hℓ A M w hw he hp hl hn huv hr fit
  have hq := noise hℓ M w hp hl hn
  have hlaw : IsLocalStochastic (fiberWeight (fun ω => flags hℓ (M ω)) w) (fun _ => 4 * ℓ * pL) :=
    report_law hw (M := fun ω => marked hℓ (M ω)) hq
  exact hc.composed _ hw hlaw (fun ω S => RecordFailure fit.1 (A ω) (recover fit.1 S))
    hd

open Classical in
/-- **Compressed flag theorem.** The sender only needs the set of
block flags. Split the target equally between classical reconstruction
and the original decoding bound. -/
theorem compressed_le (hℓ : 1 ≤ ℓ)
    (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (he : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    (hp : 0 ≤ p) (hl : 0 ≤ pL)
    (hn : IsLocalStochastic (fiberWeight M w) (rate p pL))
    (huv : u < v) (hr : ratio ℓ p pL ≤ (u : ℝ) / v)
    (fit : Fits u v ((T + ℓ - 1) / ℓ) (k + 1) L)
    {C : Code (Block L T ℓ) b} (hc : C.Reliable (4 * ℓ * pL) (1 / 2 ^ (k + 1))) :
    ∑ ω with RecordFailure fit.1 (A ω) (fromWord fit.1 C (C.send (flags hℓ (M ω)))), w ω ≤
      1 / 2 ^ k := by
  refine (compressed_add hℓ A M w hw he hp hl hn huv hr fit hc).trans_eq ?_
  rw [pow_succ]
  ring

end Flags

namespace Partial

open Classical in
/-- The same communication bound for a detector that misses leaks.
Only the visible rate is charged to the reporting budget. -/
theorem compressed_le (hL : 2 ≤ L) (hℓ : 1 ≤ ℓ)
    (A : Ω → FaultAssignment L T) (M : Ω → Finset (Bool × Mech L T)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (he : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (active (M ω)))
    (hp : 0 ≤ p) (hl : 0 ≤ pL) (hh : 0 ≤ h)
    (hn : IsLocalStochastic (fiberWeight M w) (rates p pL h))
    (hr : ratio ℓ p pL h < 1)
    {C : Code (Block L T ℓ) b} (hc : C.Reliable (4 * ℓ * pL) ε) :
    ∑ ω with RecordFailure hL (A ω) (Flags.fromWord hL C (C.send (reports hℓ (M ω)))), w ω ≤
      (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) / 100 *
        ratio ℓ p pL h ^ ((L + 1) / 2) / (1 - ratio ℓ p pL h) + ε := by
  have hd := failure_le hL hℓ A M w hw he hp hl hh hn hr
  have hq := noise hℓ M w hp hl hh hn
  have hlaw : IsLocalStochastic (fiberWeight (fun ω => reports hℓ (M ω)) w)
      (fun _ => 4 * ℓ * pL) := by
    simp_rw [← visible]
    exact report_law hw (M := fun ω => marked hℓ (M ω)) hq
  exact hc.composed _ hw hlaw (fun ω S => RecordFailure hL (A ω) (Flags.recover hL S)) hd

end Partial
end Toric.Extraction.Leakage
