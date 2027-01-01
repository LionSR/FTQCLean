/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.Cumulative

/-!
# How many nonlinear decoder bits can help?

An affine Pauli frame plus at most `r` arbitrary additional bits cannot
outperform bare storage on the remaining `k - r` logical qubits.
The extra bits can be arbitrary functions of the entire record. This
includes XOR circuits with `r` nonlinear single-bit gates, whose outputs
can all be supplied as those additional bits. Corrections differing
by a stabilizer are identified.
-/

open Finset Module Pauli FlatCircuit Real

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {T₂ : ℝ} {ν : PhaseNoise A} {τ : Op A → ℕ} {C : StabCode δ} {M : B → Pauli δ}
  {f : δ ↪ A} {F : List F2 → Outside f → Pauli δ} {r : ℕ}

/-- The correction modulo stabilizers is affine in the measured and
discarded bits together with `r` additional bits. Each additional bit
can be an arbitrary function of the others and the original record. -/
def UsesNonlinearBits (C : StabCode δ) (F : List F2 → Outside f → Pauli δ) (r : ℕ) : Prop :=
  ∃ (h : AffineFrame δ A) (R : Fin r → Symp δ F2), ∀ w b, ∃ y : Fin r → F2,
    (F w b).toSymp - h.predict f w b - ∑ i, y i • R i ∈ C.hat

omit [DecidableEq δ] in
theorem UsesNonlinearBits.subspace (hF : UsesNonlinearBits C F r) :
    ∃ (V : Submodule F2 (Symp δ F2)) (h : AffineFrame δ A),
      V ≤ Symp.dual C.hat ∧ h.AgreesOn V F ∧ C.numLogical - r ≤ Symp.pairCount V := by
  obtain ⟨h, R, he⟩ := hF
  let U := Submodule.span F2 (Set.range R)
  let W := C.hat ⊔ U
  refine ⟨Symp.dual W, h, Symp.dual_le_dual le_sup_left, ?_, ?_⟩
  · intro w b
    obtain ⟨y, hy⟩ := he w b
    have hu : ∑ i, y i • R i ∈ U := U.sum_mem fun i _ =>
      U.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    rw [Symp.dual_dual]
    exact Submodule.mem_sup.mpr ⟨_, hy, _, hu, sub_add_cancel _ _⟩
  have hr : finrank F2 U ≤ r := (finrank_range_le_card R).trans_eq (Fintype.card_fin r)
  have hw : finrank F2 W ≤ C.rank + r :=
    (Nat.le_add_right _ (finrank F2 ↥(C.hat ⊓ U))).trans
      ((Submodule.finrank_sup_add_finrank_inf_eq C.hat U).le.trans (Nat.add_le_add_left hr _))
  have hk := C.rank_add_numLogical
  exact le_trans (by omega) (Symp.pairCount_dual_ge W)

namespace PhaseNoise

/-- Exponential failure in the number of logical qubits exceeding the
nonlinear output budget. All charged intervals contribute cumulatively. -/
theorem Damped.decoder_bound (hν : ν.Damped T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (hF : UsesNonlinearBits C F r) :
    ν.average params c σ (wordScore M g f a s F) ≤
      ((1 + exp (-T₂⁻¹ * (σ.map τ).sum)) / 2) ^ (C.numLogical - r) := by
  obtain ⟨V, h, hv, ha, hk⟩ := hF.subspace
  refine (hν.frame_bound hT hr hM g f a (fun _ x => s (List.ofFn x)) hv ha).trans ?_
  refine pow_le_pow_of_le_one (by positivity) ?_ hk
  have he : exp (-T₂⁻¹ * (σ.map τ).sum) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
      (by positivity))
  linarith

/-- At a target score `η`, the shortfall in independent nonlinear bits
is bounded independently of the number of data and ancillary atoms. -/
theorem Damped.decoder_demand (hν : ν.Damped T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (hF : UsesNonlinearBits C F r) {η : ℝ} (hη : 0 < η)
    (hs : η ≤ ν.average params c σ (wordScore M g f a s F)) :
    ((C.numLogical - r : ℕ) : ℝ) * log (2 / (1 + exp (-T₂⁻¹ * (σ.map τ).sum))) ≤ -log η := by
  have hb := log_le_log hη (hs.trans (hν.decoder_bound hT hr hM g a s hF))
  rw [log_pow, log_div (by positivity) (by positivity)] at hb
  rw [log_div (by positivity) (by positivity)]
  linarith only [hb]

/-- No correction at all. Even the syndrome reporter can depend on the
hidden kicks, although the physical readout cannot reveal them directly. -/
theorem Damped.syndrome_bound (hν : ν.Damped T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (g f : δ ↪ A) (a : A → F2)
    (report : ∀ m, Reporter B m f) :
    ν.average params c σ (fun m => syndromeScore M m g f a (report m)) ≤
      ((1 + exp (-T₂⁻¹ * (σ.map τ).sum)) / 2) ^ C.numLogical := by
  let z : AffineFrame δ A := ⟨0, 0, 0⟩
  have hz : z.AgreesOn (Symp.dual C.hat) (f := f) (fun _ _ => 1) := by
    intro r b
    have he : response (0 : ℕ → Symp δ F2) r = 0 := by
      induction r with
      | nil => rfl
      | cons i r ih => exact (congrArg₂ (· + ·) (smul_zero i) ih).trans (zero_add _)
    simp [AffineFrame.predict, AffineFrame.terminal, z, he]
  have hh := hν.frame_bound hT hr hM g f a report le_rfl hz
  rw [Symp.pairCount_normalizer] at hh
  change ν.average params c σ (fun m => (dataFamily m g f a univ).frameScore M
    (fun i => report m i.1.val i.2) (fun _ => 1)) ≤ _ at hh
  simpa only [KrausFamily.frameScore_eq, frameLine, map_one, Matrix.one_mul, syndromeScore] using hh

end PhaseNoise

end AtomArray.Transport
