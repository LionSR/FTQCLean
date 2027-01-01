import FTQCLean.FT.Surface.Register.Parallel.Step

/-! Physical support, witnesses for both frames, and adaptive branch accounting. -/

open Finset Matrix SurfaceComputation LatticeSurgery.Seam LatticeSurgery.Seam.Parallel

-- The last X and Z on a single patch qubit occupy one terminal location.
open scoped Classical in
example {m T : ℕ} (q : Patches m) :
    (⟨fun _ => [], F2.indicator {Faults.terminalSlot q}, Pi.single q 1⟩ : Faults m T).On
      {.inr (Faults.terminalSlot q)} := by
  simp only [Faults.On, List.not_mem_nil, false_implies, implies_true, true_and]
  constructor
  · intro u hu
    have h := F2.mem_support.mpr hu
    rw [F2.support_indicator] at h
    simpa using h
  · intro r hr
    have eq : r = q := by
      by_contra ne
      exact hr (Pi.single_eq_of_ne ne _)
    simp [eq]

-- The certificate is uniform over the chosen labels, input, transcript
-- and reference. All outgoing corrections use only observed data.
example {m T : ℕ} {R : Type} (Φ : Finset (Operation m T)) (good : ¬ Uncorrectable Φ)
    (f : Faults m T) (hf : f.On Φ) (r : Record m T) (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) :
    ∃ c : ℂ, f.corrected r * Ψ =
      c • (Split.parityProj m (Time.Detector.localDecode r.o) * Ψ) :=
  f.corrected_reference (fun bad => good ⟨f, hf, bad⟩) r Ψ enc

-- Bound all markings under one law, with no assumption on the outcomes.
open scoped Classical in
example (d : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) (small : p < threshold)
    [DecidableEq (Operation (d - 1) (d - 1))]
    (w : Finset (Operation (d - 1) (d - 1)) → ℝ)
    (hw : IsLocalStochastic w (fun _ => p)) :
    ∑ Φ with Uncorrectable Φ, w Φ ≤ uniformBound 36 10 (effectiveRate p) d := by
  have law : fiberWeight id w = w := by funext Φ; simp [fiberWeight, sum_filter]
  exact prob_uncorrectable_le (path := id) hd (Function.Embedding.refl _) hp small
    hw.nonneg (by rwa [law]) id (fun _ => by rw [map_refl])

-- Retrospectively choosing which readout to charge need not preserve rate p.
private def picked (s : Finset Bool) : Bool := if false ∈ s then false else true

private theorem picked_mass (p : ℝ) :
    ∑ s : Finset Bool with picked s ∈ s, faultWeight (fun _ => p) s = 2 * p - p ^ 2 := by
  have eq : (univ.filter fun s : Finset Bool => picked s ∈ s) = univ.erase ∅ := by decide
  rw [eq, sum_erase_eq_sub (mem_univ _), sum_faultWeight]
  simp [faultWeight]
  ring

example {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IsLocalStochastic (faultWeight (fun _ : Bool => p)) (fun _ => p) ∧
      p < ∑ s : Finset Bool with picked s ∈ s, faultWeight (fun _ => p) s ∧
      ∑ s : Finset Bool with picked s ∈ s, faultWeight (fun _ => p) s ≤ 2 * p := by
  refine ⟨isLocalStochastic_faultWeight (fun _ => hp.le) (fun _ => hp1.le), ?_⟩
  rw [picked_mass]
  constructor <;> nlinarith
