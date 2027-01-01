import FTQCLean.FT.Surface.Register.Parallel.Threshold

/-! Regressions for adaptive statistical distance, reference systems and visible outcomes. -/

open Finset Matrix SurfaceComputation LatticeSurgery.Seam LatticeSurgery.Seam.Parallel

-- The second measurement changes its selected region, patch pair and
-- parity basis. Keep the first bit in the final output as well.
private def feedback : Program 3 2 (F2 × F2) 2 :=
  .merge 0 ⟨0, 1, by decide, false⟩ fun b =>
    .merge (if b = 0 then 0 else 1)
      (if b = 0 then ⟨0, 2, by decide, false⟩ else ⟨1, 2, by decide, true⟩)
      (fun c => .output (b, c))

-- A nontrivial causal marking. The terminal Pauli can depend on a past
-- outcome if its own fixed physical location is present on the path.
open scoped Classical in
private noncomputable def feedbackMarks {m : ℕ} (q : Patches m) : CircuitSlot.Marks m 2 2 where
  atStep i c h Φ :=
    ⟨fun _ => [], 0, if CircuitSlot.address i c (.inr (Faults.terminalSlot q)) ∈ Φ ∧
      ∃ r ∈ h, r.bit = 1 then Pi.single q 1 else 0⟩
  legal i c h Φ := by
    refine ⟨by simp, by simp, ?_⟩
    intro v hv
    split_ifs at hv with hit
    · have e : v = q := by
        by_contra ne
        exact hv (Pi.single_eq_of_ne ne _)
      subst v
      exact CircuitSlot.mem_localPath.mpr hit.1
    · exact (hv rfl).elim

open scoped Classical in
example {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) (small : p < threshold)
    [DecidableEq (CircuitSlot (d - 1) 2 2)] (q : Patches (d - 1))
    {w : Finset (CircuitSlot (d - 1) 2 2) → ℝ}
    (noise : IsLocalStochastic w (fun _ => p))
    {ψ : SurfReg 3 (d - 1) → ℂ} (enc : ψ ∈ surfRegCode 3 (d - 1)) (unit : mass ψ = 1) :
    IsProbDist (feedback.physical (feedbackMarks q).layout w ψ) ∧
      IsProbDist (feedback.ideal ψ) ∧
      statDist (feedback.physical (feedbackMarks q).layout w ψ) (feedback.ideal ψ) ≤
        4 * uniformBound 36 10 (effectiveRate p) d := by
  convert CircuitSlot.output_bound hd hp small feedback (feedbackMarks q) noise enc unit using 1
  norm_num

open scoped Classical in
example {m : ℕ} [DecidableEq (CircuitSlot m 2 2)] (f : CircuitSlot.Marks m 2 2)
    {w : Finset (CircuitSlot m 2 2) → ℝ}
    (noise : IsLocalStochastic w (fun _ => 0))
    {ψ : SurfReg 3 m → ℂ} (enc : ψ ∈ surfRegCode 3 m) (unit : mass ψ = 1) :
    statDist (feedback.physical f.layout w ψ) (feedback.ideal ψ) = 0 := by
  have h := CircuitSlot.output_bound (d := m + 1) (by omega) le_rfl threshold_pos
    feedback f noise enc unit
  exact le_antisymm (by simpa [uniformBound, ComposableFT.clusterBound, effectiveRate] using h.2.2)
    (statDist_nonneg ..)

-- Completeness holds even for uncorrectable paths and inputs outside the code.
example {m T : ℕ} (f : Faults m T) (ψ : Early.Word m → ℂ) :
    ∑ r, mass (f.corrected r *ᵥ ψ) = mass ψ :=
  mass_tp f.tp_corrected ψ

open scoped Kronecker in
example {m T n : ℕ} {R : Type} [Fintype R] [DecidableEq R] (g : Pair n)
    (f : Faults m T) (ok : ¬ f.Fails) (b : F2)
    (ρ : Matrix (SurfReg n m × R) (SurfReg n m × R) ℂ) (herm : ρ.IsHermitian)
    (enc : ∀ r j, (fun x => ρ (x, r) j) ∈ surfRegCode n m) :
    (∑ r with r.bit = b,
      (g.actual f r ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (g.actual f r ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      (g.ideal m b ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (g.ideal m b ⊗ₖ (1 : Matrix R R ℂ))ᴴ :=
  (g.resolves f ok).channel b ρ herm enc

-- A fair coin and a 90/10 coin have proportional Kraus branches and
-- complete instruments. The visible bit still has distance 2/5.
namespace VisibleCoin

private noncomputable def coin (p : Bool → ℝ) (b : Bool) : Matrix Unit Unit ℂ :=
  (Real.sqrt (p b) : ℂ) • 1

private theorem coin_tp {p : Bool → ℝ} (h : IsProbDist p) : Kraus.IsTP (coin p) := by
  have one (b : Bool) : (coin p b)ᴴ * coin p b = (p b : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    rw [coin, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (h.nonneg b)]
  unfold Kraus.IsTP
  simp_rw [one, ← Finset.sum_smul, ← Complex.ofReal_sum, h.sum_eq_one, Complex.ofReal_one,
    one_smul]

private theorem born {p : Bool → ℝ} (h : IsProbDist p) :
    (fun b => mass (coin p b *ᵥ (fun _ => 1))) = p := by
  funext b
  rw [coin, Matrix.smul_mulVec, Matrix.one_mulVec, mass_smul,
    Complex.normSq_ofReal, Real.mul_self_sqrt (h.nonneg b)]
  simp [mass]

private noncomputable def fair (_ : Bool) : ℝ := 1 / 2

private noncomputable def tilted (b : Bool) : ℝ := if b then 9 / 10 else 1 / 10

example :
    Kraus.IsTP (coin fair) ∧ Kraus.IsTP (coin tilted) ∧
    (∀ b, ∃ a : ℂ, coin tilted b = a • coin fair b) ∧
    statDist (fun b => mass (coin fair b *ᵥ fun _ => 1))
      (fun b => mass (coin tilted b *ᵥ fun _ => 1)) = 2 / 5 := by
  have h : IsProbDist fair := ⟨fun _ => by norm_num [fair], by norm_num [fair, Fintype.sum_bool]⟩
  have ht : IsProbDist tilted :=
    ⟨fun b => by cases b <;> norm_num [tilted], by norm_num [tilted, Fintype.sum_bool]⟩
  refine ⟨coin_tp h, coin_tp ht, fun b => ?_, ?_⟩
  · refine ⟨(Real.sqrt (tilted b) : ℂ) / (Real.sqrt (fair b) : ℂ), ?_⟩
    have hn : (Real.sqrt (fair b) : ℂ) ≠ 0 := by unfold fair; positivity
    rw [coin, coin, smul_smul, div_mul_cancel₀ _ hn]
  · rw [born h, born ht]
    norm_num [statDist, fair, tilted, Fintype.sum_bool]

end VisibleCoin
