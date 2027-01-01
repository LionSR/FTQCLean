import FTQCLean.FT.Surface.Factory.Static

/-!
# Why a normalized fallback must count as a failure

Feed an encoded |+⟩ into the physical injection and then apply the
compiled ideal X readout. Compare the T resource to an encoded zero.
Both supplies have mass one. The output probabilities differ.
-/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam.Parallel SurfaceComputation
  SurfaceUniversal Register Register.Logical Register.Factory

namespace SurfaceFactoryFallbackTest

private noncomputable def plus : State 1 := fun _ => invRoot

private theorem root_mass : Complex.normSq invRoot = (2 : ℝ)⁻¹ := by
  rw [invRoot, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

private theorem plus_unit : mass plus = 1 := by
  simp [mass, plus, root_mass, Logical.Bits, F2, ZMod.card]

private theorem ket_unit (x : Logical.Bits 1) : mass (Logical.ket x) = 1 := by
  simp [mass, Logical.ket, Pi.single_apply]

private def checkX : Circuit 1 F2 2 :=
  .gate (.had 0) (.measure 0 fun b => .output b)

private theorem x_law (ψ : State 1) :
    checkX.law ψ 0 = mass (testX 0 0 ψ) := by
  rw [checkX, Circuit.law, Circuit.law]
  simp only [Circuit.law, sum_ite_eq, mem_univ, ↓reduceIte]
  rfl

private theorem fair (x : Logical.Bits 1) :
    checkX.law (Logical.ket x) 0 = 1 / 2 := by
  rw [x_law, testX_ket, mass_smul, ket_unit, coeff, ite_eq_left rfl, root_mass]
  norm_num

private theorem phase_sum : Complex.normSq (1 + tPhase) = 2 + Real.sqrt 2 := by
  have h : Complex.normSq tPhase = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have ht : tPhase.re = Real.sqrt 2 / 2 := by
    rw [Complex.exp_re]
    simp [Real.cos_pi_div_four]
  change tPhase.re * tPhase.re + tPhase.im * tPhase.im = 1 at h
  change (1 + tPhase).re * (1 + tPhase).re + (1 + tPhase).im * (1 + tPhase).im = _
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  linarith

private theorem one_bit (x : Logical.Bits 1) : x = fun _ => x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

private theorem phase_plus : (Logical.Gate.phase 0).apply plus =
    invRoot • (Logical.ket 0 + tPhase • Logical.ket 1) := by
  rw [phase_apply]
  funext x
  rw [one_bit x]
  rcases F2.eq_zero_or_eq_one (x 0) with h | h <;>
    simp [h, damp, plus, Logical.ket, ZMod.val_one,
      ← Pi.zero_def, ← Pi.one_def, mul_comm]

private theorem ideal :
    checkX.law ((Logical.Gate.phase 0).apply plus) 0 = (2 + Real.sqrt 2) / 4 := by
  have h : Function.update (1 : Logical.Bits 1) 0 0 = 0 := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  rw [x_law, phase_plus, map_smul, map_add, map_smul, testX_ket, testX_ket, h]
  have hz : Function.update (0 : Logical.Bits 1) 0 0 = 0 := Function.update_eq_self ..
  simp only [coeff, ↓reduceIte, hz]
  rw [show invRoot • (invRoot • Logical.ket (0 : Logical.Bits 1) +
    tPhase • invRoot • Logical.ket 0) =
    (invRoot * invRoot * (1 + tPhase)) • Logical.ket 0 by module]
  rw [mass_smul, ket_unit, map_mul, map_mul, root_mass, phase_sum]
  ring

variable {m : ℕ} {D : Bank m 8}

private noncomputable def prob (D : Bank m 8) (p : Patch m) : ℝ :=
  ∑ r, (checkX.compile fun _ => (0 : Fin 1)).ideal
    ((consume D 0 p).run (encode m plus) r) 0

private theorem prob_of_branch (ok : Clear D) (p : Patch m) (f : F2 → ℂ)
    (hp : p.ket = disturbed m f) (q : ℝ)
    (law : ∀ b : F2, ∃ (a : ℂ) (ψ : State 1),
      damp 0 (fun t => tPhase ^ t.val * f (b + t)) plus = a • ψ ∧
      mass ψ = 1 ∧ checkX.law ψ 0 = q) : prob D p = q := by
  have h := consume_branch ok 0 p plus 1 f (by rw [one_smul, hp])
  calc
    _ = ∑ r, q * mass ((consume D 0 p).run (encode m plus) r) := by
      apply sum_congr rfl
      intro r _
      obtain ⟨c, b, hc⟩ := h r
      obtain ⟨a, ψ, ha, hu, hq⟩ := law b
      rw [hc, ha, encode, Matrix.mulVec_smul, ← encode, smul_smul, Controller.ideal_smul,
        Circuit.compile_correct, hq, mass_smul, encode_mass, hu]
      ring
    _ = q := by rw [← mul_sum, Process.total, encode_mass, plus_unit, mul_one]

private noncomputable def erased (b : F2) : ℂ :=
  if b = 0 then invRoot⁻¹ else 0

private theorem erased_ket (b : F2) :
    damp 0 (fun t => tPhase ^ t.val * erased (b + t)) plus =
      tPhase ^ b.val • Logical.ket (fun _ => b) := by
  funext x
  rw [one_bit x]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one (x 0) with h | h <;>
    simp [h, damp, plus, erased, Logical.ket, F2.add_self,
      ← Pi.zero_def, ← Pi.one_def, invRoot_ne]

-- This probability sums every actual injection branch, including the
-- parity-dependent feedback. Only the final X read is idealized.
private theorem contrast (ok : Clear D) :
    prob D (resetZero m) = 1 / 2 ∧ prob D (pristine m) = (2 + Real.sqrt 2) / 4 := by
  constructor
  · refine prob_of_branch ok _ erased ?_ _ (fun b =>
      ⟨_, _, erased_ket b, ket_unit _, fair _⟩)
    simp [resetZero, Target.ket, disturbed, erased, invRoot_ne]
  · refine prob_of_branch ok _ 1 (disturbed_one m).symm _ ?_
    intro b
    refine ⟨1, (Logical.Gate.phase 0).apply plus, ?_, ?_, ideal⟩
    · simp [phase_apply]
    · rw [Logical.Gate.apply_mass, plus_unit]

-- Instantiate the comparison at distance two on the empty fault path.
example : ∃ D : Bank 1 8, Clear D ∧
    prob D (resetZero 1) = 1 / 2 ∧ prob D (pristine 1) = (2 + Real.sqrt 2) / 4 := by
  classical
  let path : Unit → Finset (Layout.Instruction 1) := fun _ => ∅
  let marks : Layout.Marks Unit (Layout.Instruction 1) 1 0 :=
    ⟨fun _ _ => ⟨fun _ => [], 0, 0⟩, fun _ _ => false, fun _ _ => false,
      fun _ _ => false, fun _ _ => 0⟩
  let P := Layout.port path marks (Function.Embedding.refl _)
  let D : Bank 1 8 := fun _ _ => hardware P ()
  have ok : Clear D := by
    intro i j bad
    obtain ⟨F, _, hit, bound⟩ := P.witnessed (d := 2) (by decide) le_rfl threshold_pos
    obtain ⟨f, hf, he⟩ := hit () bad
    have hf₀ : f = ∅ := Finset.subset_empty.mp he
    have h : ({∅} : BadFamily (Layout.Instruction 1)) ⊆ F := by simpa [hf₀] using hf
    have h' := (BadFamily.enumerator_le_of_subset h (p := fun _ => 0) (fun _ => le_rfl)).trans
      bound
    norm_num [uniformBound, ComposableFT.clusterBound, effectiveRate] at h'
  exact ⟨D, ok, contrast ok⟩

end SurfaceFactoryFallbackTest
