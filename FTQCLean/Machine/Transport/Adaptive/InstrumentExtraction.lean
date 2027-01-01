/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.InstrumentTime
import FTQCLean.Machine.Transport.Array.Observables

/-!
# Joint probability of prompt return and successful syndrome extraction

Initialize the data and an isolated reference in Bell pairs. The
controller reports a syndrome and a Pauli frame from the entire
classical record. Test the returned joint state against the line
specified by the report. The deadline event includes all losses from
postselection, even if the carriers are chosen on the fly.
-/

open Finset Matrix Real Pauli ManyBody
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.InstrumentTree

variable {A Ω δ J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : JointLaw A}
  {r d u v e L : ℕ} {p : InstrumentTree A Ω} {C : StabCode δ} {M : J → Pauli δ} {T₂ : ℝ}

omit [Fintype δ] [DecidableEq δ] in
/-- Bell halves can carry an arbitrary reference without spending a
single bit of the seed budget. -/
theorem Seed.bell (g : δ ↪ A) (a : A → F2) : Seed 0 (initAncilla g a) := by
  intro i q U
  have hi : (initAncilla g a).col i = Pi.single (fill g a i) 1 := by
    ext z
    simp [initAncilla, Matrix.one_apply, Pi.single_apply]
  rw [hi, ← QuantumCircuit.productVector_single (X := fun _ : A ↦ F2)]
  exact pays_product q _ U

/-- The unnormalized maximally entangled input has squared norm
equal to the data dimension. -/
theorem norm_bell (g : δ ↪ A) (a : A → F2) :
    ‖initAncilla g a‖ ^ 2 = (Fintype.card (δ → F2) : ℝ) := by
  have ht := compress_initAncilla g a 1
  rw [Matrix.mul_one, submatrix_one _ (fill_injective g a)] at ht
  have hz : (‖initAncilla g a‖ : ℂ) ^ 2 =
      (initAncilla g a * (initAncilla g a)ᴴ).trace := frobenius_norm_sq_eq_trace _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_natCast, hz, trace_mul_comm, ht, trace_one]

omit [Fintype δ] [DecidableEq A] [DecidableEq δ] in
theorem bell_ne_zero (g : δ ↪ A) (a : A → F2) : initAncilla g a ≠ 0 := by
  intro h
  have he := congrArg (fun X : Matrix (A → F2) (δ → F2) ℂ => X (fill g a 0) 0) h
  simp [initAncilla, Matrix.one_apply] at he

/-- Raw mass of the framed Choi test. A zero-dimensional target
sector contributes zero. -/
noncomputable def extraction (M : J → Pauli δ) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (y : Result f (δ → F2)) : ℝ :=
  lineWeight (frameLine M (s y.out y.bits) (F y.out y.bits)) y.amplitude

/-- **Early extraction bound.** Put `r = 1` for controlled-Z matchings
and `r = 2` for arbitrary two-qubit gates. For linear rate and distance
and polynomial space, success is exponentially suppressed below order
`n / sqrt N` pulses at fixed motion and coherence scales. -/
theorem Valid.extraction_le (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (hcap : 2304 * (Feedback.transportRange params (coherentLength u v e T₂)) ^ 2 *
      L ^ 2 * Fintype.card A * Fintype.card δ ≤ (C.numLogical / (r : ℝ)) ^ 2 * d) :
    let n : ℝ := Fintype.card δ
    let Z := C.numLogical / (r : ℝ)
    exp (Z * d / (16 * n) * log 2) *
      byPulse κ params f (extraction M f s F) L p c (initAncilla g a) ≤
      1 + Fintype.card A * Z * d / (12 * n) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hz : C.numLogical / (r : ℝ) * (r * log 2) ≤ C.numLogical * log 2 := by
    field_simp
    exact le_rfl
  simpa only [pow_zero, div_one, one_mul] using
    hv.byPulse_le hτ hκ hu he hp hsep (Seed.bell g a) (bell_ne_zero g a) hr hd hd'
      (log_nonneg (by norm_num)) hz (by positivity) zero_lt_one
      (T := extraction M f s F) (fun ω b => MatrixScore.frame hM (s ω b) (F ω b)) hcap

end AtomArray.Transport.PhaseNoise.InstrumentTree
