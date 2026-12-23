/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordedGram
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.NormalizedInstrument

/-!
# The polynomial factory decoder preserves physical report weights

The syndrome correction is a rectangular isometry. The final label
adjoint is only an isometry on the code image: the one-site error-space
hypothesis is what ensures that no weight is lost there. Both the
external reference and the coherent syndrome registers stay live.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryDecodedInstrument

open PreparedFactory FactoryOutputRecovery FactoryInstrumentBoundary FactoryTerminalClock
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "L" => ZMod p
local notation "S" => W × W
local notation "Z" => (W × W) × W
local notation "Work" => TailOutput R I p
local notation "TRef" => TailReference R I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance

omit [Fintype R] [DecidableEq R] in
/-- The singleton in the correction slice changes neither the input
nor the output Gram matrix. This step does not use a support promise. -/
theorem correctSlice_dot (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (u v : W → ℂ) :
    star (correctSlice p α ha h₀ d u) ⬝ᵥ correctSlice p α ha h₀ d v =
      star u ⬝ᵥ v := by
  let V := coherentPolynomialCorrection (R := Unit) (polynomialFourierWeights p α ha h₀)
    (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1))
  let e : Z ≃ ((Unit × W) × W) × W :=
    ⟨fun z => ((((), z.1.1), z.1.2), z.2),
      fun z => ((z.1.1.2, z.1.2), z.2), fun _ => rfl, fun _ => rfl⟩
  change (∑ z : Z, star ((V *ᵥ (fun w : Unit × W => u w.2)) (e z)) *
    (V *ᵥ (fun w : Unit × W => v w.2)) (e z)) = _
  rw [Equiv.sum_comp e (fun z => star ((V *ᵥ (fun w : Unit × W => u w.2)) z) *
    (V *ᵥ (fun w : Unit × W => v w.2)) z)]
  change star (V *ᵥ (fun w : Unit × W => u w.2)) ⬝ᵥ
    (V *ᵥ (fun w : Unit × W => v w.2)) = _
  have hV : Vᴴ * V = 1 := coherentPolynomialCorrection_isometry _ _ _
  rw [dot_isometry_mulVec hV]
  change (∑ w : Unit × W, star (u w.2) * v w.2) = _
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_unique, dotProduct, Pi.star_apply]

omit [Fintype R] [DecidableEq R] in
/-- On the supported output slices, the label adjoint preserves cross
terms, not only the norm of an individual corrected vector. -/
theorem decodedSlice_dot (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (u v : W → ℂ)
    (hu : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) u)
    (hv : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) v) :
    (∑ t : L × S, star (decodedSlice p α ha h₀ d u t.2.1 t.2.2 t.1) *
      decodedSlice p α ha h₀ d v t.2.1 t.2.2 t.1) = star u ⬝ᵥ v := by
  let a : Bool → W → ℂ := fun b => cond b u v
  obtain ⟨j, hj⟩ := corrected_records p α ha h₀ hm hd a
    (fun b => by cases b <;> assumption)
  have hdecode (b : Bool) (z y : W) :
      decodedSlice p α ha h₀ d (a b) z y = fun l => if l = 0 then j b (z, y) else 0 := by
    unfold decodedSlice
    rw [show (fun x => correctSlice p α ha h₀ d (a b) ((x, z), y)) =
      (fun x => polynomialLabelKet α h₀ d 0 x * j b (z, y)) from funext fun x => hj b x z y]
    exact decodeLabel_zero p α ha h₀ (by omega) _
  have hid : (∑ t : W × S, star (polynomialLabelKet α h₀ d 0 t.1 * j true t.2) *
      (polynomialLabelKet α h₀ d 0 t.1 * j false t.2)) =
      ∑ t : S, star (j true t) * j false t := by
    apply dot_fixedKet
    rw [FactoryProbes.labelZero_eq, syndromeTarget_normalized]
  calc
    _ = ∑ t : S, star (j true t) * j false t := by
      rw [Fintype.sum_prod_type_right]
      apply sum_congr rfl
      intro s _
      change (∑ l, star (decodedSlice p α ha h₀ d (a true) s.1 s.2 l) *
        decodedSlice p α ha h₀ d (a false) s.1 s.2 l) = _
      simp_rw [hdecode]
      simp only [apply_ite star, star_zero, ite_mul, mul_ite, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = star (correctSlice p α ha h₀ d u) ⬝ᵥ correctSlice p α ha h₀ d v := by
      symm
      change (∑ t : Z, star (correctSlice p α ha h₀ d (a true) t) *
        correctSlice p α ha h₀ d (a false) t) = _
      rw [← Equiv.sum_comp (Equiv.prodAssoc W W W).symm]
      simpa only [Equiv.prodAssoc_symm_apply, hj] using hid
    _ = _ := correctSlice_dot p α ha h₀ d u v

omit [DecidableEq R] in
/-- The composed decoder preserves the entire effect of a fixed
physical alternative, even across different reference input columns. -/
theorem decode_gram (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R (W × R)) (i : K.Index)
    (hs : ∀ a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => K.op i (x, r) a)) :
    ((decode p α ha h₀ d K).op i)ᴴ * (decode p α ha h₀ d K).op i =
      (K.op i)ᴴ * K.op i := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  let out (l : L) (r : R) (s : S) (b : R) :=
    decodedSlice p α ha h₀ d (fun x => K.op i (x, r) b) s.1 s.2 l
  let g (t : L × (R × S)) := star (out t.1 t.2.1 t.2.2 a) * out t.1 t.2.1 t.2.2 a'
  let j (t : W × R) := star (K.op i t a) * K.op i t a'
  change (∑ t, g t) = ∑ t, j t
  rw [Fintype.sum_prod_type_right g, Fintype.sum_prod_type
    (fun t : R × S => ∑ l : L, g (l, t)), Fintype.sum_prod_type_right j]
  apply sum_congr rfl
  intro r _
  have h := decodedSlice_dot p α ha h₀ hm hd _ _ (hs a r) (hs a' r)
  rw [Fintype.sum_prod_type_right] at h
  exact h

omit [DecidableEq R] in
theorem decode_effect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (K : KrausFamily R (W × R))
    (hs : ∀ i a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => K.op i (x, r) a)) :
    (decode p α ha h₀ d K).effect = K.effect :=
  replaceOps_effect K (decode p α ha h₀ d K).op fun i =>
    decode_gram p α ha h₀ hm hd K i (hs i)

omit [DecidableEq R] in
/-- Each true report has exactly the physical effect on the input
reference after ideal decoding, even when the report has zero mass. -/
theorem decode_reportEffect {F : Type} [DecidableEq F] (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R (W × R)) (rpt : K.Index → F) (f : F)
    (hs : ∀ i, rpt i = f → ∀ a r,
      SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
        (fun x => K.op i (x, r) a)) :
    reportEffect (decode p α ha h₀ d K) rpt f = reportEffect K rpt f :=
  reportEffect_of_gram K (decode p α ha h₀ d K).op rpt f fun i hi =>
    decode_gram p α ha h₀ hm hd K i (hs i hi)

omit [DecidableEq R] in
theorem decode_outcome_trace {F : Type} [DecidableEq F] (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R (W × R)) (rpt : K.Index → F) (ρ : Matrix R R ℂ) (f : F)
    (hs : ∀ i, rpt i = f → ∀ a r,
      SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
        (fun x => K.op i (x, r) a)) :
    (outcome (decode p α ha h₀ d K) rpt ρ f).trace = (outcome K rpt ρ f).trace := by
  rw [trace_outcome_eq_trace_effect, trace_outcome_eq_trace_effect,
    decode_reportEffect p α ha h₀ hm hd K rpt f hs]

/-- At the measured boundary, the support property and physical
completeness are independent obligations. With the former proved,
decoding is complete exactly when the actual prefix is complete. -/
theorem terminal_decoded_isTP_iff (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R Work)
    (hs : ∀ i a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (terminal p K).op i (x, r) a)) :
    (decode p α ha h₀ d (terminal p K)).IsTP ↔ K.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, decode_effect p α ha h₀ hm hd _ hs,
    terminal_effect, KrausFamily.isTP_iff_effect_eq_one]

/-- At each hidden physical alternative, ideal correction is applied to
exactly the supported slice of the measured factory, not to an average
over true flags. -/
theorem terminalFault_slice (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e : Fin d ↪ I) (q : Tick I) (fault : KrausFamily L L) :
    let T := terminal p (terminalFaultPrefix (R := R) p α ha h₀ e q fault)
    ∀ i a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op i (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro k ψ t
  have he (f : W) := terminalFaultPrefix_eq (R := R) p α ha h₀ e q fault k f
  rw [funext he]
  exact RecoveryComplementaryFactory.terminal_support p α ha h₀ e (by omega) q
    (fault.op k) ψ t

theorem terminalFault_decoded_report_trace (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (q : Tick I) (fault : KrausFamily L L) (ρ : Matrix R R ℂ) (f : W) :
    let K := terminalFaultPrefix p α ha h₀ e q fault
    let T := terminal p K
    (outcome (decode p α ha h₀ d T) (report p K) ρ f).trace =
      (outcome T (report p K) ρ f).trace :=
  decode_outcome_trace p α ha h₀ hm hd _ _ ρ f fun i _ =>
    terminalFault_slice p α ha h₀ hm e q fault i

/-- The physical terminal replacement followed by the actual ideal
decoder is trace preserving, although the label adjoint alone is not. -/
theorem terminalFault_decoded_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (q : Tick I) {fault : KrausFamily L L} (hF : fault.IsTP) :
    (decode p α ha h₀ d (terminal p (terminalFaultPrefix (R := R) p α ha h₀ e q fault))).IsTP := by
  exact (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (terminalFault_slice p α ha h₀ hm e q fault)).mpr
      (terminalFaultPrefix_isTP p α ha h₀ e q hF)

/-- Discarding the fixed logical zero does not change normalization.
This is the actual quantum spectator channel, including both syndrome
words and the live reference; it is not a family of normalized states
conditioned on each record. -/
theorem terminalFault_spectator_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (q : Tick I) {fault : KrausFamily L L} (hF : fault.IsTP) :
    let T := terminal p (terminalFaultPrefix (R := R) p α ha h₀ e q fault)
    (restrictLabel (decode p α ha h₀ d T) 0).IsTP := by
  dsimp only
  apply restrictLabel_isTP _ _ (terminalFault_decoded_isTP p α ha h₀ hm hd e q hF)
  rintro i ⟨l, r, z, y⟩ a hl
  exact decode_off_zero p α ha h₀ hm hd _ i a r
    (terminalFault_slice p α ha h₀ hm e q fault i a r) l hl z y

end FTQCLean.AharonovBenOr.FactoryDecodedInstrument
