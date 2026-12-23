/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WireCoverage
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCorrectionRange

/-!
# Logical recovery at the factory output boundary

Move each already proved branch witness to a one-site error on the
selected block or a change of its retained records. The proof leaves
the raw report and every spectator amplitude live.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryOutputRecovery

open PreparedFactory
open FinalFactoryFault (registers outputSlice projectReport workOp)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Dit" => ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Work" => TailOutput R I p
local notation "TRef" => TailReference R I p
local notation "Site" => ElementarySwap.Site I
local notation "Grid" => ElementarySwap.Basis I p
local notation "Rest" => PairedReplacement.Spectator TRef I p
local notation "Residue" => (W × W) × W

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.LaneSite I p) := inferInstance
local instance :
    Fintype {s : PairedReplacement.LaneSite I p // s ≠ PrivateRejectionFlags.flagSite p} :=
  inferInstance
local instance : Fintype (PairedReplacement.SpareBank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output TRef I p) := inferInstance
local instance : DecidableEq Work := inferInstance

/-- Keep all physical records, including the observed report and the
retained computational value of its flag register, as distinct indices. -/
noncomputable def branchSlice (A : W → Matrix Work R ℂ) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) : W → ℂ :=
  fun x => (A t.report *ᵥ ψ)
    (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x)

omit [Fintype R] [DecidableEq R] in
theorem outputSlice_eq (φ : Work → ℂ) (t : FactoryOutputRecord R I p) :
    outputSlice p φ ((PairedReplacement.flags p t.bank, t.other), t.scratch)
        ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1) =
      fun x => φ (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x) := by
  funext x
  change φ (selectedOutputRow p t.reference t.other t.probes
    ((PairedReplacement.splitFlags p).symm (PairedReplacement.splitFlags p t.bank))
    t.scratch x) = _
  rw [Equiv.symm_apply_apply]

private theorem ideal_slice (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (ψ : R → ℂ)
    (f : W) (v : Residue) (s : Rest) :
    ∃ c : ℂ, outputSlice p (nativeFactoryBranch p R α ha h₀ e 0 f *ᵥ ψ) v s =
      c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  exact ideal_selectedScalar p α ha h₀ e hm ψ
    ⟨f, s.1.1, v.1.2, s.1.2, (PairedReplacement.splitFlags p).symm (s.2, v.1.1), v.2⟩

private theorem ideal_beforeReadout_slice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (ψ : R → ℂ) (v : Residue) (s : Rest) :
    ∃ c : ℂ,
      outputSlice p (FactoryTerminalClock.beforeReadout p α ha h₀ e *ᵥ ψ) v s =
        c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  obtain ⟨c, hc⟩ := ideal_slice p α ha h₀ e hm ψ v.1.1 v s
  refine ⟨c, ?_⟩
  rw [← hc]
  funext x
  have hA : nativeFactoryBranch p R α ha h₀ e 0 v.1.1 =
      projectReport p v.1.1 * FactoryTerminalClock.beforeReadout p α ha h₀ e := by
    simp only [nativeFactoryBranch, afterTail, ElementaryReplacement.publishedBranch,
      ElementaryReplacement.replacementBranch, projectReport, FactoryTerminalClock.beforeReadout,
      Matrix.mul_assoc]
  rw [hA, ← Matrix.mulVec_mulVec, outputSlice, outputSlice, projectReport,
    Matrix.mulVec_diagonal]
  change _ = (if PairedReplacement.flags p
    ((PairedReplacement.splitFlags p).symm (s.2, v.1.1)) = v.1.1 then 1 else 0) * _
  have hf := congrArg Prod.snd ((PairedReplacement.splitFlags p).apply_symm_apply (s.2, v.1.1))
  change PairedReplacement.flags p
    ((PairedReplacement.splitFlags p).symm (s.2, v.1.1)) = v.1.1 at hf
  rw [ite_eq_left hf, one_mul]

/-- Changing a retained reference-side record changes its coefficient
and preserves the selected block for every fixed report. -/
private theorem refOutput_scalar (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (E : Matrix TRef TRef ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, branchSlice p
      (fun f => ElementaryReplacement.refOutOp p E * nativeFactoryBranch p R α ha h₀ e 0 f)
      ψ t = c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  classical
  choose c hc using fun s : TRef => ideal_selectedScalar p α ha h₀ e hm ψ
    { t with reference := s }
  refine ⟨∑ s, E t.reference s * c s, ?_⟩
  funext x
  rw [branchSlice, ← Matrix.mulVec_mulVec, ElementaryReplacement.refOutOp_mulVec]
  change (∑ s : TRef, E t.reference s * (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
    (selectedOutputRow p s t.other t.probes t.bank t.scratch x)) = _
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [congrFun (hc s) x]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem heldOutput_scalar (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (s : FactorySelectionLifetime.Wire p I) (K : DitOp) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, branchSlice p
      (fun f => FactoryClockedIdle.heldOutputOp p (s.op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f) ψ t =
      c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  have h := FactoryClockedIdle.heldOutput_selectedScalar p α ha h₀ e hm
    (s.op (R := R) p K) ψ t.report ((PairedReplacement.flags p t.bank, t.other), t.scratch)
    ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  let φ : Work → ℂ := FactoryClockedIdle.heldOutputOp p (s.op (R := R) p K) *ᵥ
    (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
  have hc' : outputSlice p φ ((PairedReplacement.flags p t.bank, t.other), t.scratch)
      ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1) =
      c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := hc
  rw [outputSlice_eq] at hc'
  unfold branchSlice
  rw [← Matrix.mulVec_mulVec]
  exact hc'

private def wordUpdate (a : W × Residue) (z : Site) (b : ZMod p) : W × Residue :=
  match z with
  | (i, some .data) => (Function.update a.1 i b, a.2)
  | (i, some .reject) => (a.1, ((Function.update a.2.1.1 i b, a.2.1.2), a.2.2))
  | (i, some .target) => (a.1, ((a.2.1.1, Function.update a.2.1.2 i b), a.2.2))
  | (i, none) => (a.1, (a.2.1, Function.update a.2.2 i b))

omit [Fintype I] [Fact p.Prime] in
private theorem wires_update (a : W × Residue) (z : Site) (b : ZMod p) :
    (FinalFactoryFault.wires p) (wordUpdate p a z b) =
      Function.update ((FinalFactoryFault.wires p) a) z b := by
  funext ⟨i, s⟩
  obtain ⟨j, t⟩ := z
  let g (a : W × Residue) := ElementarySwap.withScratch p
    (FlaggedCoupling.pack p a.2.1.1 a.1 a.2.1.2) a.2.2
  change g (wordUpdate p a (j, t) b) (i, s) = Function.update (g a) (j, t) b (i, s)
  by_cases h : i = j
  · subst j
    rcases s with _ | s <;> rcases t with _ | t <;>
      (try cases s) <;> (try cases t) <;>
      simp [g, wordUpdate, ElementarySwap.withScratch, FlaggedCoupling.pack, Function.update]
  · rcases s with _ | s <;> rcases t with _ | t <;>
      (try cases s) <;> (try cases t) <;>
      simp [g, wordUpdate, ElementarySwap.withScratch, FlaggedCoupling.pack, Function.update, h]

private theorem workOp_slice_at (φ : Work → ℂ) (z : Site) (K : DitOp) (a : W × Residue)
    (s : Rest) :
    (workOp p (ManyBody.placeAt z K) *ᵥ φ) ((registers p).symm (a, s)) =
      ∑ b : ZMod p, K ((FinalFactoryFault.wires p) a z) b *
        φ ((registers p).symm (wordUpdate p a z b, s)) := by
  rw [workOp, FactoryProbes.lift_mulVec_fiber, Equiv.apply_symm_apply,
    Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply]
  rw [ManyBody.placeAt_mulVec_apply]
  congr 1
  funext b
  rw [← wires_update, Function.comp_apply, Equiv.symm_apply_apply]

omit [Fintype I] in
private theorem spectator_update (v : Residue) (z : Site)
    (hz : z.2 ≠ some .data) (x : W) (b : ZMod p) :
    wordUpdate p (x, v) z b = (x, (wordUpdate p (0, v) z b).2) ∧
      (FinalFactoryFault.wires p) (x, v) z = (FinalFactoryFault.wires p) (0, v) z := by
  obtain ⟨i, z⟩ := z
  rcases z with _ | z
  · exact ⟨rfl, rfl⟩
  cases z with
  | data => exact (hz rfl).elim
  | reject | target => exact ⟨rfl, rfl⟩

/-- On the selected word a terminal insertion has the original
one-site action. On another wire it combines intact selected slices. -/
private theorem workOp_slice_support (S : W → ℂ) (φ : Work → ℂ)
    (hφ : ∀ v s, ∃ c : ℂ, outputSlice p φ v s = c • S)
    (z : Site) (K : DitOp) (v : Residue) (s : Rest) :
    SelectedSupport p S (outputSlice p (workOp p (ManyBody.placeAt z K) *ᵥ φ) v s) := by
  classical
  by_cases hz : z.2 = some .data
  · obtain ⟨i, z⟩ := z
    change z = some .data at hz
    subst z
    obtain ⟨c, hc⟩ := hφ v s
    have he : outputSlice p (workOp p (ManyBody.placeAt (i, some .data) K) *ᵥ φ) v s =
        ManyBody.placeAt i K *ᵥ (c • S) := by
      funext x
      change (workOp p _ *ᵥ φ) ((registers p).symm ((x, v), s)) = _
      rw [workOp_slice_at, ManyBody.placeAt_mulVec_apply]
      change (∑ b, K (x i) b * outputSlice p φ v s (Function.update x i b)) = _
      exact Finset.sum_congr rfl fun b _ =>
        congrArg (K (x i) b * ·) (congrFun hc (Function.update x i b))
    rw [he, Matrix.mulVec_smul, ← Matrix.smul_mulVec]
    have hs : (c • ManyBody.placeAt i K : Matrix W W ℂ) ∈
        ManyBody.supportedOperators (fun _ : I => Dit) {i} :=
      (ManyBody.supportedOperators (fun _ : I => Dit) {i}).smul_mem
        (ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) i K) c
    exact SelectedSupport.of_site p (ManyBody.mem_supportedOperators_iff.mp hs) rfl
  · let next (b : Dit) := (wordUpdate p (0, v) z b).2
    choose c hc using fun b : Dit => hφ (next b) s
    let coeff := ∑ b, K ((FinalFactoryFault.wires p) (0, v) z) b * c b
    have he : outputSlice p (workOp p (ManyBody.placeAt z K) *ᵥ φ) v s = coeff • S := by
      funext x
      change (workOp p _ *ᵥ φ) ((registers p).symm ((x, v), s)) = _
      rw [workOp_slice_at]
      simp only [coeff, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by
        rw [(spectator_update p v z hz x b).1, (spectator_update p v z hz x b).2,
          show φ ((registers p).symm ((x, next b), s)) = c b * S x from congrFun (hc b) x,
          mul_assoc]
    rw [he]
    exact SelectedSupport.clean p S coeff

/-- A local swap-grid operation followed by the actual report projector
preserves the selected error bound when the unmeasured input factors. -/
theorem projectedGrid_support (S : W → ℂ) (B : Matrix Work R ℂ) (ψ : R → ℂ)
    (hclean : ∀ t, ∃ a : ℂ, branchSlice p (fun _ => B) ψ t = a • S)
    (z : Site) (K : DitOp) (t : FactoryOutputRecord R I p) :
    SelectedSupport p S (branchSlice p (fun f => projectReport p f *
      (workOp p (ManyBody.placeAt z K) * B)) ψ t) := by
  have hB (v : Residue) (s : Rest) : ∃ a : ℂ, outputSlice p (B *ᵥ ψ) v s = a • S :=
    hclean ⟨v.1.1, s.1.1, v.1.2, s.1.2, (PairedReplacement.splitFlags p).symm (s.2, v.1.1), v.2⟩
  have h := workOp_slice_support p S _ hB z K
    ((PairedReplacement.flags p t.bank, t.other), t.scratch)
    ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1)
  rw [outputSlice_eq] at h
  unfold branchSlice
  simp only [← Matrix.mulVec_mulVec, projectReport, Matrix.mulVec_diagonal]
  by_cases ht : PairedReplacement.flags p t.bank = t.report
  · simpa only [selectedOutputRow, ht, ite_true, one_mul] using h
  · simpa only [selectedOutputRow, ht, ite_false, zero_mul] using
      (show SelectedSupport p S (fun _ => 0) from SelectedSupport.zero p S)

/-- Support of a terminal operator on the physical swap grid. This
includes a selected-data identity replacement and retained spare or
scratch operators. -/
theorem gridOutput_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (z : Site) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (branchSlice p (fun f => workOp p (ManyBody.placeAt z K) *
        nativeFactoryBranch p R α ha h₀ e 0 f) ψ t) := by
  have h := workOp_slice_support p _ _
    (ideal_slice p α ha h₀ e hm ψ t.report) z K
    ((PairedReplacement.flags p t.bank, t.other), t.scratch)
    ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1)
  rw [outputSlice_eq] at h
  unfold branchSlice
  rw [← Matrix.mulVec_mulVec]
  exact h

/-- A fault before its own readout changes the reported flag only
after physical selection. The branch retains the sum over old flag
values and multiplies by the actual reported-word projector. -/
theorem readout_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (i : I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (branchSlice p (fun f => projectReport p f *
        (workOp p (ManyBody.placeAt (i, some .reject) K) *
          FactoryTerminalClock.beforeReadout p α ha h₀ e)) ψ t) := by
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  let B := workOp (I := I) (R := TRef) p (ManyBody.placeAt (i, some .reject) K) *
    FactoryTerminalClock.beforeReadout p α ha h₀ e
  have h := workOp_slice_support p S _
    (ideal_beforeReadout_slice p α ha h₀ e hm ψ) (i, some .reject) K
    ((PairedReplacement.flags p t.bank, t.other), t.scratch)
    ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1)
  rw [outputSlice_eq, Matrix.mulVec_mulVec] at h
  change SelectedSupport p S (branchSlice p (fun f => projectReport p f * B) ψ t)
  unfold branchSlice
  simp only [← Matrix.mulVec_mulVec, projectReport, Matrix.mulVec_diagonal]
  by_cases ht : PairedReplacement.flags p t.bank = t.report
  · simpa only [selectedOutputRow, ht, ite_true, one_mul, B] using h
  · simpa only [selectedOutputRow, ht, ite_false, zero_mul] using
      (show SelectedSupport p S (fun _ => 0) from SelectedSupport.zero p S)

open FactoryWireCoverage (WaitWitness NativeWait)

/-- Each of the native wait witnesses supplies the same selected-block
error-space bound as an active gate fault. -/
theorem waitWitness_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (s : WaitWitness p α ha h₀ e) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (branchSlice p (s.branch p K) ψ t) := by
  cases s with
  | core v =>
    cases v with
    | gate g =>
      exact locatedFault_selectedSupport p α ha h₀ e hm g ψ t.report
        t.reference t.other t.probes t.bank t.scratch
    | earlyRecord w =>
      obtain ⟨c, hc⟩ := refOutput_scalar p α ha h₀ e hm (w.op p K) ψ t
      exact hc ▸ SelectedSupport.clean p _ c
    | pairedProbe i =>
      obtain ⟨c, hc⟩ := heldOutput_scalar p α ha h₀ e hm (.probe i) K ψ t
      exact hc ▸ SelectedSupport.clean p _ c
  | held w =>
    obtain ⟨c, hc⟩ := heldOutput_scalar p α ha h₀ e hm w K ψ t
    exact hc ▸ SelectedSupport.clean p _ c
  | terminal w =>
    cases w with
    | record w =>
      obtain ⟨c, hc⟩ := heldOutput_scalar p α ha h₀ e hm w K ψ t
      exact hc ▸ SelectedSupport.clean p _ c
    | selected i => exact gridOutput_support p α ha h₀ e hm (i, some .data) K ψ t
    | spare i => exact gridOutput_support p α ha h₀ e hm (i, some .target) K ψ t
    | scratch i => exact gridOutput_support p α ha h₀ e hm (i, none) K ψ t
  | beforeFlagReadout i => exact readout_support p α ha h₀ e hm i K ψ t

theorem nativeWait_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hd : 1 ≤ d)
    (hm : Fintype.card I = 3 * d + 1) (s : NativeWait p α ha h₀ e) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (branchSlice p (s.branch p K) ψ t) := by
  obtain ⟨v, hv⟩ := s.resolve (R := R) p hd K
  have he : s.branch (R := R) p K = v.branch p K := funext hv
  rw [he]
  exact waitWitness_support p α ha h₀ e hm v K ψ t

/-- The ideal code-space label decoder is the adjoint of the encoder
whose columns are the normalized polynomial-label kets. -/
noncomputable def decodeLabel (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) : Matrix Dit W ℂ :=
  (Matrix.of fun x a => polynomialLabelKet α h₀ d a x)ᴴ

omit [DecidableEq I] in
private theorem label_unique (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) (x : W) {a b : Dit}
    (ha' : x - (fun _ => a) ∈ zeroLabelCode α h₀ d)
    (hb' : x - (fun _ => b) ∈ zeroLabelCode α h₀ d) : a = b := by
  obtain ⟨f, hf⟩ := (mem_polynomialLabelFiber_iff α h₀ d a x).mp ha'
  obtain ⟨g, hg⟩ := (mem_polynomialLabelFiber_iff α h₀ d b x).mp hb'
  have he := Polynomial.eq_of_natDegree_lt_card_of_eval_eq f.poly g.poly ha
    (fun i => (hf i).trans (hg i).symm)
    (max_lt (f.natDegree_le.trans_lt hd) (g.natDegree_le.trans_lt hd))
  rw [← f.eval_zero, ← g.eval_zero, he]

/-- The actual label adjoint sends encoded zero to the logical
computational zero, preserving an arbitrary complex coefficient. -/
theorem decodeLabel_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) (c : ℂ) :
    decodeLabel p α h₀ d *ᵥ (fun x => polynomialLabelKet α h₀ d 0 x * c) =
      fun a => if a = 0 then c else 0 := by
  classical
  funext a
  simp only [decodeLabel, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases he : a = 0
  · subst a
    simp only [ite_true, ← mul_assoc, ← Finset.sum_mul]
    rw [FactoryProbes.labelZero_eq, syndromeTarget_normalized, one_mul]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : x - (fun _ => a) ∈ zeroLabelCode α h₀ d
    · have h' : x - (fun _ => (0 : Dit)) ∉ zeroLabelCode α h₀ d :=
        fun hx => he (label_unique p α ha h₀ hd x h hx)
      have hz : polynomialLabelKet α h₀ d 0 x = 0 :=
        ite_eq_right h'
      rw [hz, zero_mul, mul_zero]
    · have hz : polynomialLabelKet α h₀ d a x = 0 :=
        ite_eq_right h
      rw [hz, star_zero, zero_mul]

/-- Correction followed by the ideal code-space label adjoint. Both
syndrome words and all other record indices remain available. -/
noncomputable def decodedSlice (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (a : W → ℂ) (z y : W) : Dit → ℂ :=
  decodeLabel p α h₀ d *ᵥ (fun x => correctSlice p α ha h₀ d a ((x, z), y))

/-- The one-site error span suffices for actual logical label zero,
for arbitrary fixed unnormalized record amplitudes. -/
theorem decoded_records {T : Type} (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (a : T → W → ℂ)
    (hs : ∀ t, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) (a t)) :
    ∃ junk : T → W × W → ℂ, ∀ t z y,
      decodedSlice p α ha h₀ d (a t) z y = fun l => if l = 0 then junk t (z, y) else 0 := by
  obtain ⟨junk, h⟩ := corrected_records p α ha h₀ hm hd a hs
  refine ⟨junk, fun t z y => ?_⟩
  unfold decodedSlice
  rw [show (fun x => correctSlice p α ha h₀ d (a t) ((x, z), y)) =
    (fun x => polynomialLabelKet α h₀ d 0 x * junk t (z, y)) from funext fun x => h t x z y]
  exact decodeLabel_zero p α ha h₀ (by omega) (junk t (z, y))

end FTQCLean.AharonovBenOr.FactoryOutputRecovery
