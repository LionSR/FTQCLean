/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.CausalTower
import FTQCLean.FT.Tower.Clifford.Output.Tower

/-!
# The output state of the Steane simulation on an injected input, one level

`STower.level_out` describes the output state of `FT(C)` when all qubits of `C` start in prepared
states. Here some qubits of `C` carry an input `σ`, for example raw magic states. The input is not
encoded: each of its qubits goes through the injection encoder of the Steane code
(`MInj.encProg`), which is not fault tolerant.

## Main statements

* `Circuit.outValI`: the output on a record for an input `ρ`, tested by a Pauli operator;
  `Circuit.fourier_outValI`, `Circuit.outValI_shift`: the Heisenberg picture and the frame lemma.
* `level_outI`: one level with decoded outputs, for an input of `FT(C)` that simulates one of `C`.
* `ift`: the injection encoders, `FT(C)`, and the decoders of the outputs.
* `level_out_inj` (**one level with injected inputs and decoded outputs**): for Pauli faults fixed
  in advance, the corrected outputs are those of `C` on the input `σ` with the faults `CFrame.injG`,
  up to a Pauli error that is zero on every clean output. These faults are zero at the good
  locations, and causal (`CFrame.simG_local`). A fault of an encoder counts as a fault of the first
  location on its qubit (`MInj.phiS`).

## Restrictions

Clifford gates, Pauli faults fixed in advance, and one level. The recursion over the levels and
gates that depend on outcomes are in `FTQCLean.FT.Tower.Magic.InjectedOutput`. Waits and the law of
the errors are not done.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2 and 13.4, Lemma 14.5 and Procedure 14.1; *Fault-Tolerant Quantum
Computation with Constant Overhead*, `arXiv:1310.2984v3`, Section 5. The sources do not write out
this statement.
-/

open Finset Matrix

open scoped ComplexOrder

namespace STower

open CSSTower HTower ATower MTower MInj

/-! ### The output of a circuit on an input -/

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The output of the circuit on the record `r`, for the input `ρ`**, tested by the Pauli operator
`w`: the sum of `tr (K_m ρ K_mᴴ w)` over the branches `m` with the record `r`. -/
noncomputable def outValI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (w : PV C.Q)
    (r : C.L → Bool) : ℂ :=
  ∑ m, if C.qrecord F m = r then trace (ρ * ((C.krausOf F m)ᴴ * pmat4 w * C.krausOf F m)) else 0

variable (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)

/-- **The output in the Heisenberg picture.** -/
theorem fourier_outValI (F : C.L → Fault) (w : PV C.Q) (a : C.L → Bool) :
    ∑ r, (chiR a r : ℂ) * C.outValI ρ F w r =
      trace (ρ * pmatO (sback C.basis C.had C.ph C.dg a F C.prog (some w))) := by
  have h := heis_progS C.basis C.had C.ph C.dg a F C.prog C.nodup (some w)
  rw [C.toCircuit.length_prog] at h
  have h' := smul_right_injective _ (pow_ne_zero (Fintype.card C.L) (two_ne_zero : (2 : ℂ) ≠ 0)) h
  beta_reduce at h'
  rw [← h', Matrix.mul_sum, Matrix.trace_sum]
  simp only [outValI, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single (C.qrecord F m)]
  · rw [ite_eq_left rfl, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rfl
  · intro r _ hr
    rw [ite_eq_right (Ne.symm hr), mul_zero]
  · simp

/-- **The frame lemma for the output, on an input.** -/
theorem outValI_shift (F : C.L → Fault) (w : PV C.Q) :
    C.outValI ρ F w =
      fun r => F2.sign ℂ (F2.ofBool (errSign (C.endFrame F) w)) * C.outValI ρ 0 w (r + C.frec F) :=
        by
  refine eq_of_sum_chiR_eq fun a => ?_
  rw [C.fourier_outValI, sback_frame _ _ _ _ _ _ _ C.nodup, pmatO_addPh, phaseChar_sgn4, bf_add,
    F2.sign_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← C.fourier_outValI ρ 0 w a,
      mul_sum]
  refine (Fintype.sum_equiv (Equiv.addRight (C.frec F)) _ _ fun r => ?_).symm
  have h2 : (chiR a (C.frec F) : ℂ) * chiR a (C.frec F) = 1 := by
    exact_mod_cast chiR_mul_self a (C.frec F)
  simp only [Equiv.coe_addRight, chiR_add, Complex.ofReal_mul, ← chiR_eq_sg]
  change (chiR a r : ℂ) * (F2.sign ℂ (F2.ofBool (errSign (C.endFrame F) w)) * C.outValI ρ 0 w (r +
    C.frec F)) =
    (chiR a (C.frec F) : ℂ) * F2.sign ℂ (F2.ofBool (errSign (C.endFrame F) w)) *
      (chiR a r * chiR a (C.frec F) * C.outValI ρ 0 w (r + C.frec F))
  linear_combination (-((chiR a r : ℂ) * F2.sign ℂ (F2.ofBool (errSign (C.endFrame F) w)) *
    C.outValI ρ 0 w (r + C.frec F))) * h2

variable {ρ}

/-- **A record of probability zero has no output.** -/
theorem outValI_eq_zero (hρ : ρ.PosSemidef) (F : C.L → Fault) (w : PV C.Q) {r : C.L → Bool}
    (h : recDistI C ρ F r = 0) : C.outValI ρ F w r = 0 := by
  have h0 := fun m => hρ.mul_mul_conjTranspose_same (C.krausOf F m)
  refine sum_eq_zero fun m _ => ?_
  split_ifs with hm
  · have h1 := (sum_eq_zero_iff_of_nonneg fun m _ => by
      split_ifs
      · exact (Complex.nonneg_iff.mp (h0 m).trace_nonneg).1
      · exact le_rfl).1 h m (mem_univ m)
    rw [ite_eq_left hm] at h1
    have h2 : C.krausOf F m * ρ * (C.krausOf F m)ᴴ = 0 := (h0 m).trace_eq_zero_iff.1
      (Complex.ext h1 (Complex.nonneg_iff.mp (h0 m).trace_nonneg).2.symm)
    have h3 : trace (ρ * ((C.krausOf F m)ᴴ * pmat4 w * C.krausOf F m)) =
        trace (C.krausOf F m * ρ * (C.krausOf F m)ᴴ * pmat4 w) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h3, h2, Matrix.zero_mul, Matrix.trace_zero]
  · rfl

variable (ρ)

/-- **Trivial faults do not change the output.** -/
theorem outValI_gauge (w : PV C.Q) (F : C.L → Fault) (x : C.L → Bool)
    (op : C.L → Op C.Q) (hop : ∀ y ∈ C.prog, op y.1 = y.2) :
    C.outValI ρ (fun l => F l + gaugeF (C.basis l) (op l) (x l)) w = C.outValI ρ F w := by
  refine eq_of_sum_chiR_eq fun a => ?_
  rw [C.fourier_outValI, C.fourier_outValI]
  exact congrArg (fun W => trace (ρ * pmatO W)) (sback_congr C.basis C.had C.ph C.dg a
    (fun y hy w => by
      rw [hop y hy]
      exact sstep_gauge _ _ _ _ _ _ _ _ _) _)

/-- Without a Pauli operator, the output on a record is the probability of the record. -/
theorem re_outValI_one (F : C.L → Fault) (r : C.L → Bool) :
    (C.outValI ρ F (0, 0, 0) r).re = recDistI C ρ F r := by
  unfold outValI recDistI
  rw [Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [pmat4_zero, Matrix.mul_one, trace_conj_eq]
  · rfl

end Circuit

/-! ### Programs without measurements before and after a circuit -/

section Cat

variable {Out : Type} (S : STower.Circuit Out) (E : Pre S.Q)

/-- The Heisenberg evolution through a circuit followed by a measurement-free program. -/
theorem sback_postCat (F : (postCat S E).L → Fault) (w : PV S.Q) (a : (postCat S E).L → Bool) :
    sback (postCat S E).basis (postCat S E).had (postCat S E).ph (postCat S E).dg a F
      (postCat S E).prog (some w) = sback S.basis S.had S.ph S.dg (a ∘ Sum.inl) (F ∘ Sum.inl)
        S.prog (E.back (F ∘ Sum.inr) (some w)) := by
  rw [show (postCat S E).prog = S.prog.map (fun x => ((Sum.inl x.1 : S.L ⊕ E.Lp), x.2)) ++
    E.prog.map (fun x => ((Sum.inr x.1 : S.L ⊕ E.Lp), x.2)) from rfl, sback_append,
    sback_map_fst, sback_map_fst]
  exact congrArg _ (sback_char E.noMeas _ _ _ _ _ _ _ _)

/-- **Sums over the records of a circuit followed by a measurement-free program, on an input.** -/
theorem sum_outValI_postCat (ρ : Matrix (S.Q → F2) (S.Q → F2) ℂ) (F : (postCat S E).L → Fault)
    {w w' : PV S.Q} (hw : E.back 0 (some w) = some w') (g : (S.L → Bool) → ℂ) :
    ∑ r, g (r ∘ Sum.inl) * (postCat S E).outValI ρ F w r = ∑ s, g s *
      (F2.sign ℂ (F2.ofBool (spair (frun E.basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr)
        E.prog 0) w)) *
        S.outValI ρ (F ∘ Sum.inl) w' s) := by
  have h : (postCat S E).outValI ρ F w = fun r => if r ∘ Sum.inr = 0 then
      F2.sign ℂ (F2.ofBool (spair (frun E.basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr)
        E.prog 0) w)) *
        S.outValI ρ (F ∘ Sum.inl) w' (r ∘ Sum.inl) else 0 := by
    refine eq_of_sum_chiR_eq fun a => ?_
    rw [(postCat S E).fourier_outValI]
    rw [sback_postCat, E.back_frame, hw, sback_addPh, pmatO_addPh, phaseChar_sgn4, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, ← S.fourier_outValI, mul_sum,
      ← (Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm.sum_comp, Fintype.sum_prod_type_right,
      sum_eq_single (0 : E.Lp → Bool)]
    · refine sum_congr rfl fun r _ => ?_
      have e1 : ((Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm (r, 0)) ∘ Sum.inr = 0 := by
        funext l; rfl
      have e2 : ((Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm (r, 0)) ∘ Sum.inl = r := by
        funext l; rfl
      have e3 : chiR a ((Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm (r, 0)) =
          chiR (a ∘ Sum.inl) r := by
        unfold chiR
        rw [Fintype.prod_sum_type]
        simp
      simp only [e1, e2, e3, ↓reduceIte]
      ring
    · intro b _ hb
      refine sum_eq_zero fun r _ => ?_
      have e1 : ((Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm (r, b)) ∘ Sum.inr = b := by
        funext l; rfl
      simp [e1, hb]
    · simp
  rw [h]
  exact sum_sum_records g fun s =>
    F2.sign ℂ (F2.ofBool (spair (frun E.basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr) E.prog
      0) w)) *
      S.outValI ρ (F ∘ Sum.inl) w' s

/-- **Sums over the records of a measurement-free program followed by a circuit**: if the
expectations of the Heisenberg evolutions through both on `ρ` are those through `S` with the faults
`G` on `ω`, the outputs agree. -/
theorem sum_outValI_preCat (ρ ω : Matrix (S.Q → F2) (S.Q → F2) ℂ) (F : (preCat S E).L → Fault)
    (G : S.L → Fault) (w : PV S.Q)
    (h : ∀ a : S.L → Bool, trace (ρ * pmatO (E.back (F ∘ Sum.inl)
        (sback S.basis S.had S.ph S.dg a (F ∘ Sum.inr) S.prog (some w)))) =
      trace (ω * pmatO (sback S.basis S.had S.ph S.dg a G S.prog (some w))))
    (g : (S.L → Bool) → ℂ) :
    ∑ r, g (r ∘ Sum.inr) * (preCat S E).outValI ρ F w r = ∑ s, g s * S.outValI ω G w s := by
  have h0 : (preCat S E).outValI ρ F w =
      fun r => if r ∘ Sum.inl = 0 then S.outValI ω G w (r ∘ Sum.inr) else 0 := by
    refine eq_of_sum_chiR_eq fun a => ?_
    have h1 : sback (preCat S E).basis (preCat S E).had (preCat S E).ph (preCat S E).dg a F
        (preCat S E).prog (some w) = E.back (F ∘ Sum.inl)
          (sback S.basis S.had S.ph S.dg (a ∘ Sum.inr) (F ∘ Sum.inr) S.prog (some w)) := by
      rw [show (preCat S E).prog = E.prog.map (fun x => ((Sum.inl x.1 : E.Lp ⊕ S.L), x.2)) ++
        S.prog.map (fun x => ((Sum.inr x.1 : E.Lp ⊕ S.L), x.2)) from rfl, sback_append,
        sback_map_fst, sback_map_fst]
      exact sback_char E.noMeas _ _ _ _ _ _ _ _
    rw [(preCat S E).fourier_outValI, h1, h, ← S.fourier_outValI,
      ← (Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm.sum_comp, Fintype.sum_prod_type,
      sum_eq_single (0 : E.Lp → Bool)]
    · refine sum_congr rfl fun r _ => ?_
      have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) ∘ Sum.inl = 0 := by
        funext l; rfl
      have e2 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) ∘ Sum.inr = r := by
        funext l; rfl
      have e3 : chiR a ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) =
          chiR (a ∘ Sum.inr) r := by
        unfold chiR
        rw [Fintype.prod_sum_type]
        simp
      simp only [e1, e2, e3, ↓reduceIte]
    · intro b _ hb
      refine sum_eq_zero fun r _ => ?_
      have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (b, r)) ∘ Sum.inl = b := by
        funext l; rfl
      simp [e1, hb]
    · simp
  rw [h0, ← (Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm.sum_comp, Fintype.sum_prod_type,
    sum_eq_single (0 : E.Lp → Bool)]
  · refine sum_congr rfl fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) ∘ Sum.inl = 0 := by
      funext l; rfl
    have e2 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) ∘ Sum.inr = r := by
      funext l; rfl
    simp only [e1, e2, ↓reduceIte]
  · intro b _ hb
    refine sum_eq_zero fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (b, r)) ∘ Sum.inl = b := by
      funext l; rfl
    simp [e1, hb]
  · simp

end Cat

/-! ### One level of the simulation, on an input -/

section Level

variable {Out I : Type} {C : STower.Circuit Out}
  {ω : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ} {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}

variable (C ω ρ) in
/-- **The input `ω` of `FT(C)` simulates the input `ρ` of `C` for the operator `w` on the output**:
`MTower.SimIn` with the operator `x` on the output of `FT(C)` that lifts `w`. -/
def SimOut (w : PV C.Q) (x : PV (sft C).Q) : Prop :=
  ∀ c : (sft C).L → Bool, Adm C.prog c →
    trace (ω * pmatO (sback (sft C).basis (sft C).had (sft C).ph (sft C).dg c 0 (sft C).prog
      (some x))) =
    trace (ρ * pmatO (sback C.basis C.had C.ph C.dg (aOf C.prog c) 0 C.prog (some w)))

/-- **The ideal output of `FT(C)` on the records that decode to `s`, on an input.** -/
theorem push_outValI (hs : SimIn C ω ρ) (hω : IsDensity ω) (hρ : IsDensity ρ) {w : PV C.Q}
    {x : PV (sft C).Q} (hx : SimOut C ω ρ w x) :
    (fun s => ∑ r : (sft C).L → Bool, if decS C r = s then (sft C).outValI ω 0 x r else 0) =
        C.outValI ρ 0 w := by
  refine eq_of_sum_chiR_eq fun a => ?_
  have h := ((sft C).fourier_outValI ω 0 x _).trans (hx _ (adm_cOf a).1)
  rw [(adm_cOf a).2, sback_mask C.basis C.had C.ph C.dg 0
    (and_isMeasAt C.nodup a), ← C.fourier_outValI] at h
  rw [← h]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single (decS C r) (fun s _ hs => by rw [ite_eq_right (Ne.symm hs), mul_zero])
    (by simp), ite_eq_left rfl]
  by_cases h0 : recDistI (sft C) ω 0 r = 0
  · have h1 := (sft C).outValI_eq_zero hω.psd 0 x h0
    exact (mul_eq_zero_of_right _ h1).trans (mul_eq_zero_of_right _ h1).symm
  · have h1 : chiR a (decS C r) = chiR (cOf C.prog a) r :=
      (congrArg (chiR a) (decRecS_good C.nodup _ _ _ (hs.goodRec hω hρ h0))).trans (chiR_tm a r)
    rw [h1]
    rfl

theorem decS_addI {φ r : (sft C).L → Bool} (h : GoodRec C.prog r) :
    decS C (r + φ) = decS C φ + decS C r :=
  (congrArg (decS C) (add_comm r φ)).trans (decRecS_add C.had C.ph C.basis φ r h)

theorem outEst_addI {φ r : (sft C).L → Bool} (h : GoodRec C.prog r) :
    outEst C (r + φ) = outEst C φ := by
  refine (congrArg (outEst C) (add_comm r φ)).trans ?_
  have h1 : TrRel (⟨0, 0⟩ : TrSt C.Q C.L) ⟨0, 0⟩ ⟨0, 0⟩ := ⟨rfl, rfl, by funext l; rfl⟩
  obtain ⟨k1, k2⟩ := trackS_rel (φ := φ) C.had C.ph C.basis h C.prog (A := (⟨0, 0⟩, ⟨0, 0⟩))
    (B := (⟨0, 0⟩, ⟨0, 0⟩)) (C := (⟨0, 0⟩, ⟨0, 0⟩)) h1 h1
  exact Prod.ext k1.1 k2.1

/-- **One level of the simulation with decoded outputs, on an input**: `STower.level_out` for an
input `ω` of `FT(C)` that simulates the input `ρ` of `C`. -/
theorem level_outI [Fintype I] [DecidableEq I] (hs : SimIn C ω ρ) (hω : IsDensity ω)
    (hρ : IsDensity ρ) {o : I → C.Q} (ho : Function.Injective o)
    (hO : ∀ i, ∃ y ∈ C.prog, o i ∈ y.2.supp)
    (hx : ∀ A A' : C.Q → Bool, (∀ q, (∀ y ∈ C.prog, q ∉ y.2.supp) → A q = false ∧ A' q = false) →
      SimOut C ω ρ (0, A, A') (0, lay decU (dbl A), lay decV (dbl A')))
    {Φ : Finset (sft C).L} {F : (dft C o).L → Fault}
    (hF : ∀ s, s ∉ Φ → F (Sum.inl s) = 0) :
    ∃ e : (C.Q → Bool) × (C.Q → Bool),
      (∀ i, CleanOut C o Φ F i → e.1 (o i) = false ∧ e.2 (o i) = false) ∧
      ∀ A A' : C.Q → Bool, (∀ q, (∀ i, o i ≠ q) → A q = false ∧ A' q = false) → ∀ s,
        ∑ r : (dft C o).L → Bool, (if decS C (r ∘ Sum.inl) = s then
          F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C (r ∘ Sum.inl)) ((0, A,
            A') : PV C.Q))) else 0) *
            (dft C o).outValI ω F (outOp C A A') r =
          F2.sign ℂ (F2.ofBool (Circuit.errSign e ((0, A, A') : PV C.Q))) *
            C.outValI ρ (fun l => if l ∈ badX C.nodup Φ then
              CFrame.simG C.nodup C.basis C.had C.ph Φ (F ∘ Sum.inl) l else 0) (0, A, A') s := by
  obtain ⟨hG, hfr, hr⟩ := CFrame.frame_simG_inv C (F := F ∘ Sum.inl) hF
  have hcl := exact_of_inv C hG hr
  set G : C.L → Fault := CFrame.simG C.nodup C.basis C.had C.ph Φ (F ∘ Sum.inl)
  replace hfr : C.frec G = decS C ((sft C).frec (F ∘ Sum.inl)) := hfr
  set φ := (sft C).frec (F ∘ Sum.inl) with hφ
  set D := frun (decPost (outB C o)).basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr)
    (decPost (outB C o)).prog 0 with hD
  set E := (sft C).endFrame (F ∘ Sum.inl)
  have hcf := fun w => confine_eq_of_gauge
    (f := fun G => C.outValI ρ G w) C.nodup C.complete (C.outValI_gauge ρ w)
    (badX C.nodup Φ) G hG
  refine ⟨(fun q => (outCor C φ).1 q + D.1.v (Sum.inl q, 2) +
      (fun i => E.1 (Sum.inl q, i)) ⬝ᵥ decV + (C.endFrame G).1 q,
    fun q => (outCor C φ).2 q + D.2.v (Sum.inl q, 2) +
      (fun i => E.2 (Sum.inl q, i)) ⬝ᵥ decU + (C.endFrame G).2 q),
    ?_, ?_⟩
  · rintro i ⟨A, B, l, h1, h2, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨⟨x1, x2⟩, z1, z2⟩ := hcl A B l (o i) h1 h2 h3 h4 h5 h6 h7
    obtain ⟨d1, d2⟩ := decPost_frame (outB_injective C ho) (F ∘ Sum.inr) (Sum.inl (o i), 2)
      fun r hr k => by
        have hq : i = r := ho (Sum.inl_injective hr)
        subst hq
        exact h8 k
    have kX : ∀ v : W7, syn v = 0 → v ⬝ᵥ decV = par v := by decide +kernel
    have kZ : ∀ v : W7, syn v = 0 → v ⬝ᵥ decU = par v := by decide +kernel
    have e1 := kX _ x1
    have e2 := kZ _ z1
    rw [x2, add_dotProduct] at e1
    rw [z2, add_dotProduct] at e2
    have fin : ∀ a b c d : Bool, b = false → c + a = d → a + b + c + d = false := by decide
    exact ⟨fin _ _ _ _ d1 e1, fin _ _ _ _ d2 e2⟩
  · intro A A' hA s
    rw [hcf]
    set x₀ : PV (sft C).Q := (0, lay decU (dbl A), lay decV (dbl A')) with hx₀
    have hback : (decPost (outB C o)).back 0 (some (outOp C A A')) = some x₀ := by
      refine decPost_back (outB_injective C ho) (fun b hb => ?_) fun b hb => ?_
      · rcases b with q | b
        · exact (hA q fun i h => hb i (congrArg Sum.inl h)).1
        · rfl
      · rcases b with q | b
        · exact (hA q fun i h => hb i (congrArg Sum.inl h)).2
        · rfl
    have hz : ∀ q, (∀ y ∈ C.prog, q ∉ y.2.supp) → A q = false ∧ A' q = false := fun q hq =>
      hA q fun i h => let ⟨y, hy, hs⟩ := hO i; hq y hy (h ▸ hs)
    set u : ℂ := F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C φ) ((0, A, A') : PV C.Q)))
    set v : ℂ := F2.sign ℂ (F2.ofBool (spair D (outOp C A A')))
    set w : ℂ := F2.sign ℂ (F2.ofBool (Circuit.errSign E x₀))
    refine (sum_outValI_postCat (sft C) (decPost (outB C o)) ω F hback fun r =>
      if decS C r = s then
        F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C r) ((0, A, A') : PV C.Q))) else 0).trans ?_
    rw [(sft C).outValI_shift ω]
    refine (Equiv.sum_comp (Equiv.addRight φ) _).symm.trans ?_
    have hbb : ∀ {T : Type} (x y : T → Bool), x + y + y = x := fun x y => by
      funext l
      have : ∀ a b : Bool, a + b + b = a := by decide
      exact this _ _
    have h2 : ∀ r : (sft C).L → Bool,
        (if decS C (Equiv.addRight φ r) = s then
          (F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C (Equiv.addRight φ r)) ((0, A,
            A') : PV C.Q))) : ℂ)
            else 0) * (v * (w * (sft C).outValI ω 0 x₀ (Equiv.addRight φ r + φ))) =
        u * v * w * (if decS C r = s + C.frec G then (sft C).outValI ω 0 x₀ r else 0) := by
      intro r
      have e0 : Equiv.addRight φ r = r + φ := rfl
      rw [e0, hbb]
      by_cases h0 : recDistI (sft C) ω 0 r = 0
      · rw [(sft C).outValI_eq_zero hω.psd 0 x₀ h0]
        simp
      · have e1 : decS C (r + φ) = C.frec G + decS C r := by
          rw [decS_addI (hs.goodRec hω hρ h0), hfr]
        have e2 : outCor C (r + φ) = outCor C φ := by
          unfold outCor
          rw [outEst_addI (hs.goodRec hω hρ h0)]
        have e3 : C.frec G + decS C r = s ↔ decS C r = s + C.frec G := by
          constructor
          · rintro rfl
            rw [add_comm (C.frec G), hbb]
          · intro h
            rw [h, add_comm, hbb]
        rw [e1, e2]
        simp only [e3]
        split_ifs <;> ring
    refine (sum_congr rfl fun r _ => h2 r).trans ?_
    rw [← mul_sum]
    have h3 := congrFun (push_outValI hs hω hρ (hx A A' hz)) (s + C.frec G)
    beta_reduce at h3
    rw [hx₀, h3, C.outValI_shift ρ G]
    have k2 : ∀ x : W7, x ⬝ᵥ at2 = x 2 := by decide +kernel
    have h4 : Circuit.errSign (fun q => (outCor C φ).1 q + D.1.v (Sum.inl q, 2) +
          (fun i => E.1 (Sum.inl q, i)) ⬝ᵥ decV + (C.endFrame G).1 q,
        fun q => (outCor C φ).2 q + D.2.v (Sum.inl q, 2) +
          (fun i => E.2 (Sum.inl q, i)) ⬝ᵥ decU + (C.endFrame G).2 q) ((0, A, A') : PV C.Q) =
        Circuit.errSign (outCor C φ) ((0, A, A') : PV C.Q) + spair D (outOp C A A') +
          Circuit.errSign E x₀ + Circuit.errSign (C.endFrame G) ((0, A, A') : PV C.Q) := by
      have s1 : spair D (outOp C A A') = (fun q => D.1.v (Sum.inl q, 2)) ⬝ᵥ A' +
          (fun q => D.2.v (Sum.inl q, 2)) ⬝ᵥ A :=
        congrArg₂ (· + ·) ((dot_lay _ _ _).trans (by simp only [k2]))
          ((dot_lay _ _ _).trans (by simp only [k2]))
      have s2 : Circuit.errSign E x₀ = (fun q => (fun i => E.1 (Sum.inl q, i)) ⬝ᵥ decV) ⬝ᵥ A' +
          (fun q => (fun i => E.2 (Sum.inl q, i)) ⬝ᵥ decU) ⬝ᵥ A :=
        congrArg₂ (· + ·) (dot_lay _ _ _) (dot_lay _ _ _)
      have s3 : ∀ f g h k B : C.Q → Bool, (fun q => f q + g q + h q + k q) ⬝ᵥ B =
          f ⬝ᵥ B + g ⬝ᵥ B + h ⬝ᵥ B + k ⬝ᵥ B := fun f g h k B => by
        rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct]
        rfl
      rw [s1, s2]
      simp only [Circuit.errSign, s3]
      abel
    rw [h4]
    simp only [bf_add, F2.sign_add]
    linear_combination (-(u * v * w * C.outValI ρ 0 (0, A, A') (s + C.frec G))) *
      F2.sign_mul_self (R := ℂ) (F2.ofBool (Circuit.errSign (C.endFrame G) ((0, A,
        A') : PV C.Q)))

end Level

/-! ### The injection of the input -/

section Inject

variable {Out I R : Type} [Fintype R] [DecidableEq R] {C : STower.Circuit Out}

/-- **The injected input simulates the input, for the operators on the outputs.** -/
theorem simOut_inj {ι : R → C.Q} (hι : Function.Injective ι)
    (hS : PrepFirstS (Set.range ι) C.prog) (σ : Matrix (R → F2) (R → F2) ℂ) (A A' : C.Q → Bool)
    (hz : ∀ q, (∀ y ∈ C.prog, q ∉ y.2.supp) → A q = false ∧ A' q = false) :
    SimOut C ((injPre C ι).out (embed (injQ C ι) σ)) (embed ι σ) (0, A, A')
      (0, lay decU (dbl A), lay decV (dbl A')) := by
  intro c hc
  obtain ⟨L1, Z1, Z2⟩ := lift_suffixO C.nodup C.basis C.had C.ph C.dg c hc (lift4_lay C A A')
    C.prog [] (Set.range ι) rfl hS fun q _ hq => ⟨hz q hq,
      by funext i; simp [pU, lay, dbl, (hz q hq).1]; rfl,
      by funext i; simp [pV, lay, dbl, (hz q hq).2]; rfl⟩
  rw [Pre.trace_out]
  exact trace_injPre hι σ _ _ L1 Z1 Z2

variable [Fintype I] [DecidableEq I]

variable (C) in
/-- **`FT(C)` with injected inputs and decoded outputs**: an encoder on the block of every input
qubit `ι r`, then `FT(C)`, then the decoders of the outputs `o i`. -/
noncomputable def ift (ι : R → C.Q) (o : I → C.Q) : STower.Circuit Out :=
  preCat (dft C o) (injPre C ι)

variable (C) in
/-- **The faults of `FT(C)` with decoded outputs, after the injection**: the errors of the encoders
sit on the first location of their qubit. -/
noncomputable def injF3 (ι : R → C.Q) (o : I → C.Q) (wl : R → C.L) (F : (ift C ι o).L → Fault) :
    (dft C o).L → Fault :=
  Sum.elim (injF2 C ι wl (Sum.elim (F ∘ Sum.inl) fun s => F (Sum.inr (Sum.inl s))))
    fun s => F (Sum.inr (Sum.inr s))

/-- **One level of the simulation with injected inputs and decoded outputs.** The input `σ` is not
encoded: it enters on one qubit for each input qubit of `C`. For Pauli faults `F` confined to `Φ`
there are faults `G` of `C`, zero at the locations that are good for `phiS C wl Φ`, and a Pauli
error `e` of the outputs, such that the corrected outputs on the records that decode to `s` are the
outputs of `C` on the input `σ` with the faults `G` on the record `s`, with the error `e`. -/
theorem level_out_inj {ι : R → C.Q} (hι : Function.Injective ι)
    (hS : PrepFirstS (Set.range ι) C.prog) {wl : R → C.L}
    (hwl : ∀ r, FirstOn (ι r) (wl r) C.prog) (hh : ∀ r, C.had (wl r) = false)
    (hp : ∀ r, C.ph (wl r) = false) {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ)
    {o : I → C.Q} (ho : Function.Injective o) (hO : ∀ i, ∃ y ∈ C.prog, o i ∈ y.2.supp)
    {Φ : Finset ((R × Fin 18) ⊕ (sft C).L)} {F : (ift C ι o).L → Fault}
    (hF : ∀ s, s ∉ Φ → Sum.elim (F ∘ Sum.inl) (fun s => F (Sum.inr (Sum.inl s))) s = 0) :
    ∃ e : (C.Q → Bool) × (C.Q → Bool),
      (∀ i, CleanOut C o (phiS C wl Φ) (injF3 C ι o wl F) i →
        e.1 (o i) = false ∧ e.2 (o i) = false) ∧
      ∀ A A' : C.Q → Bool, (∀ q, (∀ i, o i ≠ q) → A q = false ∧ A' q = false) → ∀ s,
        ∑ r : (ift C ι o).L → Bool, (if decS C (r ∘ Sum.inr ∘ Sum.inl) = s then
          F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C (r ∘ Sum.inr ∘ Sum.inl)) ((0, A,
            A') : PV C.Q)))
            else 0) * (ift C ι o).outValI (embed (injQ C ι) σ) F (outOp C A A') r =
          F2.sign ℂ (F2.ofBool (Circuit.errSign e ((0, A, A') : PV C.Q))) *
            C.outValI (embed ι σ) (CFrame.injG C ι wl Φ (Sum.elim (F ∘ Sum.inl)
              fun s => F (Sum.inr (Sum.inl s)))) (0, A, A') s := by
  obtain ⟨e, h2, h3⟩ := level_outI (simIn_inj hι hS σ)
    ((injPre C ι).isDensity_out (isDensity_embed (injQ_injective hι) hσ))
    (isDensity_embed hι hσ) ho hO (simOut_inj hι hS σ) (Φ := phiS C wl Φ)
    (F := injF3 C ι o wl F) (injF2_eq_zero hι hF)
  refine ⟨e, h2, fun A A' hA s => ?_⟩
  refine Eq.trans ?_ (h3 A A' hA s)
  refine sum_outValI_preCat (dft C o) (injPre C ι) (embed (injQ C ι) σ) _ F (injF3 C ι o wl F)
    (outOp C A A') (fun a => ?_) fun r => if decS C (r ∘ Sum.inl) = s then
      F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C (r ∘ Sum.inl)) ((0, A, A') : PV C.Q))) else 0
  have h4 := fun G => sback_postCat (sft C) (decPost (outB C o)) G (outOp C A A') a
  refine (congrArg (fun W => trace (embed (injQ C ι) σ *
    pmatO ((injPre C ι).back (F ∘ Sum.inl) W))) (h4 (F ∘ Sum.inr))).trans (Eq.trans ?_
      (congrArg (fun W => trace ((injPre C ι).out (embed (injQ C ι) σ) * pmatO W))
        (h4 (injF3 C ι o wl F))).symm)
  exact trace_injF2 hι hwl hh hp _ (Sum.elim (F ∘ Sum.inl) fun s => F (Sum.inr (Sum.inl s))) _ _

end Inject

end STower
