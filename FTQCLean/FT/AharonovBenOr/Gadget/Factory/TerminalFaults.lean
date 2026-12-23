/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WeylBudget

/-!
# Terminal waits and fresh Fourier faults

Waits on the data at the end of the compiled recovery, and one fault in a fresh forward or inverse
Fourier layer.
-/

/-!
## Addressed data waits in the compiled recovery output

A terminal replacement on a physical data port must act on the same
coordinate after slicing the two retained banks. This identification
does not move a fault through earlier recovery gates or through an
already measured classical record.
-/

namespace FTQCLean.AharonovBenOr.FactoryTerminalPhysicalWait

open Matrix
open scoped Matrix
open FactorySingleTargetBudget FactoryTerminalWeylBudget FactoryTargetPair
open FactoryInitialization CompiledRecoveryAttachment FactoryCompiledRecovery
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Env" => OtherPorts I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Dit" => ZMod p

/-- Address of the data wire in the actual compiled output layout. -/
def dataAddress (i : I) : PrivateReports.Site I p :=
  (i, .inr 0)

/-- The replacement is legal at the declared addressed idle: its
support is the actual location footprint, not a new abstract port. -/
theorem physicalWait_supported (i : I) (K : Matrix Dit Dit ℂ) :
    ManyBody.placeAt (dataAddress (p := p) i) K ∈
      ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => Dit)
        (waitGate (dataAddress (p := p) i)).ports :=
  ManyBody.placeAt_mem_supportedOperators _ _

/-- A change of one data coordinate does not change any other
physical output port, including either reserve or report. -/
theorem outputSplit_updateData (i : I) (a : Dit) (x : W) (u : Env) :
    Function.update (outputSplit.symm (x, u)) (dataAddress (p := p) i) a =
      outputSplit.symm (Function.update x i a, u) := by
  funext ⟨j, port⟩
  by_cases hp : port = .inr 0
  · subst port
    by_cases hj : j = i
    · subst j
      simp [dataAddress, outputSplit]
    · simp [dataAddress, outputSplit, hj]
  · have hne : (j, port) ≠ dataAddress (p := p) i := by
      intro h
      exact hp (congrArg Prod.snd h)
    simp [Function.update_of_ne hne, outputSplit, hp]

/-- The final addressed wait, at each fixed bank pair, is precisely
a one-coordinate data operator, not merely a support upper bound.
The reference and the preceding bank are arbitrary coherent indices. -/
theorem bankKet_outputAction_placeAt
    (v : (R × Env) × Out → ℂ) (u : Env × Env) (i : I) (K : Matrix Dit Dit ℂ) :
    bankKet (RecoveryLaneFault.outputAction
      (ManyBody.placeAt (dataAddress (p := p) i) K) v) u =
        wordAction (ManyBody.placeAt i K) (bankKet v u) := by
  funext ⟨r, x⟩
  change ((ManyBody.placeAt (dataAddress (p := p) i) K).mulVec
    (fun z => v ((r, u.1), z))) (outputSplit.symm (x, u.2)) =
      ((ManyBody.placeAt i K).mulVec
        (fun z => v ((r, u.1), outputSplit.symm (z, u.2)))) x
  rw [ManyBody.placeAt_mulVec_apply, ManyBody.placeAt_mulVec_apply]
  change (∑ a : Dit, K (x i) a *
    v ((r, u.1), Function.update (outputSplit.symm (x, u.2))
      (dataAddress (p := p) i) a)) = _
  simp only [outputSplit_updateData]

/-- Selecting both previously recorded banks before the wait gives
exactly the same amplitudes as selecting them afterward. In particular
the physical wait cannot change a previously recorded symbol. -/
theorem selectBoth_addressedWait (v : (R × Env) × Out → ℂ)
    (tag : JointExtractionFault.Raw I p × JointExtractionFault.Raw I p)
    (i : I) (K : Matrix Dit Dit ℂ) :
    selectBoth p tag.1 tag.2 (RecoveryLaneFault.outputAction
      (ManyBody.placeAt (dataAddress (p := p) i) K) v) =
        RecoveryLaneFault.outputAction (ManyBody.placeAt (dataAddress (p := p) i) K)
          (selectBoth p tag.1 tag.2 v) := by
  classical
  have h (u : Env × Env) :
      bankKet (selectBoth p tag.1 tag.2 v) u =
        if FactoryCompiledInstrument.bankReport p u = tag then bankKet v u else 0 := by
    funext ⟨r, x⟩
    unfold bankKet
    rw [FactoryCompiledInstrument.selectBoth_dataSlice]
    split <;> rfl
  have h' (u : Env × Env) :
      bankKet (selectBoth p tag.1 tag.2 (RecoveryLaneFault.outputAction
        (ManyBody.placeAt (dataAddress (p := p) i) K) v)) u =
        if FactoryCompiledInstrument.bankReport p u = tag then
          bankKet (RecoveryLaneFault.outputAction
            (ManyBody.placeAt (dataAddress (p := p) i) K) v) u else 0 := by
    funext ⟨r, x⟩
    unfold bankKet
    rw [FactoryCompiledInstrument.selectBoth_dataSlice]
    split <;> rfl
  funext ⟨⟨r, u₁⟩, y⟩
  obtain ⟨⟨x, u₂⟩, rfl⟩ := outputSplit.symm.surjective y
  change bankKet _ (u₁, u₂) (r, x) = bankKet _ (u₁, u₂) (r, x)
  rw [h', bankKet_outputAction_placeAt, bankKet_outputAction_placeAt, h]
  split_ifs with htag
  · rfl
  · rw [map_zero]

open FactoryOutputRecovery

/-- Unlike a zero-state preparation certificate, decoding a logical
superposition requires all translated polynomial label kets. -/
theorem decodeLabel_polynomialJointKet (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I)
    (ψ : R × Dit → ℂ) (r : R) :
    decodeLabel p α h₀ d *ᵥ (fun x => polynomialJointKet α h₀ d ψ (r, x)) =
      fun a => ψ (r, a) := by
  classical
  funext a
  let G := (zeroLabelCode α h₀ d).toAddSubgroup
  have hinner (b : Dit) :
      (∑ x : W, star (polynomialLabelKet α h₀ d a x) *
        polynomialLabelKet α h₀ d b x) = if b = a then 1 else 0 := by
    by_cases h : b = a
    · subst b
      let e : W ≃ W := Equiv.subRight (fun _ : I => a)
      change (∑ x : W, star (syndromeTarget G (e x)) * syndromeTarget G (e x)) = _
      rw [Equiv.sum_comp e (fun x => star (syndromeTarget G x) * syndromeTarget G x),
        syndromeTarget_normalized, ite_eq_left (show a = a from rfl)]
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hb : x - (fun _ => b) ∈ G
      · have hx : x - (fun _ => a) ∉ G := by
          intro hh
          obtain ⟨f, hf⟩ := (mem_polynomialLabelFiber_iff α h₀ d b x).mp hb
          obtain ⟨g, hg⟩ := (mem_polynomialLabelFiber_iff α h₀ d a x).mp hh
          have he := Polynomial.eq_of_natDegree_lt_card_of_eval_eq f.poly g.poly ha
            (fun i => (hf i).trans (hg i).symm)
            (max_lt (f.natDegree_le.trans_lt hd) (g.natDegree_le.trans_lt hd))
          apply h
          exact f.eval_zero.symm.trans ((congrArg (fun P => P.eval 0) he).trans g.eval_zero)
        have hz : polynomialLabelKet α h₀ d a x = 0 := ite_eq_right hx
        rw [hz, star_zero, zero_mul]
      · have hz : polynomialLabelKet α h₀ d b x = 0 := ite_eq_right hb
        rw [hz, mul_zero]
  change (∑ x : W, star (polynomialLabelKet α h₀ d a x) *
    ∑ b : Dit, ψ (r, b) * polynomialLabelKet α h₀ d b x) = ψ (r, a)
  calc
    _ = ∑ b : Dit, ψ (r, b) * ∑ x : W, star (polynomialLabelKet α h₀ d a x) *
        polynomialLabelKet α h₀ d b x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by simp only [hinner, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

section ReferenceInstrument

variable {L E F : Type} [Fintype R] [Fintype L] [DecidableEq L]

/-- The extension of a reference operator that is the identity on
the full logical space, not just on one logical basis state. -/
noncomputable def referenceTensor (A : Matrix R R ℂ) :
    Matrix (R × L) (R × L) ℂ :=
  Matrix.of fun y x => if y.2 = x.2 then A y.1 x.1 else 0

theorem referenceTensor_mulVec (A : Matrix R R ℂ) (ψ : R × L → ℂ) :
    referenceTensor A *ᵥ ψ = fun y => ∑ r : R, A y.1 r * ψ (r, y.2) := by
  funext y
  change (∑ x : R × L, (if y.2 = x.2 then A y.1 x.1 else 0) * ψ x) = _
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A branch-dependent reference operation extends to any density
matrix, including off-diagonal blocks between different logical labels. -/
theorem referenceTensor_conjugation_entry (A : Matrix R R ℂ)
    (ρ : Matrix (R × L) (R × L) ℂ) (r s : R) (a b : L) :
    (referenceTensor (L := L) A * ρ * (referenceTensor (L := L) A)ᴴ) (r, a) (s, b) =
      (A * (Matrix.of fun u v => ρ (u, a) (v, b)) * Aᴴ) r s := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, referenceTensor, Matrix.of_apply]
  rw [Fintype.sum_prod_type (f := fun xy : R × L =>
    (∑ j : R × L, (if a = j.2 then A r j.1 else 0) * ρ j xy) *
      star (if b = xy.2 then A s xy.1 else 0))]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable [Fintype E] [DecidableEq F]

/-- Coarsening a report sums different Kraus outcomes at the density
level. Operators are never summed over distinct fine outcomes. -/
noncomputable def reportedReference (B : E → Matrix R R ℂ)
    (report : E → F) (f : F) : KrausFamily (R × L) (R × L) :=
  ⟨E, fun e => if report e = f then referenceTensor (L := L) (B e) else 0⟩

/-- Each logical block sees the same unnormalized reference instrument.
This holds for off-diagonal blocks as well as probabilities. -/
theorem reportedReference_map_block (B : E → Matrix R R ℂ)
    (report : E → F) (f : F) (ρ : Matrix (R × L) (R × L) ℂ)
    (r s : R) (a b : L) :
    (reportedReference B report f).map ρ (r, a) (s, b) =
      ∑ e : E, if report e = f then
        (B e * (Matrix.of fun u v => ρ (u, a) (v, b)) * (B e)ᴴ) r s else 0 := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  change (((if report e = f then referenceTensor (L := L) (B e) else 0) * ρ) *
      (if report e = f then referenceTensor (L := L) (B e) else 0)ᴴ) (r, a) (s, b) = _
  by_cases he : report e = f
  · simp only [ite_eq_left he]
    exact referenceTensor_conjugation_entry _ _ _ _ _ _
  · simp [he]

/-- Off-diagonal logical entries can be read as the trace of a
reference block against the classical outcome's effect. In
particular, a selected outcome need not leave the normalized
logical marginal unchanged on an entangled input. -/
theorem reportedReference_logicalEntry (B : E → Matrix R R ℂ)
    (report : E → F) (f : F) (ρ : Matrix (R × L) (R × L) ℂ) (a b : L) :
    (∑ r : R, (reportedReference B report f).map ρ (r, a) (r, b)) =
      ((⟨E, fun e => if report e = f then B e else 0⟩ : KrausFamily R R).effect *
        (Matrix.of fun u v => ρ (u, a) (v, b))).trace := by
  let S : KrausFamily R R := ⟨E, fun e => if report e = f then B e else 0⟩
  let X : Matrix R R ℂ := Matrix.of fun u v => ρ (u, a) (v, b)
  change _ = (S.effect * X).trace
  rw [← S.trace_map_eq_trace_effect_mul X]
  simp only [reportedReference_map_block, Matrix.trace, Matrix.diag_apply, KrausFamily.map_apply,
    Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro e _
  change (if report e = f then (B e * X * (B e)ᴴ) r r else 0) =
    (((if report e = f then B e else 0) * X) *
      (if report e = f then B e else 0)ᴴ) r r
  split_ifs <;> simp

/-- The logical marginal is unchanged whenever the *summed* reference
instrument is trace preserving. This statement does not normalize any
one selected branch or replace its conditional state by the prior. -/
theorem unobservedReference_logicalEntry [DecidableEq R] (B : E → Matrix R R ℂ)
    (h : (⟨E, B⟩ : KrausFamily R R).IsTP)
    (ρ : Matrix (R × L) (R × L) ℂ) (a b : L) :
    (∑ r : R, (reportedReference B (fun _ => ()) ()).map ρ (r, a) (r, b)) =
      ∑ r : R, ρ (r, a) (r, b) := by
  rw [reportedReference_logicalEntry]
  have he : (⟨E, B⟩ : KrausFamily R R).effect = 1 :=
    KrausFamily.isTP_iff_effect_eq_one.mp h
  simp only [ite_true, he, Matrix.one_mul, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]

/-- A family of actual decoded fine branches determines a unique
operator per branch through its basis columns. This includes the
zero operators left by impossible fine records. -/
noncomputable def reportedColumns [DecidableEq R]
    (applyBranch : E → (R × L → ℂ) → (R × L → ℂ))
    (report : E → F) (f : F) : KrausFamily (R × L) (R × L) :=
  ⟨E, fun e => if report e = f then Matrix.of
    (fun y x => applyBranch e (fun z => if z = x then 1 else 0) y) else 0⟩

theorem reportedColumns_eq_reference [DecidableEq R]
    (applyBranch : E → (R × L → ℂ) → (R × L → ℂ))
    (B : E → Matrix R R ℂ)
    (h : ∀ e ψ, applyBranch e ψ = referenceTensor (B e) *ᵥ ψ)
    (report : E → F) (f : F) :
    reportedColumns applyBranch report f = reportedReference B report f := by
  have hcol (e : E) : (Matrix.of fun y x =>
      applyBranch e (fun z => if z = x then 1 else 0) y) = referenceTensor (B e) := by
    ext y x
    rw [Matrix.of_apply, h e]
    change (∑ z : R × L, referenceTensor (B e) y z * (if z = x then 1 else 0)) = _
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold reportedColumns reportedReference
  simp only [hcol]

end ReferenceInstrument

section NativeInstrument

variable [Fintype R]

/-- Decode a data slice without acting on the reference. -/
noncomputable def decodeOnData (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (v : R × W → ℂ) : R × Dit → ℂ :=
  fun y => (decodeLabel p α h₀ d *ᵥ (fun x => v (y.1, x))) y.2

private theorem decodeOnData_reference (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I)
    (A : Matrix R R ℂ) (ψ : R × Dit → ℂ) :
    decodeOnData α h₀ d (polynomialJointKet α h₀ d (referenceAction A ψ)) =
      referenceTensor A *ᵥ ψ := by
  rw [referenceTensor_mulVec]
  funext y
  exact congrFun (decodeLabel_polynomialJointKet α ha h₀ hd (referenceAction A ψ) y.1) y.2

/-- Keep the physical bank slice and ideal tail as a separate map. -/
noncomputable def addressedDataRecovery (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (rX rZ : W) (u : Env × Env)
    (l : I) (M : Matrix Dit Dit ℂ) (v : (R × Env) × Out → ℂ) : R × W → ℂ :=
  idealPhaseBranch (polynomialFourierWeights p α ha h₀) (reedSolomon α (2 * d + 1)) rZ
    (idealDitBranch (reedSolomon α (d + 1)) rX
      (bankKet (RecoveryLaneFault.outputAction
        (ManyBody.placeAt (dataAddress (p := p) l) M) v) u))

omit [Fintype R] in
theorem addressedDataRecovery_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (rX rZ : W) (u : Env × Env)
    (l : I) (M : Matrix Dit Dit ℂ) (v : (R × Env) × Out → ℂ) :
    addressedDataRecovery α ha h₀ d rX rZ u l M v =
      idealPhaseBranch (polynomialFourierWeights p α ha h₀) (reedSolomon α (2 * d + 1)) rZ
        (idealDitBranch (reedSolomon α (d + 1)) rX
          (wordAction (ManyBody.placeAt l M) (bankKet v u))) := by
  unfold addressedDataRecovery
  rw [bankKet_outputAction_placeAt]

variable [DecidableEq R]

/-- The fine amplitude after actual output-port noise, fresh ideal
correction, and the label adjoint. The two old output banks are
retained as parameters rather than contracted within the amplitude. -/
noncomputable def decodedWaitBranch (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k l : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ rX rZ : W) (u : Env × Env) (M : Matrix Dit Dit ℂ)
    (ψ : R × Dit → ℂ) : R × Dit → ℂ :=
  decodeOnData α h₀ d (addressedDataRecovery α ha h₀ d rX rZ u l M
    (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ ψ (i₁, i₂)))

/-- Exact decoded action of every physical noise column on the output
data site. Entanglement with the live reference is allowed. -/
theorem decodedWaitBranch_referenceOnly (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k l : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ rX rZ : W) (u : Env × Env) (M : Matrix Dit Dit ℂ) :
    ∃ A : Matrix R R ℂ, ∀ ψ : R × Dit → ℂ,
      decodedWaitBranch sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k l hjk
        i₁ i₂ bX bZ rX rZ u M ψ = referenceTensor A *ᵥ ψ := by
  let N : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => Dit) l M
  have hN : N ∈ ManyBody.supportedOperators (fun _ : I => Dit) {l} :=
    ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) l M
  obtain ⟨A, hA⟩ := native_terminal_referenceOnly (R := R) sX sZ α ha h₀ hm hd
    e₁ e₂ l₁ l₂ K j k l hjk i₁ i₂ bX bZ rX rZ u N hN
  refine ⟨A, fun ψ => ?_⟩
  let v : (R × Env) × Out → ℂ := polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
    j k hjk bX bZ ψ (i₁, i₂)
  have hs : addressedDataRecovery α ha h₀ d rX rZ u l M v =
      polynomialJointKet α h₀ d (referenceAction A ψ) :=
    (addressedDataRecovery_eq α ha h₀ d rX rZ u l M v).trans (hA ψ)
  have hcard : d < Fintype.card I := by omega
  exact (congrArg (decodeOnData α h₀ d) hs).trans (decodeOnData_reference α ha h₀ hcard A ψ)

/-- After coarse-graining any finite collection of fine records of
this source and wait arrangement, the actual decoded Kraus map acts
by a single reference instrument on every logical block. This is an
unnormalized statement; it assumes neither independence of the
record labels nor trace preservation on a selected record. -/
theorem native_wait_reportedReference {E F : Type} [Fintype E] [DecidableEq F]
    (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k l : I) (hjk : j ≠ k)
    (source₁ : E → (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (source₂ : E → (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (reserveX reserveZ newX newZ : E → W) (bank : E → Env × Env) (M : E → Matrix Dit Dit ℂ)
    (report : E → F) :
    let applyBranch := fun e : E => decodedWaitBranch sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
      j k l hjk (source₁ e) (source₂ e) (reserveX e) (reserveZ e) (newX e) (newZ e) (bank e) (M e)
    ∃ B : E → Matrix R R ℂ, ∀ f : F,
      reportedColumns applyBranch report f = reportedReference B report f := by
  intro applyBranch
  have h (e : E) : ∃ A : Matrix R R ℂ, ∀ ψ : R × Dit → ℂ,
      applyBranch e ψ = referenceTensor A *ᵥ ψ :=
    decodedWaitBranch_referenceOnly (R := R) sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k l hjk
      (source₁ e) (source₂ e) (reserveX e) (reserveZ e) (newX e) (newZ e) (bank e) (M e)
  choose B hB using h
  exact ⟨B, fun f => reportedColumns_eq_reference applyBranch B hB report f⟩

end NativeInstrument

end FTQCLean.AharonovBenOr.FactoryTerminalPhysicalWait

section

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryFreshFourierFault

/-!
## An active inverse-Fourier replacement in the fresh recovery

A replacement is on one physical data coordinate, not on one stored
record. The post-layer equivalent acts on each already separated
syndrome branch. It can take that branch outside the code image, so
the bare label adjoint is not a trace-preserving continuation here.
-/

section

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations RecoveryLaneFault
open FactoryTerminalPhysicalWait
open FactoryTerminalWeylBudget (bankKet terminalMatrix terminalMatrix_span terminalAction
  wordAction_pauli polynomial_radii referenceAction)
open FactoryInitialization FactoryTargetPair FactorySingleTargetBudget
open CompiledRecoveryAttachment (dataWeyl_zero)

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Dit" => ZMod p
local notation "Env" => OtherPorts I p
local notation "Out" => JointExtractionFault.Output I p

/-- The post-layer residual applies the adjoint of the ideal inverse
factor first, then the actual replacement Kraus operator. -/
noncomputable def inverseResidual (c : Ditˣ) (F : Matrix Dit Dit ℂ) :
    Matrix Dit Dit ℂ :=
  F * (FourierDirection.inverse.factor c)ᴴ

/-- Replacing the ideal active factor by a local gate followed by an
operator `B` produces exactly the post-layer operator `B`. -/
theorem inverseResidual_comp_ideal (c : Ditˣ) (B : Matrix Dit Dit ℂ) :
    inverseResidual c (B * FourierDirection.inverse.factor c) = B := by
  let U := FourierDirection.inverse.factor c
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    (FourierDirection.factor_unitary .inverse c)
  change B * U * Uᴴ = B
  rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- Passing to the post-layer representation retains the very same
Kraus index type, without adding one alternative for each column. -/
noncomputable abbrev inverseResidualFamily (c : Ditˣ) (N : KrausFamily Dit Dit) :
    KrausFamily Dit Dit :=
  ⟨N.Index, fun n => inverseResidual c (N.op n)⟩

/-- A complete local replacement family remains complete in the
post-layer representation. The ideal adjoint does not change the
number or the correlation of the given alternatives. -/
theorem inverseResidualFamily_isTP (c : Ditˣ) {N : KrausFamily Dit Dit}
    (hN : N.IsTP) : (inverseResidualFamily c N).IsTP := by
  let U := FourierDirection.inverse.factor c
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    (FourierDirection.factor_unitary .inverse c)
  rw [KrausFamily.isTP_iff_effect_eq_one] at hN ⊢
  change (∑ e : N.Index, (N.op e * Uᴴ)ᴴ * (N.op e * Uᴴ)) = 1
  calc
    _ = U * N.effect * Uᴴ := by
      simp only [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [hN, Matrix.mul_one, hu]

/-- On the compiled output layout the post-layer factor is placed on
the actual data port, with every other port and the reference untouched. -/
theorem inverseReplacement_outputAction (c : I → Ditˣ) (i : I)
    (F : Matrix Dit Dit ℂ) (v : R × Out → ℂ) :
    onData (fourierReplacement .inverse c i F) v =
      outputAction (ManyBody.placeAt (dataAddress (p := p) i) (inverseResidual (c i) F))
        (onData (weightedFourierCircuit p c).adjoint.op v) := by
  rw [fourierReplacement_post, fourierLayer_inverse, onData_mul, onData_placeAt]
  rfl

/-- Selecting the true raw syndrome before or after this active gate
does not change that gate's residual or identify distinct outcomes. -/
theorem inverseReplacement_selectRaw (c : I → Ditˣ) (i : I)
    (F : Matrix Dit Dit ℂ) (raw : Raw I p) (v : R × Out → ℂ) :
    selectRaw raw (onData (fourierReplacement .inverse c i F) v) =
      outputAction (ManyBody.placeAt (dataAddress (p := p) i) (inverseResidual (c i) F))
        (onData (weightedFourierCircuit p c).adjoint.op (selectRaw raw v)) := by
  rw [selectRaw_onData, inverseReplacement_outputAction]

/-- Only the inverse Fourier layer contains a replacement. The
first Fourier layer, syndrome extraction and its feedback are ideal. -/
noncomputable def inverseReplacementPhaseBranch (c : I → Ditˣ)
    (D : LinearCode Dit I) (r : W) (i : I) (F : Matrix Dit Dit ℂ)
    (v : R × W → ℂ) : R × W → ℂ :=
  wordAction (fourierReplacement .inverse c i F)
    (idealDitBranch D r (wordAction (weightedFourierCircuit p c).op v))

/-- This identity holds on arbitrary branch inputs, including zero
amplitudes and coherent references. It never uses a code-space promise. -/
theorem inverseReplacementPhaseBranch_eq (c : I → Ditˣ)
    (D : LinearCode Dit I) (r : W) (i : I) (F : Matrix Dit Dit ℂ)
    (v : R × W → ℂ) :
    inverseReplacementPhaseBranch c D r i F v =
      wordAction (ManyBody.placeAt i (inverseResidual (c i) F))
        (idealPhaseBranch c D r v) := by
  rw [inverseReplacementPhaseBranch, fourierReplacement_post, fourierLayer_inverse,
    wordAction_mul]
  rfl

/-- Replace a gate in the inverse layer of the fresh ideal correction
used at the native endpoint, after the physical wait at `l`. Both old
banks and both fresh syndrome words remain fixed. -/
noncomputable def inverseReplacementRecovery (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (rX rZ : W) (u : Env × Env) (l i : I)
    (M F : Matrix Dit Dit ℂ) (v : (R × Env) × Out → ℂ) : R × W → ℂ :=
  inverseReplacementPhaseBranch (polynomialFourierWeights p α ha h₀)
    (reedSolomon α (2 * d + 1)) rZ i F
    (idealDitBranch (reedSolomon α (d + 1)) rX
      (bankKet (outputAction (ManyBody.placeAt (dataAddress (p := p) l) M) v) u))

/-- Locality holds after selecting all four actual retained banks.
No projection back to code space or new averaging is performed. -/
theorem inverseReplacementRecovery_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (rX rZ : W) (u : Env × Env) (l i : I)
    (M F : Matrix Dit Dit ℂ) (v : (R × Env) × Out → ℂ) :
    inverseReplacementRecovery α ha h₀ d rX rZ u l i M F v =
      wordAction (ManyBody.placeAt i
        (inverseResidual (polynomialFourierWeights p α ha h₀ i) F))
        (addressedDataRecovery α ha h₀ d rX rZ u l M v) :=
  inverseReplacementPhaseBranch_eq _ _ _ _ _ _

section Polynomial

/-- Replace only the named active forward factor of the phase half.
The native ideal inverse layer and the fixed raw-word feedback are kept. -/
noncomputable def forwardReplacementPhaseBranch (c : I → Ditˣ)
    (D : LinearCode Dit I) (r : W) (i : I) (F : Matrix Dit Dit ℂ)
    (v : R × W → ℂ) : R × W → ℂ :=
  wordAction (weightedFourierCircuit p c).adjoint.op
    (idealDitBranch D r (wordAction (fourierReplacement .forward c i F) v))

/-- The fault is before the ideal forward layer in this representation.
Using the inverse-gate formula at this boundary would reverse the order. -/
theorem forwardReplacementPhaseBranch_eq (c : I → Ditˣ) (D : LinearCode Dit I)
    (r : W) (i : I) (F : Matrix Dit Dit ℂ) (v : R × W → ℂ) :
    forwardReplacementPhaseBranch c D r i F v =
      idealPhaseBranch c D r (wordAction
        (ManyBody.placeAt i ((FourierDirection.forward.factor (c i))ᴴ * F)) v) := by
  rw [forwardReplacementPhaseBranch, fourierReplacement_pre, fourierLayer_forward,
    wordAction_mul]
  rfl

/-- Two phase insertions at the *same* site still fit a one-phase
radius; distinct sites consume a joint budget of up to two phases. -/
theorem forward_phaseBudget {d : ℕ} (hd : 2 ≤ d) (i l : I) (z : Dit)
    (h : i = l ∨ 4 ≤ d) (s : Dit) :
    2 * hammingNorm (Pi.single i s + Pi.single l z : W) ≤ d := by
  rcases h with rfl | h
  · have hh : (Pi.single i s + Pi.single i z : W) = Pi.single i (s + z) :=
      (Pi.single_add (f := fun _ : I => Dit) i s z).symm
    rw [hh]
    have hz := FactoryTerminalWeylBudget.phaseLabel_weight i (s + z)
    omega
  · have hz := FactoryTerminalWeylBudget.ditLabel_weight l i s z
    change hammingNorm (Pi.single i s + Pi.single l z : W) ≤ 2 at hz
    omega

/-- Every single-site Weyl is removed by a *separate* clean correction
pair. Its scalar preserves the phase and the two new raw coefficients. -/
theorem oneSiteWeyl_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (rX rZ : W) (i : I) (a z h : Dit) (ψ : R × Dit → ℂ) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    let enc := polynomialJointKet α h₀ d ψ
    let q : W := Pi.single i z
    idealPhaseBranch c D rZ (idealDitBranch C rX (wordAction (terminalMatrix i a z h) enc)) =
      (QuditPauli.phaseChar p h * syndromeTarget C.toAddSubgroup (rX - Pi.single i a) *
        syndromeTarget D.toAddSubgroup (rZ - weightedFourierPhaseShift p c q)) • enc := by
  intro C D c enc q
  have hC : ∀ y, enc y ≠ 0 → y.2 ∈ C := polynomialJointKet_support α h₀ d ψ
  have hD : ∀ y, wordAction (weightedFourierCircuit p c).op enc y ≠ 0 →
      y.2 ∈ D := by
    simpa only [enc, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  obtain ⟨he, hz⟩ := polynomial_radii α ha hm hd i i a 0 z
  rw [show FactoryTerminalWeylBudget.ditLabel i i a 0 = (Pi.single i a : W) by
    simp [FactoryTerminalWeylBudget.ditLabel]] at he
  rw [terminalMatrix, wordAction_pauli]
  change idealPhaseBranch c D rZ
    (idealDitBranch C rX (QuditPauli.phaseChar p h • dataWeyl (Pi.single i a) q enc)) = _
  rw [map_smul, map_smul, idealDitBranch_dataWeyl C rX _ q _ hC he, map_smul,
    idealPhaseBranch_dataWeyl c D rZ 0 q _ hD hz, dataWeyl_zero]
  have hzero : forwardPhase c (0 : W) = 0 := by
    funext j
    simp [forwardPhase]
  simp only [hzero, zero_dotProduct, AddChar.map_zero_eq_one, one_mul, smul_smul, mul_assoc]

/-- A coherent one-site residual is corrected without choosing a
different scalar for each logical state. The logical input may be
entangled with the reference throughout both recovery pairs. -/
theorem oneSiteResidual_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (rX rZ : W) (i : I) (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : I => Dit) {i}) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ γ : ℂ, ∀ ψ : R × Dit → ℂ,
      idealPhaseBranch c D rZ (idealDitBranch C rX
        (wordAction M (polynomialJointKet α h₀ d ψ))) =
      γ • polynomialJointKet α h₀ d ψ := by
  intro C D c
  obtain ⟨β, hβ⟩ := terminalMatrix_span i M hM
  let w (t : Dit × Dit × Dit) : ℂ :=
    QuditPauli.phaseChar p t.2.2 * syndromeTarget C.toAddSubgroup (rX - Pi.single i t.1) *
      syndromeTarget D.toAddSubgroup (rZ - weightedFourierPhaseShift p c (Pi.single i t.2.1))
  refine ⟨∑ t, β t * w t, fun ψ => ?_⟩
  let enc := polynomialJointKet α h₀ d ψ
  change idealPhaseBranch c D rZ (idealDitBranch C rX (terminalAction enc M)) = _
  rw [hβ, map_sum, map_sum, map_sum]
  simp only [map_smul]
  have h (t : Dit × Dit × Dit) :
      idealPhaseBranch c D rZ (idealDitBranch C rX
        (terminalAction enc (terminalMatrix i t.1 t.2.1 t.2.2))) = w t • enc :=
    oneSiteWeyl_recovered α ha h₀ hm hd rX rZ i t.1 t.2.1 t.2.2 ψ
  simp only [h, smul_smul, Finset.sum_smul]
  rfl

variable [Fintype R] [DecidableEq R]

/-- For the actual native prefix and physical wait, replacing one
active inverse-Fourier gate in the freshly appended pair leaves exactly
one addressed residual after the previously certified encoded branch.
The same reference matrix works for every replacement at this site. -/
theorem native_inverseReplacement_residual (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k l i : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ rX rZ : W) (u : Env × Env) (M : Matrix Dit Dit ℂ) :
    ∃ A : Matrix R R ℂ, ∀ (F : Matrix Dit Dit ℂ) (ψ : R × Dit → ℂ),
      inverseReplacementRecovery α ha h₀ d rX rZ u l i M F
        (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
          j k hjk bX bZ ψ (i₁, i₂)) =
      wordAction (ManyBody.placeAt i
        (inverseResidual (polynomialFourierWeights p α ha h₀ i) F))
        (polynomialJointKet α h₀ d (referenceAction A ψ)) := by
  let L : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => Dit) l M
  have hL : L ∈ ManyBody.supportedOperators (fun _ : I => Dit) {l} :=
    ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) l M
  obtain ⟨A, hA⟩ := FactoryTerminalWeylBudget.native_terminal_referenceOnly
    (R := R) sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k l hjk i₁ i₂ bX bZ rX rZ u L hL
  refine ⟨A, fun F ψ => ?_⟩
  rw [inverseReplacementRecovery_eq, addressedDataRecovery_eq]
  exact congrArg (wordAction (ManyBody.placeAt i
    (inverseResidual (polynomialFourierWeights p α ha h₀ i) F))) (hA ψ)

/-- A second clean correction pair can remove the one-site residual of
the replaced active inverse factor. All six existing readout components
are fixed; this theorem does not decode the faulty branch with a bare
label adjoint or claim that the second pair is itself fault tolerant. -/
theorem native_inverseReplacement_recovered (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k l i : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ rX rZ rX' rZ' : W) (u : Env × Env) (M F : Matrix Dit Dit ℂ) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∃ γ : ℂ, ∀ ψ : R × Dit → ℂ,
      idealPhaseBranch c D rZ' (idealDitBranch C rX'
        (inverseReplacementRecovery α ha h₀ d rX rZ u l i M F
          (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
            j k hjk bX bZ ψ (i₁, i₂)))) =
      γ • polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  obtain ⟨A, hA⟩ := native_inverseReplacement_residual sX sZ α ha h₀ hm hd
    e₁ e₂ l₁ l₂ K j k l i hjk i₁ i₂ bX bZ rX rZ u M
  let L : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => Dit) i (inverseResidual (c i) F)
  have hL : L ∈ ManyBody.supportedOperators (fun _ : I => Dit) {i} :=
    ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) i _
  obtain ⟨γ, hγ⟩ := oneSiteResidual_recovered (R := R) α ha h₀ hm hd rX' rZ' i L hL
  refine ⟨A, γ, fun ψ => ?_⟩
  rw [hA F ψ]
  exact hγ (referenceAction A ψ)

end Polynomial

end

/-! ## Joint phase headroom for an active forward-factor replacement -/

section

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations
open FactoryTerminalWeylBudget (terminalMatrix terminalMatrix_span terminalAction wordAction_pauli)

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Dit" => ZMod p

/-- After the dit half has removed shifts, an input may still carry an
older phase profile `z`. If every phase from the forward replacement
fits the same distance budget, the fresh phase half leaves a coherent
sum of shifts on just the faulty site. The fixed raw result determines
the scalar coefficients, not the logical state or reference. -/
theorem forwardResidual_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (r z : W) (i : I) (L : Matrix W W ℂ)
    (hL : L ∈ ManyBody.supportedOperators (fun _ : I => Dit) {i})
    (hbudget : ∀ s : Dit, 2 * hammingNorm (Pi.single i s + z) ≤ d) :
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ γ : Dit × Dit × Dit → ℂ, ∀ ψ : R × Dit → ℂ,
      let enc := polynomialJointKet α h₀ d ψ
      idealPhaseBranch c D r (wordAction L (dataWeyl 0 z enc)) =
        ∑ t : Dit × Dit × Dit, γ t • dataWeyl (Pi.single i t.1) 0 enc := by
  intro D c
  obtain ⟨β, hβ⟩ := terminalMatrix_span i L hL
  let f (s : Dit) := weightedFourierPhaseShift p c (Pi.single i s + z)
  let weight (t : Dit × Dit × Dit) : ℂ :=
    QuditPauli.phaseChar p t.2.2 *
      (QuditPauli.phaseChar p (forwardPhase c (Pi.single i t.1) ⬝ᵥ f t.2.1) *
        syndromeTarget D.toAddSubgroup (r - f t.2.1))
  refine ⟨fun t => β t * weight t, fun ψ => ?_⟩
  let enc := polynomialJointKet α h₀ d ψ
  have hD : ∀ y, wordAction (weightedFourierCircuit p c).op enc y ≠ 0 →
      y.2 ∈ D := by
    simpa only [enc, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  change idealPhaseBranch c D r (terminalAction (dataWeyl 0 z enc) L) = _
  rw [hβ, map_sum, map_sum]
  simp only [map_smul]
  have he (t : Dit × Dit × Dit) :
      idealPhaseBranch c D r (terminalAction (dataWeyl 0 z enc)
        (terminalMatrix i t.1 t.2.1 t.2.2)) =
      weight t • dataWeyl (Pi.single i t.1) 0 enc := by
    let a : W := Pi.single i t.1
    let b : W := Pi.single i t.2.1
    let phase : W := b + z
    have hs : 2 * hammingNorm phase ≤ d := hbudget t.2.1
    have hdist : ((2 * hammingNorm phase + 1 : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (D : Set W) :=
      CompiledRecoveryAttachment.radius_le_minDist p α ha (k := 2 * d + 1)
        (q := hammingNorm phase) (by omega) (by omega)
    change idealPhaseBranch c D r
      (wordAction (terminalMatrix i t.1 t.2.1 t.2.2) (dataWeyl 0 z enc)) = _
    rw [terminalMatrix, wordAction_pauli]
    change idealPhaseBranch c D r
      (QuditPauli.phaseChar p t.2.2 • dataWeyl a b (dataWeyl 0 z enc)) = _
    rw [dataWeyl_phase_dataWeyl, map_smul,
      idealPhaseBranch_dataWeyl c D r a phase enc hD hdist, smul_smul]
  simp only [he, smul_smul]
  rfl

/-- The actual active forward replacement obeys the preceding one-site
residual bound when the incoming phase and new site fit the radius. -/
theorem forwardReplacement_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (r z : W) (i : I) (F : Matrix Dit Dit ℂ)
    (hbudget : ∀ s : Dit, 2 * hammingNorm (Pi.single i s + z) ≤ d) :
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ γ : Dit × Dit × Dit → ℂ, ∀ ψ : R × Dit → ℂ,
      let enc := polynomialJointKet α h₀ d ψ
      forwardReplacementPhaseBranch c D r i F (dataWeyl 0 z enc) =
        ∑ t : Dit × Dit × Dit, γ t • dataWeyl (Pi.single i t.1) 0 enc := by
  intro D c
  let L : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => Dit) i
    ((FourierDirection.forward.factor (c i))ᴴ * F)
  have hL : L ∈ ManyBody.supportedOperators (fun _ : I => Dit) {i} :=
    ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) i _
  obtain ⟨γ, hγ⟩ := forwardResidual_recovered (R := R) α ha h₀ hm r z i L hL hbudget
  refine ⟨γ, fun ψ => ?_⟩
  exact (forwardReplacementPhaseBranch_eq c D r i F
    (dataWeyl 0 z (polynomialJointKet α h₀ d ψ))).trans (hγ ψ)

end

end FTQCLean.AharonovBenOr.FactoryFreshFourierFault

end
