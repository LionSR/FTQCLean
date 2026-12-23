/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalWeylBudget
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CompiledInstrument

/-!
# Addressed data waits in the compiled recovery output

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
