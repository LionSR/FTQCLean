/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PreparationFault

/-!
# A nonzero accepted third-preparation back-action branch

An output displacement of weight one in the third preparation can
pass both tests. An exact branch then keeps the first resource
with the negative displacement, so the radius-one conclusion is
genuinely weaker than exact clean preparation.
-/

open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

theorem target_zero_ne {A : Type} [AddCommGroup A] [Finite A] (C : AddSubgroup A) :
    syndromeTarget C (0 : A) ≠ 0 := by
  rw [syndromeTarget, ite_eq_left C.zero_mem]
  unfold syndromeAmplitude
  have h : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos (α := C)
  exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 h).ne'

private theorem thirdFaultSlice_shift_at_center (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (u : Word I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    thirdFaultSlice p α ha h₀ d (shifted p C u) u 0 =
      syndromeTarget C 0 * syndromeTarget D 0 := by
  dsimp only
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let c := polynomialFourierWeights p α ha h₀
  have hU : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm
  have h : (fun x => shifted p C u x * syndromeTarget C (u - x)) =
      syndromeTarget C 0 • shifted p C u := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x - u ∈ C
    · have hux : u - x ∈ C := by
        rw [← neg_sub]
        exact C.neg_mem hx
      rw [syndromeTarget, ite_eq_left hux, show syndromeTarget C 0 = syndromeAmplitude C from
        ite_eq_left C.zero_mem, mul_comm]
    · rw [shifted_eq_zero_of_notMem p C u x hx, zero_mul, mul_zero]
  change ((weightedFourierCircuit p c).op *ᵥ
    (fun x => shifted p C u x * syndromeTarget C (u - x))) 0 = _
  rw [h, Matrix.mulVec_smul]
  change syndromeTarget C 0 * ((weightedFourierCircuit p c).op *ᵥ
    (fun x => syndromeTarget C (x - u))) 0 = _
  rw [Fourier_shift_apply, hU]
  simp [factoryClock, c, C, D]

/-- A translated third resource can give a nonzero all-accept
amplitude whose first word is outside the zero-label code. -/
theorem thirdShift_accepted_noncode (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u : Word I p) (hu : hammingNorm u ≤ 1) (hC : u ∉ zeroLabelCode α h₀ d) :
    ∃ o : TailOutput Unit I p, o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d ∧
      factoryWithThird p Unit α ha h₀ e (shifted p (zeroLabelCode α h₀ d).toAddSubgroup u) 0
        o () ≠ 0 := by
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let bank := fun _ : I => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) u
  let x : TailInput Unit I p :=
    ((((((), u), bank), -u), 0), PairedReplacement.packProbe p 0 0)
  let J := coherentImage (R := Unit) p (C : Set (Word I p)) (D : Set (Word I p))
  have hf : PairedReplacement.reject p (C : Set (Word I p)) (D : Set (Word I p))
      (PairedReplacement.packProbe p 0 0) = 0 := by
    apply (PairedReplacement.reject_pack p (C : Set (Word I p)) (D : Set (Word I p)) 0 0).mpr
    refine ⟨PairedProbe.zip (0 : Word I p) 0, ?_, by simp⟩
    exact ⟨C.zero_mem, D.zero_mem⟩
  have hflags : (fun _ : I => PairedReplacement.reject p C D x.2) = 0 := by
    funext i
    exact hf
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hkeep := FifthAcceptance.replaced_accept p (C : Set (Word I p))
    (D : Set (Word I p)) x hflags
  refine ⟨J x, ?_, ?_⟩
  · have hfirst := congrArg
      (fun a : PairedReplacement.Output (TailReference Unit I p) I p => a.1.1.1.2) hkeep
    change (J x).1.1.1.1.2 = -u at hfirst
    rw [hfirst]
    exact fun h => hC (by simpa only [neg_neg] using C.neg_mem h)
  · have h := factoryWithThird_on_image p α ha h₀ e hm (shifted p C.toAddSubgroup u)
        (Pi.single () 1) 0 x
    rw [Matrix.mulVec_single_one] at h
    change factoryWithThird p Unit α ha h₀ e (shifted p C.toAddSubgroup u) 0 (J x) () =
      (Pi.single () 1 : Unit → ℂ) () * thirdOutputCoefficient p α ha h₀ d
        (shifted p C.toAddSubgroup u) 0 x at h
    rw [h, Pi.single_eq_same, one_mul, thirdOutputCoefficient, ite_eq_left hflags, thirdTailKet]
    change (1 : ℂ) * firstAfterThird p C.toAddSubgroup u (-u) * syndromeTarget C.toAddSubgroup 0 *
      thirdFaultSlice p α ha h₀ d (shifted p C.toAddSubgroup u) u 0 *
      recordedFourth p (C : Set (Word I p)) (fun _ => 1) u bank *
      syndromeTarget C.toAddSubgroup 0 ≠ 0
    have hnear := PrivateRejectionFlags.reject_of_near p
      (C.toAddSubgroup : Set (Word I p)) u 0 C.toAddSubgroup.zero_mem
      (by rwa [hammingDist_zero_left])
    rw [firstAfterThird, ite_eq_left hnear, shifted, sub_self,
      thirdFaultSlice_shift_at_center p α ha h₀ hm, recordedFourth, ite_eq_left rfl]
    simp only [one_mul, mul_one, mul_ne_zero_iff]
    exact ⟨⟨⟨target_zero_ne C.toAddSubgroup, target_zero_ne C.toAddSubgroup⟩,
      target_zero_ne C.toAddSubgroup, target_zero_ne D.toAddSubgroup⟩,
      target_zero_ne C.toAddSubgroup⟩

/-- A supported dit displacement gives a physical replacement at
a native fill cut and propagates through its actual suffix. -/
theorem fill_displacement (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ g :: after)
    (u : Word I p) (hport : ∀ i ∉ g.ports, u i = 0) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      forwardMatrix (Equiv.addRight u) * g.addressed.op = Matrix.placeOn g.ports K ∧
      fourthReplacement p e before after g K =
        shifted p (zeroLabelCode α h₀ d).toAddSubgroup (FeedbackGate.schedulePerm after u) := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  obtain ⟨K, hK⟩ := afterLocation_as_replacement p g (forwardMatrix (Equiv.addRight u))
    (displacement_supported p g.ports u hport)
  refine ⟨K, hK, ?_⟩
  have hphys : fourthReplacement p e before after g K = faultedFourth p e before after g u := by
    simp only [fourthReplacement, faultedFourth, ← hK, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hphys, (fourth_sum_fault p α ha h₀ e before after g cut u hport).2]
  change forwardMatrix (Equiv.addRight (FeedbackGate.schedulePerm after u)) *ᵥ
    (fun y => FifthPreparation.preparationOp p α ha h₀ e y 0) = _
  rw [forwardMatrix_mulVec]
  funext x
  rw [FifthPreparation.preparationOp_zero, labelZero_eq, shifted,
    Equiv.addRight_symm_apply, sub_eq_add_neg]

/-- At a last native fill SUM, a displacement supported on its
ports is an allowed local replacement and reaches the block boundary
without further propagation. -/
theorem lastFill_displacement (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (before : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ [g])
    (u : Word I p) (hport : ∀ i ∉ g.ports, u i = 0) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      forwardMatrix (Equiv.addRight u) * g.addressed.op = Matrix.placeOn g.ports K ∧
      fourthReplacement p e before [] g K =
        shifted p (zeroLabelCode α h₀ d).toAddSubgroup u :=
  fill_displacement p α ha h₀ e before [] g cut u hport

/-- Realize the nonclean accepted branch by one local replacement
at a last physical SUM of third-block preparation. -/
theorem thirdLastSUM_accepted_noncode (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (before : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ [g])
    (u : Word I p) (hu : hammingNorm u ≤ 1) (hC : u ∉ zeroLabelCode α h₀ d)
    (hport : ∀ i ∉ g.ports, u i = 0) :
    let loc : NativePreparationLocation p α ha h₀ e := .fill before [] g cut
    ∃ K : Matrix (loc.Local p) (loc.Local p) ℂ, ∃ o : TailOutput Unit I p,
      o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d ∧
      preparationFaultBranch p Unit α ha h₀ e loc .third 0 K o () ≠ 0 := by
  dsimp only
  obtain ⟨K, _, hβ⟩ := lastFill_displacement p α ha h₀ e before g cut u hport
  refine ⟨K, ?_⟩
  change ∃ o : TailOutput Unit I p, o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d ∧
    factoryWithThird p Unit α ha h₀ e (fourthReplacement p e before [] g K) 0 o () ≠ 0
  rw [hβ]
  exact thirdShift_accepted_noncode p α ha h₀ e hm u hu hC

/-- A positive-degree native preparation has a last actual SUM. -/
theorem nativeFill_lastSUM_of_lt (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 0 < d)
    (hm : d < Fintype.card I) :
    ∃ (before : List (FeedbackGate I p)) (g : FeedbackGate I p) (c t : I) (hct : c ≠ t),
      ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ [g] ∧
        g = .sum c t hct := by
  classical
  let C := zeroLabelCode α h₀ d
  let gs := ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)
  have hαC : α ∈ C := (mem_zeroLabelCode α h₀).mpr
    ⟨Polynomial.X, by simpa using Nat.succ_le_of_lt hd, by simp, by simp⟩
  have hout : ∃ i, i ∉ Set.range e := by
    by_contra hn
    push Not at hn
    have hcard := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective, hn⟩)
    rw [Fintype.card_fin] at hcard
    omega
  have hne : gs ≠ [] := by
    intro hnil
    let x : Word I p := fun i => if i ∈ Set.range e then α i else 0
    have hx (i : I) (hi : i ∉ Set.range e) : x i = 0 := ite_eq_right hi
    have hs : ZeroLabelEncoder.readSeeds e x = ZeroLabelEncoder.readSeeds e α := by
      funext j
      exact ite_eq_left (show e j ∈ Set.range e from ⟨j, rfl⟩)
    have he := ZeroLabelEncoder.schedule_on_seeds α ha h₀ e x hx
    change FeedbackGate.schedulePerm gs x = _ at he
    rw [hnil, hs, ZeroLabelEncoder.encode_readSeeds α ha h₀ e hαC] at he
    obtain ⟨i, hi⟩ := hout
    exact h₀ i ((congrFun he i).symm.trans (hx i hi))
  let g := gs.getLast hne
  let before := gs.dropLast
  have hcut : gs = before ++ [g] := (List.dropLast_concat_getLast hne).symm
  have hg : g ∈ gs := List.getLast_mem hne
  obtain ⟨c, t, hct, hgate⟩ := ZeroLabelEncoder.schedule_mem_sum e _ hg
  exact ⟨before, g, c, t, hct, hcut, hgate⟩

/-- A positive-degree native preparation has a last actual SUM. -/
theorem nativeFill_lastSUM (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 0 < d)
    (hm : Fintype.card I = 3 * d + 1) :
    ∃ (before : List (FeedbackGate I p)) (g : FeedbackGate I p) (c t : I) (hct : c ≠ t),
      ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ [g] ∧
        g = .sum c t hct :=
  nativeFill_lastSUM_of_lt p α ha h₀ e hd (by omega)

/-- With at least one seed, there actually is a native preparation
SUM, and a one-site displacement at its last occurrence gives the
nonclean accepted branch. -/
theorem thirdPreparation_accepted_counterexample (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 0 < d)
    (hm : Fintype.card I = 3 * d + 1) :
    ∃ (loc : NativePreparationLocation p α ha h₀ e)
      (K : Matrix (loc.Local p) (loc.Local p) ℂ) (o : TailOutput Unit I p),
      o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d ∧
      preparationFaultBranch p Unit α ha h₀ e loc .third 0 K o () ≠ 0 := by
  let C := zeroLabelCode α h₀ d
  obtain ⟨before, g, c, t, hct, hcut, hgate⟩ := nativeFill_lastSUM p α ha h₀ e hd hm
  let u : Word I p := Pi.single t 1
  have hu : hammingNorm u = 1 := hammingNorm_single t one_ne_zero
  have hC : u ∉ C := by
    intro hmem
    obtain ⟨f, hf, _, he⟩ := (mem_zeroLabelCode α h₀).mp hmem
    have hdeg : f.degree < (d + 1 : ℕ) := lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le hf)
    have hr : u ∈ reedSolomon α (d + 1) := (mem_reedSolomon).mpr ⟨f, hdeg, he⟩
    have hun : u ≠ 0 := by simp [u]
    have hw := card_lt_hammingNorm_add_of_mem_reedSolomon ha hr hun
    omega
  have hport (i : I) (hi : i ∉ g.ports) : u i = 0 := by
    have hit : i ≠ t := by
      intro h
      subst i
      apply hi
      simp [hgate, FeedbackGate.ports]
    exact Pi.single_eq_of_ne hit _
  obtain ⟨K, o, ho, hn⟩ := thirdLastSUM_accepted_noncode p α ha h₀ e hm before g hcut u
    (by omega) hC hport
  exact ⟨.fill before [] g hcut, K, o, ho, hn⟩

end FTQCLean.AharonovBenOr.PreparedFactory
