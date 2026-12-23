/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SimultaneousSupport

/-!
# Two separate preparation faults can pass both tests

Opposite displacements on the two probe preparations cancel in the
fourth word. At an actual all-accept record they need not cancel in
the retained first resource. Using the two ports of the last fill
SUM in each block realizes a radius-two frame outside radius one.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

private theorem simultaneousProbeSlice_opposite (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (u a : Word I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    simultaneousProbeSlice p C (polynomialFourierWeights p α ha h₀)
      (shifted p C u) (shifted p C (-u)) 0 0 a =
      shifted p C (-u) a * syndromeTarget C 0 * syndromeTarget D 0 := by
  dsimp only
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let c := polynomialFourierWeights p α ha h₀
  have hU : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm
  have haccept := PrivateRejectionFlags.reject_of_near p (C : Set (Word I p))
    (0 : Word I p) 0 C.zero_mem (by simp)
  change (∑ z, shifted p C u z * shifted p C (-u) (0 - z) *
    firstAfterProbes p C 0 z a * probeColumn p c z 0) = _
  have hsum :
      (∑ z, shifted p C u z * shifted p C (-u) ((0 : Word I p) - z) *
        firstAfterProbes p C 0 z a * probeColumn p c z 0) =
      (shifted p C (-u) a * syndromeTarget C 0) *
        (((weightedFourierCircuit p c).op *ᵥ shifted p C u) 0) := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z - u ∈ C
    · have hneg : -(z - u) ∈ C := C.neg_mem hz
      have hγ : shifted p C (-u) ((0 : Word I p) - z) = syndromeTarget C 0 := by
        rw [shifted, show (0 : Word I p) - z - (-u) = -(z - u) by abel,
          syndromeTarget, ite_eq_left hneg, show syndromeTarget C 0 = syndromeAmplitude C from
            ite_eq_left C.zero_mem]
      have hshift : shifted p C (-z) a = shifted p C (-u) a := by
        have h := shifted_sub p C (-u) a (-(z - u)) hneg
        unfold shifted at *
        rw [← h]
        congr 1
        abel
      rw [firstAfterProbes, ite_eq_left haccept, hshift, hγ, probeColumn,
        Matrix.mulVec_single_one]
      change _ = shifted p C (-u) a * syndromeTarget C 0 *
        ((weightedFourierCircuit p c).op 0 z * shifted p C u z)
      simp only [Matrix.col, Matrix.transpose_apply]
      ring
    · rw [shifted_eq_zero_of_notMem p C u z hz]
      simp
  rw [hsum]
  change shifted p C (-u) a * syndromeTarget C 0 *
    (((weightedFourierCircuit p c).op *ᵥ (fun z => syndromeTarget C (z - u))) 0) = _
  rw [Fourier_shift_apply, hU]
  simp [factoryClock, c, C, D]

/-- The all-zero raw probes and fourth word give a nonzero amplitude
with retained first word equal to the negative third displacement.
The point is on the actual recorded image of both predicates. -/
theorem oppositeShifts_accepted_word (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (u : Word I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ o : TailOutput Unit I p, o.1.1.1.1.2 = -u ∧
      factoryWithProbes p Unit α ha h₀ e (shifted p C u) (shifted p C (-u)) 0 o () ≠ 0 := by
  dsimp only
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let bank := fun _ : I => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) 0
  let x : TailInput Unit I p := ((((((), 0), bank), -u), 0), PairedReplacement.packProbe p 0 0)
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
  have hkeep := FifthAcceptance.replaced_accept p (C : Set (Word I p)) (D : Set (Word I p)) x hflags
  have hfirst := congrArg
    (fun a : PairedReplacement.Output (TailReference Unit I p) I p => a.1.1.1.2) hkeep
  refine ⟨J x, hfirst, ?_⟩
  have h := factoryWithProbes_on_image p α ha h₀ e hm (shifted p C.toAddSubgroup u)
    (shifted p C.toAddSubgroup (-u)) (Pi.single () 1) 0 x
  rw [Matrix.mulVec_single_one] at h
  change factoryWithProbes p Unit α ha h₀ e (shifted p C.toAddSubgroup u)
      (shifted p C.toAddSubgroup (-u)) 0 (J x) () =
    (Pi.single () 1 : Unit → ℂ) () * simultaneousOutputCoefficient p α ha h₀ d
      (shifted p C.toAddSubgroup u) (shifted p C.toAddSubgroup (-u)) 0 x at h
  rw [h, Pi.single_eq_same, one_mul, simultaneousOutputCoefficient, ite_eq_left hflags,
    simultaneousTailKet]
  change (1 : ℂ) * syndromeTarget C.toAddSubgroup 0 *
    simultaneousProbeSlice p C.toAddSubgroup (polynomialFourierWeights p α ha h₀)
      (shifted p C.toAddSubgroup u) (shifted p C.toAddSubgroup (-u)) 0 0 (-u) *
    recordedFourth p (C : Set (Word I p)) (fun _ => 1) 0 bank *
    syndromeTarget C.toAddSubgroup 0 ≠ 0
  rw [simultaneousProbeSlice_opposite p α ha h₀ hm, shifted, sub_self,
    recordedFourth, ite_eq_left rfl]
  simp only [one_mul, mul_one, mul_ne_zero_iff]
  exact ⟨⟨target_zero_ne C.toAddSubgroup,
    ⟨⟨target_zero_ne C.toAddSubgroup, target_zero_ne C.toAddSubgroup⟩,
      target_zero_ne D.toAddSubgroup⟩⟩, target_zero_ne C.toAddSubgroup⟩

omit [DecidableEq I] in
theorem zeroLabel_nonzero_weight (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {z : Word I p} (hz : z ∈ zeroLabelCode α h₀ d) (hn : z ≠ 0) :
    Fintype.card I < hammingNorm z + d := by
  obtain ⟨v, hv, rfl⟩ := hz
  have hvn : v ≠ 0 := fun h => hn (by rw [h, map_zero])
  change Fintype.card I < hammingNorm (fun i => α i * v i) + d
  have hw : hammingNorm (fun i => α i * v i) = hammingNorm v := by
    unfold hammingNorm
    congr 1
    ext i
    simp [h₀ i]
  rw [hw]
  exact card_lt_hammingNorm_add_of_mem_reedSolomon ha hv hvn

private theorem twoPortWord_weight (s t : I) (hst : s ≠ t) :
    hammingNorm ((Pi.single s 1 + Pi.single t 1) : Word I p) = 2 := by
  classical
  let u : Word I p := Pi.single s 1 + Pi.single t 1
  have h : Finset.univ.filter (fun i => u i ≠ 0) = {s, t} := by
    ext i
    rcases eq_or_ne i s with rfl | hs
    · simp [u, Pi.single_eq_of_ne hst]
    rcases eq_or_ne i t with rfl | ht
    · simp [u, Pi.single_eq_of_ne hst.symm]
    · simp [u, hs, ht]
  change (Finset.univ.filter fun i => u i ≠ 0).card = 2
  rw [h]
  simp [hst]

/-- Opposite supported displacements at the same native cut in
both preparations. The actual suffix transports the two displacements
with opposite signs before the physical factory runs. -/
theorem oppositeFill_accepted_word (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ g :: after)
    (u : Word I p) (hport : ∀ i ∉ g.ports, u i = 0) :
    let loc : NativePreparationLocation p α ha h₀ e := .fill before after g cut
    ∃ (K₃ K₄ : Matrix (loc.Local p) (loc.Local p) ℂ) (o : TailOutput Unit I p),
      o.1.1.1.1.2 = -FeedbackGate.schedulePerm after u ∧
      simultaneousPreparationBranch p Unit α ha h₀ e loc loc K₃ K₄ 0 o () ≠ 0 := by
  dsimp only
  obtain ⟨K₃, _, h₃⟩ := fill_displacement p α ha h₀ e before after g cut u hport
  obtain ⟨K₄, _, h₄⟩ := fill_displacement p α ha h₀ e before after g cut (-u)
    (fun i hi => by simp [hport i hi])
  have hs (a : FeedbackGate I p) (h : a ∈ after) :
      ∃ (c t : I) (hct : c ≠ t), a = .sum c t hct :=
    ZeroLabelEncoder.schedule_mem_sum e _ (by rw [cut]; simp [h])
  rw [sumSchedule_neg p after hs u] at h₄
  obtain ⟨o, ho, hn⟩ :=
    oppositeShifts_accepted_word p α ha h₀ e hm (FeedbackGate.schedulePerm after u)
  refine ⟨K₃, K₄, o, ho, ?_⟩
  change factoryWithProbes p Unit α ha h₀ e (fourthReplacement p e before after g K₃)
      (fourthReplacement p e before after g K₄) 0 o () ≠ 0
  rwa [h₃, h₄]

omit [DecidableEq I] in
/-- A shift of weight at most half the zero-label distance has that
exact distance from the code. -/
theorem oppositeWord_exact_distance (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1)
    (u : Word I p) (hsmall : 2 * hammingNorm u ≤ 2 * d + 2) :
    (∀ c ∈ zeroLabelCode α h₀ d, hammingNorm u ≤ hammingDist (-u) c) ∧
    (∃ c ∈ zeroLabelCode α h₀ d, hammingDist (-u) c = hammingNorm u) := by
  classical
  constructor
  · intro c hc
    by_cases hcz : c = 0
    · simp [hcz, hammingNorm_neg]
    · by_contra hfar
      rw [hammingDist_comm, hammingDist_eq_hammingNorm_sub] at hfar
      have hw := hammingNorm_add_le (c - -u) (-u)
      rw [sub_add_cancel, hammingNorm_neg] at hw
      have hmin := zeroLabel_nonzero_weight p α ha h₀ hc hcz
      omega
  · exact ⟨0, (zeroLabelCode α h₀ d).zero_mem, by simp [hammingNorm_neg]⟩

/-- Exact physical counterexample with an independent local
replacement at the last native SUM of each probe preparation.
The accepted first row is at distance two from the code. -/
theorem simultaneousPreparation_accepted_counterexample (α : Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (hd : 0 < d) (hm : Fintype.card I = 3 * d + 1) :
    ∃ (loc : NativePreparationLocation p α ha h₀ e)
      (K₃ K₄ : Matrix (loc.Local p) (loc.Local p) ℂ) (o : TailOutput Unit I p),
      (∀ c ∈ zeroLabelCode α h₀ d, 1 < hammingDist o.1.1.1.1.2 c) ∧
      (∃ c ∈ zeroLabelCode α h₀ d, hammingDist o.1.1.1.1.2 c = 2) ∧
      simultaneousPreparationBranch p Unit α ha h₀ e loc loc K₃ K₄ 0 o () ≠ 0 := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  obtain ⟨before, g, s, t, hst, cut, hg⟩ := nativeFill_lastSUM p α ha h₀ e hd hm
  let u : Word I p := Pi.single s 1 + Pi.single t 1
  have hweight : hammingNorm u = 2 := twoPortWord_weight p s t hst
  have hport (i : I) (hi : i ∉ g.ports) : u i = 0 := by
    have hne : i ≠ s ∧ i ≠ t := by
      simpa [hg, FeedbackGate.ports] using hi
    simp [u, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2]
  obtain ⟨K₃, K₄, o, ho, hn⟩ := oppositeFill_accepted_word p α ha h₀ e hm before [] g cut u hport
  change o.1.1.1.1.2 = -u at ho
  obtain ⟨hlo, hhi⟩ := oppositeWord_exact_distance p α ha h₀ hm u (by omega)
  rw [hweight] at hlo hhi
  refine ⟨.fill before [] g cut, K₃, K₄, o, ?_, ?_, hn⟩
  · rw [ho]
    exact fun c hc => lt_of_lt_of_le (by decide : 1 < 2) (hlo c hc)
  · rwa [ho]

end FTQCLean.AharonovBenOr.PreparedFactory
