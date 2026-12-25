/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterNativeCheck
import FTQCLean.FT.Threshold.SteaneOuterLaw

/-! # The two resident encoders evaluated at their physical QICLean gates

At each clock the two active blocks use the seven noisy pair gates. Each of
the five spectator blocks uses seven labelled waits. The native encoder
paths assemble with the resident verification gates into the recorded
factory instrument, including on rejected branches. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Syndrome.CNOT
open Steane713.Ancilla.Preparation.Nested
open scoped Kronecker

namespace Steane713.Ancilla.Preparation.Outer

abbrev TickPath (g : Wire × Wire) (l : Labels) :=
  (pairClock (l g.1) (l g.2)).layer.Index

noncomputable def nativeTick (g : Wire × Wire) (l : Labels) (p : TickPath g l) :
    Matrix Words Words ℂ := Matrix.of fun u x =>
  (∏ j ∈ (univ.erase g.2).erase g.1, piKronecker (fun i => Bare.matrix (l j i)) (u j) (x j)) *
    reindex ((pairClock (l g.1) (l g.2)).layer.kraus KrausGate.ev p)
      (pack (u g.1) (u g.2)) (pack (x g.1) (x g.2))

private theorem tick_entry (g : Wire × Wire) (ne : g.1 ≠ g.2) (l : Labels)
    (p : TickPath g l) (u x : Words) :
    nativeTick g l p u x = leaves l u (updated g x) := by
  simp only [nativeTick,Matrix.of_apply,pair_clock_entry,leaves,piKronecker_apply]
  rw [separate g ne (fun j => ∏ i, Bare.matrix (l j i) (u j i) ((updated g x) j i))]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro j hj
    rw [updated,Function.update_of_ne (mem_erase.mp (mem_erase.mp hj).2).1]
  · simp [updated,Function.update_of_ne ne]

private def translate (g : Wire × Wire) (ne : g.1 ≠ g.2) : Words ≃ Words :=
  Function.Involutive.toPerm (updated g) (by
    intro x
    funext j
    by_cases ht : j = g.2
    · subst j
      simp [updated,Function.update_of_ne ne,add_assoc,F2.vec_add_self]
    · simp [updated,Function.update_of_ne ht])

theorem native_tick (g : Wire × Wire) (ne : g.1 ≠ g.2) (l : Labels) (p : TickPath g l)
    (d : Vector) : nativeTick g l p *ᵥ d = leaves l *ᵥ step g d := by
  funext u
  change (∑ x, nativeTick g l p u x * d x) = ∑ x, leaves l u x * d (updated g x)
  refine Eq.trans (sum_congr rfl (g := fun x => leaves l u ((translate g ne) x) *
    d ((translate g ne).symm ((translate g ne) x))) ?_) ((translate g ne).sum_comp
      (fun x => leaves l u x * d ((translate g ne).symm x)))
  intro x _
  rw [tick_entry g ne,Equiv.symm_apply_apply]
  rfl

abbrev EncoderPath (l : Clocks) := ∀ k, TickPath (outerPair k) (l k)

noncomputable def nativeEncoder (l : Clocks) (e : EncoderPath l) (v : Vector) :=
  ticks.foldl (fun d k => nativeTick (outerPair k) (l k) (e k) *ᵥ d) v

theorem native_encoder (l : Clocks) (e : EncoderPath l) (v : Vector) :
    nativeEncoder l e v = runEncoder l v := by
  have ne (k : Fin 9) : (outerPair k).1 ≠ (outerPair k).2 := cnots_distinct _ (by
    rw [← schedule_eq]
    exact List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩)
  simp only [nativeEncoder,runEncoder,native_tick _ (ne _)]

noncomputable def nativePrep (v : Batch) (l : Clocks) (e : EncoderPath l) (p : Path v) :
    Matrix Words Old ℂ := Matrix.of fun y x => nativeEncoder l e (resetRows v p *ᵥ Pi.single x 1) y

abbrev EncoderPaths (h : History) := ∀ b, EncoderPath (h.encoder b)

noncomputable def nativeFactory (h : History) (p : Paths h) (e : EncoderPaths h) (a : Axis)
    (q : CheckPath (h.check false) (h.check true)) (r : FinishPath a (h.last false))
    (m : Words) (d : Old × Old → ℂ) : Vector := fun x =>
  ((finalRows a (h.last false) r ⊗ₖ BareRead.Nested.readTwice .bit (h.last true)) *ᵥ
    (checkRows (h.check false) (h.check true) q *ᵥ
      ((nativePrep _ _ (e false) (p false) ⊗ₖ nativePrep _ _ (e true) (p true)) *ᵥ d))) (x,m)

theorem native_factory (h : History) (p : Paths h) (e : EncoderPaths h) (a : Axis)
    (q : CheckPath (h.check false) (h.check true)) (r : FinishPath a (h.last false))
    (m : Words) (d : Old × Old → ℂ) :
    nativeFactory h p e a q r m d = (d (oldPair h p) * lowerWeight h p *
      applyFrames (detectorFrame h) zero m) • applyFrames (outputFrame h a) (target a) := by
  refine Eq.trans ?_ (physical_eq h p a q r m d)
  unfold nativeFactory physical prepBanks
  have eq (b : Bool) : nativePrep _ _ (e b) (p b) = prepMatrix (h.lower b) (h.encoder b) (p b) := by
    apply Matrix.ext
    intro y x
    simp only [nativePrep,prepMatrix,Matrix.of_apply,native_encoder]
  rw [eq false,eq true]

theorem native_distribution (h : History) (e : EncoderPaths h) (a : Axis)
    (q : CheckPath (h.check false) (h.check true)) (r : FinishPath a (h.last false))
    (d : Old × Old → ℂ) (f : Flags → ℝ) :
    (∑ x : Old × Old, ∑ s : LowerRecords, ∑ m,
      PauliHistory.mass (nativeFactory h ((recordEquiv h).symm (x,s)) e a q r m d) *
        f (flags (select s) m)) = PauliHistory.mass d * f (historyFlags h) := by
  let idealPath (_ : Wire) : Gate.ideal.circuit.Index := ⟨(QIC.onsite Gate.ideal.siteOp).index,()⟩
  simpa only [native_factory,branch_eq] using distribution h a idealPath r d f

end Steane713.Ancilla.Preparation.Outer
