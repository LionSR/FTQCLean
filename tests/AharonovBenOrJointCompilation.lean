/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.QubitThreshold
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.FiniteThreshold
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.ReductionRotationSeparation
import FTQCLean.FT.AharonovBenOr.Network.Response.JointSeparation

/-!
# Joint faults in the synthesized physical circuit

These checks expose the input, readout, clock, occurrence set,
error metric and order of quantification.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PolynomialDensity TwoBlockSumBoundary.PolynomialFrame
open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] TwoBlockSumBoundary.PolynomialFrame.Thirteen.prime
attribute [local irreducible] SignedClock.limit

private def hardware : Target.SetUp bit := ⟨false, bit, Set.univ⟩

private theorem valid : hardware.Valid := by
  refine ⟨inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    fun _ _ => Set.mem_univ _, fun u => subset_closure ?_⟩
  exact Subgroup.subset_closure (.inl (Set.mem_univ u))

-- A joint two-wire fault can exchange the wires. No pair of local channels does this.
example : ∃ d : SliceFault bit (fun _ : side one one => true),
    ∀ L R : Device bit one one, R.IsTP →
      (jointLift (fun _ : side one one => true) d.val).adjoint.map ≠
        (tensorDevice L R).adjoint.map := by
  obtain ⟨W, ht, he⟩ := joint_full (crossedPair bit)
  refine ⟨⟨W, ht (crossed_tp _)⟩, ?_⟩
  intro L R hr
  exact he.symm ▸ crossed_not_product (Q := bit) false true Bool.false_ne_true L R hr

-- The identity need not be a positive component of a nearby unitary channel.
example (hq : 0 < q) :
    ∃ K : KrausFamily Bool Bool, K.IsTP ∧ Diamond (K.map - LinearMap.id) q ∧
      ∀ η : ℝ, 0 ≤ η → η < 1 → ∀ R : KrausFamily Bool Bool,
        ¬∀ ρ, K.map ρ = ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • R.map ρ :=
  rotations_not_mixtures hq

-- Synthesis uses the smoothed target. The split is exact and the residual is TP.
example (hk : G.Bounded b) (ht : Script.Complete H) [Nonempty Q] (hq : 0 < q) (h : q ≤ 1) :
    ∃ (s t w : ℕ) (L : Implementation G H s), L.Fits t w ∧
      ∀ g : G.Symbol, ∃ R : Device Q (G.input g) (G.output g), R.IsTP ∧
        (L.body g).ideal.map = (↑(1 - q : ℝ) : ℂ) • (G.gate g).map + (↑q : ℂ) • R.map := by
  obtain ⟨_, _, _, L, hl, ⟨c⟩⟩ := Calibrate.install ht hk hq h
  exact ⟨_, _, _, L, hl, fun g => ⟨_, c.complete g, c.identity g⟩⟩

-- The draw is on the occupied locations, including idle gates, with no dummy slots.
example (z : Rows G bit A B) (hz : z.net.events.Nodup) :
    Fintype.card z.net.Live = z.net.events.length := by
  rw [Fintype.card_coe, List.toFinset_card_of_nodup hz]

-- The directly sampled conclusion exposes the exact Bernoulli weights.
example :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source hardware) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet hardware) I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧
        (z.net.space : ℝ) ≤ Fintype.card A * C.space.cost u.events.length ε ∧
        (z.net.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε ∧
        (z.net.events.length : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
        ∀ (x : Wire A bit) (η : ℝ), 0 ≤ η → η ≤ 1 → η < q →
        ∀ d : ∀ F, z.Fault F,
        let out := fun y => ∑ F : Finset z.net.Live, η ^ F.card * (1 - η) ^ Fᶜ.card *
          SupportedChannel.born (tallyBits r B)
            ((z.operate (z.flags F) (d F)).map (Entrance.density (supply r x))) y
        IsProbDist out ∧ (∑ y, |out y - Entrance.expected u x id y|) ≤ ε := by
  obtain ⟨q, C, hq, hs⟩ := theorem12_qubits hardware valid
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, hd, hc, hz⟩ := hs J A B u ht ε he
  exact ⟨r, I, z, hn, hd, hc.space, hc.time, hc.size, fun x => hz x (Wire B bit) id⟩

-- Both models are conclusions for the same circuit, with no assumptions on a simulator.
example (K : Target.SetUp bit) (hk : K.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet hardware) I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : Wire B bit → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Fault F,
          let out := z.law (supply r x) (f ∘ tallyBits r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate (Target.alphabet hardware) I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) :=
  theorem14_joint K hardware hk valid

end

end FTQCLean.AharonovBenOr.LevelReduction
