/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.QubitThreshold
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.FiniteThreshold

/-!
# Theorem 14 with a qubit input and a different universal target

These regressions use actual total variation, the resource fields in
source units, an unused five-bit value, a coherence check and the
ordering of the hardware threshold quantifier.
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

-- These controls would fail for an omitted codeword or a measured valid register.
example (x : ZMod 17) : panel.report (bitPattern x) = x := panel.report_embed x

example (M : Act (fieldPorts 17) A A) :
    (panel.pack A).adjoint.map ((panel.unpack A).adjoint.map M) = M :=
  panel.pack_unpack_pull _

private def invalid : Fin 5 → Bool := fun i => Nat.testBit 1 i.val

private theorem leaks : invalid ∉ Set.range panel.embed := by
  have h : ∀ x : ZMod 17, ∃ i : Fin 5, bitPattern x i ≠ invalid i := by decide
  rintro ⟨x, he⟩
  obtain ⟨i, hi⟩ := h x
  exact hi (congrFun he i)

private theorem leak_effect {T : Ports} (a : Adapter Q T) {y : T}
    (h : y ∉ Set.range a.embed) (x : Q) :
    a.report y = a.fallback ∧ a.mark y ≠ a.mark (a.embed x) := by
  rw [Adapter.report, dite_eq_right h, a.mark_embed x, Adapter.mark, dite_eq_right h]
  exact ⟨rfl, Sum.inr_ne_inl⟩

example : panel.report invalid = (0 : ZMod 17) ∧
    panel.mark invalid ≠ panel.mark (bitPattern 0) :=
  leak_effect panel leaks (0 : ZMod 17)

example (x : Wire A bit) :
    panel.load (Entrance.repetition (positionsOf (Fin 13)) r (liftBit.load x)) =
      supply r x := congrFun (supply_eq r A) x

example (A : Ports) : Fintype.card (bundle 2 A) = Fintype.card A * 845 :=
  bundle_card 2 A

example : Entrance.variation (fun b : Bool => if b then 1 else 0)
    (fun b => if b then 0 else 1) = 2 := by
  norm_num [Entrance.variation, Fintype.sum_bool]

example (K : Target.SetUp bit) (hk : K.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet hardware) I (bundle r A) (bundle r B)),
        z.Numbered ∧ z.Timed ∧
        (z.space : ℝ) ≤ Fintype.card A * C.space.cost u.events.length ε ∧
        (z.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε ∧
        (z.events.length : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
        ∀ (x : Wire A bit) (η : ℝ), 0 ≤ η → η < q →
        ∀ d : PostGate (Target.alphabet hardware) I, d.Within η →
        let out := z.noisy d.after (Entrance.density (supply r x)) (tallyBits r B)
        IsProbDist out ∧ (∑ y, |out y - Entrance.expected u x id y|) ≤ ε := by
  obtain ⟨q, C, hq, hs⟩ := theorem14_qubits K hardware hk valid
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, hd, hc, hz⟩ := hs J A B u ht ε he
  exact ⟨r, I, z, hn, hd, hc.space, hc.time, hc.size,
    fun x => hz x (Wire B bit) id⟩

example : ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
    ∀ K : Alphabet bit, K.Bounded b →
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet hardware) I (bundle r A) (bundle r B)),
      z.Numbered ∧ z.Timed ∧ C.Holds u z u.space ε ∧
      ∀ (x : Wire A bit) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B bit → O),
        z.LocalOutput (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q (ε / 2) :=
  theorem14_mixed hardware valid

end

end FTQCLean.AharonovBenOr.LevelReduction
