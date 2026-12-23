/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeAccuracy

/-!
# Counting the native locations from live wire sets

Every clocked gate contributes one active occurrence. At that tick,
every live wire outside the gate's ports contributes another occurrence.
No idle on a retired wire or on a not-yet-allocated wire is counted.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets
open FactoryWireClock (live through operation ports IsWait)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool) {w : Waits I p} {t : ℕ}

def waitingWires (i : f.Active b) : Finset (FactoryWireClock.Wire p I) :=
  live p (through p i) \ ports p (operation p i)

theorem waitingWires_iff (i : f.Active b) (x : FactoryWireClock.Wire p I) :
    x ∈ f.waitingWires b i ↔ IsWait p i x :=
  mem_sdiff

private def groupByTick {T X : Type} (P : T → X → Prop) (L : T → Finset X)
    (h : ∀ i x, x ∈ L i ↔ P i x) :
    {v : T × X // P v.1 v.2} ≃ Σ i, ↥(L i) where
  toFun x := ⟨x.val.1, x.val.2, (h _ _).mpr x.property⟩
  invFun x := ⟨(x.1, x.2.val), (h _ _).mp x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def waitEquiv : f.Idle b ≃ Σ i : f.Active b, ↥(f.waitingWires b i) :=
  groupByTick (IsWait p) (f.waitingWires b) (f.waitingWires_iff b)

def sourceSize : ℕ :=
  (f.FactorySteps b).length + ∑ i : f.Active b, (f.waitingWires b i).card

theorem internal_card : Fintype.card (f.Internal b) = f.sourceSize b := by
  rw [Fintype.card_sum, Fintype.card_congr (f.waitEquiv b), Fintype.card_sigma]
  simp only [sourceSize, Active, FactoryWireClock.Occurrence, Fintype.card_fin,
    Fintype.card_coe]

theorem complete_card (w : Waits I p) :
    Fintype.card (f.CompleteClock w) =
      2 * Fintype.card I * (f.sourceSize false + f.sourceSize true + 2 * Fintype.card I) +
        Fintype.card (f.Clock w) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
    Fintype.sum_bool, Fintype.card_prod, Fintype.card_prod,
    show Fintype.card (f.FullPort true) = f.sourceSize true + Fintype.card I by
      rw [Fintype.card_sum, internal_card],
    show Fintype.card (f.FullPort false) = f.sourceSize false + Fintype.card I by
      rw [Fintype.card_sum, internal_card]]
  ring

theorem native_card (w : Waits I p) (t : ℕ) :
    Fintype.card (f.NativeLedger w t) =
      t * (Fintype.card (f.CompleteClock w) + 2 * (f.sourceSize false + f.sourceSize true)) +
        3 * Fintype.card I := by
  have hh : Fintype.card (f.NativeClock w) =
      Fintype.card (f.CompleteClock w) + 2 * (f.sourceSize false + f.sourceSize true) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
      Fintype.sum_bool]
    simp only [internal_card, Bool.not_true, Bool.not_false]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hh,
    show Fintype.card (Sensor I p ⊕ I) = Fintype.card (Sensor I p) + Fintype.card I from
      Fintype.card_sum, sensor_count]
  ring

def essential (w : Waits I p) (t : ℕ) : f.CompleteLedger w t ↪ f.NativeLedger w t where
  toFun := Sum.map (Prod.map id Sum.inl) id
  inj' := by
    rintro (⟨u, v⟩ | b) (⟨u', v'⟩ | b') h <;> simp_all

theorem checks_property {G : Bool → Type} [∀ b, Fintype (G b)] {A : Type}
    (c : Fin t → f.SuppliedClock w G ↪ A) (s : ReadClock I p A) (P : A → Prop)
    (hc : ∀ i v, P (c i v)) (hq : ∀ v, P (s.quantum v)) (hl : ∀ v, P (s.classical v))
    (l : Tests I t) (a : A) (ha : a ∈ f.checks c s l) : P a := by
  rcases l with ((u | (_ | _)) | ⟨u, j, b, i⟩)
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact hc _ _
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact hq _
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact hl _
  · rw [checks] at ha
    split at ha
    · exact (notMem_empty _ ha).elim
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact hc u (.inl (j, ⟨b, i, v⟩))

open scoped Classical in
theorem monitored_in_image (l : Tests I t) (a : f.NativeLedger (withTurns w) t)
    (ha : a ∈ f.checks (f.monitored (f.nativeClock (withTurns w) t))
      (f.nativeRead (withTurns w) t) l) : a ∈ Set.range (f.essential (withTurns w) t) :=
  f.checks_property (f.monitored (f.nativeClock (withTurns w) t))
    (f.nativeRead (withTurns w) t) (fun x => x ∈ Set.range (f.essential (withTurns w) t))
    (fun i v => ⟨.inl (i, v), rfl⟩)
    (fun v => ⟨.inr (.inl v), rfl⟩) (fun v => ⟨.inr (.inr v), rfl⟩) l a ha

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
