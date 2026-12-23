/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialProbes
import FTQCLean.FT.AharonovBenOr.Network.Induction.Translation
import FTQCLean.FT.AharonovBenOr.Gadget.Native.MeasuredAccuracy

/-!
# The installed polynomial correction against the recursive checks

The clean and faulty assertions are consequences of the native
target banks, reserves and data histories. Translation to a flat
recipe needs equality of the physical maps including on arbitrary
incoming blocks. No logical correctness statement occurs in that
translation condition.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {A : Type} [DecidableEq A] {w : Waits I p}
    (c : f.NativeClock (withTurns w) ↪ A) (F : Finset A)
    (d : f.NativeStation (withTurns w)) (j : Bool)

include hk in
theorem repair_resets (h : (hits c F).card = 0)
    (i : (f.liveRepair hp c F d j).Index) :
    Reset f.nativeBoundary f.encodeWord ((f.liveRepair hp c F d j).op i) := by
  refine ⟨f.liveRepair_reset hp c F d h j i, ?_⟩
  intro R hr
  have hc := f.liveRepair_confines F hp c d j (by omega) hk i
  have hz := Nat.eq_zero_of_le_zero ((f.repair_le c F j).trans h.le)
  rw [hz] at hc
  exact f.sector_zero (hc _ hr)

include hk in
theorem repair_confines (h : (hits c F).card ≤ 1)
    (i : (f.liveRepair hp c F d j).Index) :
    ContainsErrors f.nativeBoundary ((f.liveRepair hp c F d j).op i) := by
  intro R hr
  exact f.sector_mono ((f.repair_le c F j).trans (h.trans hk))
    (f.liveRepair_confines F hp c d j h hk i R hr)

theorem repair_corrects (h : (hits c F).card = 0) :
    (f.polynomialProbes hp hk).Corrects (f.liveRepair hp c F d j) := by
  let K := f.liveRepair hp c F d j
  have hr : ∀ i, Reset f.nativeBoundary f.encodeWord (K.op i) :=
    f.repair_resets hp hk c F d j h
  refine ⟨reset_mixed (c := f.polynomialCoding hp hk) (K := K) hr, ?_⟩
  intro R hR
  have hg := (f.polynomialProbes hp hk).normalized R hR
  have htp : (KrausFamily.single R).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hg]
  have ht : (KrausFamily.single f.encodeWord).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, f.encodeWord_gram]
  exact line_agreement (0 : Q) ((f.liveRepair_tp hp c F d j).comp htp) ht f.encodeWord
    (fun i => (hr i.1).2 R (Submodule.subset_span hR))
    (fun _ => ⟨1, (one_smul _ _).symm⟩)

variable {m : ℕ} {G : Alphabet (fieldPorts p)}

def slotSet (h : Fin m → Bool) : Finset (Fin m) := univ.filter fun i => h i = true

theorem slot_hits {L : Type} [Fintype L] (e : L ↪ Fin m) (h : Fin m → Bool) :
    (hits e (slotSet h)).card ≤ tally h := by
  rw [hits_card, tally_eq_filter_card]
  exact card_le_card inter_subset_left

/-- A physical translation obligation. The same embedding and conversion
from the installed gates to the native hardware must work at every
single marked slot. -/
structure RepairWiring (u : Stage G m Γi one one) (j : Bool)
    (e : f.NativeClock (withTurns w) ↪ Fin m) where
  install : LevelReduction.Hardware G (Fin m) → f.NativeStation (withTurns w)
  map_eq : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ a,
    (Stage.singleRun u h a).map = (f.liveRepair hp e (slotSet h) (install a) j).map

theorem repair_from_wiring {u : Stage G m Γi one one}
    {e : f.NativeClock (withTurns w) ↪ Fin m} {j : Bool}
    (a : f.RepairWiring hp u j e) (hd : u.events.Nodup) :
    Repair (f.polynomialCoding hp hk) u := by
  refine Repair.via_single hd ?_ ?_
  · intro t
    have hh := slot_hits e (fun _ => false)
    rw [tally_false] at hh
    exact ⟨_, a.map_eq _ (by rw [tally_false]; decide) t,
      f.repair_resets hp hk e _ (a.install t) j (Nat.eq_zero_of_le_zero hh)⟩
  intro h ht t
  exact ⟨_, a.map_eq h ht t,
    f.repair_confines hp hk e _ (a.install t) j ((slot_hits e h).trans ht)⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
