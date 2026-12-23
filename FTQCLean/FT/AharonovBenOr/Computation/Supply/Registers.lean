/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Run
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.UniversalInstallation

/-!
# Calibrate the target hardware once before source arity and accuracy are chosen
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance Target

variable {W : SetUp Q} {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

theorem clocked_arity (hw : W.Valid) : (alphabet W).clocked.Bounded (maxPorts W) := by
  let _ := hw.fan_in
  intro i
  refine ⟨?_, ports_bound i⟩
  rcases i with _ | (_ | _ | _ | _)
  · exact Nat.one_pos
  · exact (show 0 < Fintype.card W.arity from Fintype.card_pos).trans_le (le_max_left _ _)
  · exact Nat.one_pos
  · exact Nat.one_pos
  exact Nat.one_pos

namespace InputCompiler

variable (Y : InputCompiler W S 1)

def cycle := cycleTime Y.loader Y.reader Y.period

def columns := workspace Y.loader Y.reader Y.width

theorem registers [Nonempty F]
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Y.Verified h radius) (hq : radius + 1 ≤ q)
    (V : Alphabet T) (ht : Nonempty T) (hw : Script.Complete V)
    (g : Adapter Q (words F T)) :
    ∃ Z : JointBackend (InputMap.alphabet (g.gates (alphabet W).clocked)) V Y.slots,
      0 < Z.threshold ∧
      ∀ (E : Ports) [Nonempty E] (a : Adapter T (words E Q)) (b : ℕ),
      ∃ n d : ℕ, ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A E)) F) (grid (region S r (grid B E)) F)),
        JointCompiled u z (Entrance.copies S E F r)
          (a.read ∘ Y.reader.ballot r (grid B E) ∘ g.read)
          n d (Fintype.card S) Y.slots Y.cycle Y.columns
          (Fintype.card E * Fintype.card F) Z.slots Z.ticks
          (Fintype.card E * (Fintype.card F * Z.width)) Z.threshold ε := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  obtain ⟨Z⟩ := JointBackend.exists_of_complete ht hw
    (InputMap.bounded (g.bounded (clocked_arity h.universal))) Y.slots
  refine ⟨Z, Z.positive, ?_⟩
  intro E _ a b
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries (b * Fintype.card E)
  refine ⟨registerPrice W w, d, ?_⟩
  intro K hk J A B _ _ u hu ε he
  obtain ⟨I, v, tr⟩ := translate (all _ (a.bounded hk)) (a.expand u) ((a.timed u).mpr hu)
    (lt_min he zero_lt_one)
  have hv := Y.supply tr he
  let r := depth 1 (volume v) (precision ε)
  let z := g.expand (physical Y.book Y.loader Y.reader r v)
  let e := Z.clock (z.primeInputs (selection S r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr hv.clock))
    (by rw [Net.prime_events, g.events]; exact hv.packed.once)
  let U := Occurrence Y.book Y.loader Y.reader r v
  refine ⟨r, Ports.of (U × Fin Z.slots), e.rows, ?_⟩
  exact hv.deploy_copies h.corrects h.range hq hc.localRule hc.loads hc.readerRule
    hc.alignment (source_completed _) he Z e

end InputCompiler

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
