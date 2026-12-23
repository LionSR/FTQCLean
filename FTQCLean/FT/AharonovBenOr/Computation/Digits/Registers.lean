/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Deploy
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Registers

/-!
# Fix a single backend independently of the input and source arity
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance Target

variable {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

theorem registers (Y : InputCompiler W S 1) [Nonempty F]
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Valid Y h k)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (V : Alphabet T) (ht : Nonempty T) (hw : Script.Complete V)
    (g : Adapter Q (words F T)) :
    ∃ Z : JointBackend (InputMap.alphabet (g.gates (alphabet W).clocked)) V
        (accuracyIndex Y.slots k),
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
    (InputMap.bounded (g.bounded (clocked_arity h.universal))) (accuracyIndex Y.slots k)
  refine ⟨Z, Z.positive, ?_⟩
  intro E _ a b
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries (b * Fintype.card E)
  refine ⟨registerPrice W w, d, ?_⟩
  intro K hk J A B _ _ u hu ε he
  obtain ⟨I, v, tr⟩ := translate (all _ (a.bounded hk)) (a.expand u) ((a.timed u).mpr hu)
    (lt_min he zero_lt_one)
  have hv := Y.supply tr he
  let r := PhysicalClock.depth 1 (volume v) (precision ε)
  let z := g.expand (physical Y.book Y.loader Y.reader r v)
  let e := Z.clock (z.primeInputs (selection S r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr hv.clock))
    (by rw [Net.prime_events, g.events]; exact hv.packed.once)
  let U := Occurrence Y.book Y.loader Y.reader r v
  refine ⟨r, Ports.of (U × Fin Z.slots), e.rows, ?_⟩
  obtain ⟨_, _, h₁, h₂⟩ := hc.retained hl hq v tr.numbered tr.timed r
  exact compiled_copies hv h.range h₁ h₂ he Z e

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
