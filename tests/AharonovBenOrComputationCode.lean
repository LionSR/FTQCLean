/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Threshold
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition

/-!
# Same-family thresholds and external input regressions

Check the implications of clean recovery, a genuinely noninjective
basis conversion, the occupied path sum and the large-ratio form of
the three resource inequalities.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open PolynomialDensity TwoBlockSumBoundary.PolynomialFrame ComputationCode
open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] TwoBlockSumBoundary.PolynomialFrame.Thirteen.prime
attribute [local irreducible] SignedClock.limit

local notation "Sites" => positionsOf (Fin 13)
local notation "FieldLetter" => fieldPorts 17

private abbrev binary := Ports.of Bool
private def big : Ports := Ports.of (Fin 19)
private def kit : Target.SetUp big := ⟨(0 : Fin 19), binary, Set.univ⟩

private theorem valid : kit.Valid := by
  refine ⟨inferInstanceAs (Nontrivial (Fin 19)), inferInstanceAs (Nontrivial Bool),
    fun _ _ => Set.mem_univ _, fun u => subset_closure ?_⟩
  exact Subgroup.subset_closure (.inl (Set.mem_univ u))

-- A proper-range correction needs a change of width even for a dense set of unitaries.
example : IsEmpty (RangeWitness (Target.source kit)) := by
  let : Nontrivial big := valid.alphabet_size
  exact no_reset _

-- A two-register append and reset circuit suffices for the strictly weaker range test.
example : Nonempty (RangeWitness (Target.alphabet kit).clocked) := ⟨trailing _⟩

example : (trailing kit).correction.Timed := trailing_timed _

example : (Target.alphabet kit).clocked.UniversalFamily :=
  (trailing kit).available (target_basic _) valid (target_letters _)

-- Different basis words can require the same selected digit. A permutation would fail.
example : ¬Function.Injective
    (InputMap.value (Q := binary) (A := one) (some fun _ _ => false)) := by
  intro h
  have he := h (show InputMap.value (Q := binary) (A := one) (some fun _ _ => false)
      (fun _ => false) =
      InputMap.value (Q := binary) (A := one) (some fun _ _ => false) (fun _ => true) from rfl)
  exact Bool.false_ne_true (congrFun he ())

example (x : Wire A big) (i : ports big r A) :
    Entrance.copies Sites big FieldLetter r x i =
      x (Entrance.original Sites r i.1).1 :=
  Entrance.copies_apply _ _ _ _ _ _

example : Fintype.card (ports big r A) = Fintype.card A * 19 * 13 ^ r * 17 := by
  rw [ports_size, show Fintype.card big = 19 by decide]

example (u : Net G J A B) (hd : 0 < d) :
    ¬ (u.ticks : ℝ) ≤ t * Real.log (1 / 1) ^ d := Entrance.bare_time_zero u t hd

-- No noisy recovery lemma appears in this specialization of the path experiment.
example :
    ∃ (a : Adapter FieldLetter (words FieldLetter big))
      (g : Adapter big (words big FieldLetter)) (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports)
        (u : Net ((Target.alphabet kit).letters 2).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet kit).clocked I
          (ports big r A) (ports big r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : Wire A big) (η : ℝ), 0 ≤ η → η < q → η ≤ 1 →
        ∀ d : ∀ F, z.Fault F,
        let out := fun y => ∑ F : Finset z.net.Live, η ^ F.card * (1 - η) ^ Fᶜ.card *
          SupportedChannel.born (readQudits a g r B)
            ((z.operate (z.flags F) (d F)).map
              (Entrance.density (Entrance.copies Sites big FieldLetter r x))) y
        IsProbDist out ∧ (∑ y, |out y - Entrance.expected u x id y|) ≤ ε := by
  obtain ⟨a, g, q, hq, hs⟩ := theorem12_13 _ kit valid (target_letters _)
    (target_basic _) (trailing _)
  obtain ⟨C, hC⟩ := hs 2
  refine ⟨a, g, q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ := hC J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x η h₀ hr
  exact (hz x (Wire B big) id η h₀ hr).1

-- This checks the actual same-family time, space and location factors of Theorem 13.
example {W : Target.SetUp Q} {e ℓ : ℕ} (hb : Basic W G) (c : Definition20 G W S e ℓ) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters b).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε → ε ≤ 2 → 2 ≤ Real.log (u.events.length / ε) →
      ∃ (r : ℕ) (I : Ports) (z : Rows G.clocked I (ports Q r A) (ports Q r B)),
        (z.net.space : ℝ) ≤ Fintype.card A *
          Real.log (u.events.length / ε) ^ C.space.exponent ∧
        (z.net.ticks : ℝ) ≤ u.ticks * Real.log (u.events.length / ε) ^ C.time.exponent ∧
        (z.net.events.length : ℝ) ≤ u.events.length *
          Real.log (u.events.length / ε) ^ C.size.exponent := by
  obtain ⟨_, _, q, hq, hs⟩ := theorem13 G W hb c
  obtain ⟨C, hC⟩ := hs b
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he hu hl
  obtain ⟨r, I, z, _, _, _, h, _⟩ := hC J A B u ht ε he
  exact ⟨r, I, z, h hu hl⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
