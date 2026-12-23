/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Alphabet
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ComputableSeven

/-!
# Effective synthesis into the installed clocked alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

theorem printed_clock {u : ℕ → Script H A B} (h : Printed u) :
    Printed (fun j => onClock (u j)) := by
  constructor
  · exact h.ticks.of_eq fun j => (onClock_clock (u j)).ticks.symm
  intro b
  exact (h.code (fun g => b (some g))).change_output fun j => onClock_bits b (u j)

def upgrade (D : Bank G H w d) : Bank G H.clocked w d where
  impl k := ⟨fun g => onClock ((D.impl k).body g)⟩
  fits k := by
    have hh := D.fits k
    refine ⟨fun g => ?_, fun g => (onClock_clock _).timed (hh.timed g),
      fun g => (onClock_clock _).ticks.trans (hh.ticks g),
      fun g => (onClock_clock _).space.trans_le (hh.space g)⟩
    change (onClock _).events.Nodup
    rw [(onClock_clock _).events]
    exact hh.once g
  close k g := by
    change Diamond ((onClock _).ideal.map - _) _
    rw [onClock_ideal]
    exact D.close k g
  printed g := by
    have h := printed_clock (D.printed g)
    have he (k : ℕ) :
        (onClock ((D.impl k).body g)).forget = onClock ((D.impl k).body g).forget := by
      generalize (D.impl k).body g = u
      suffices hh : ∀ {A B : Ports} (v : Net H (Fin (Script.slots w (clock w d k))) A B),
          (onClock v).forget = onClock v.forget from hh u
      intro A B v
      induction v <;> simp_all only [Net.forget, Net.index, onClock]
      rfl
    exact (funext he).symm ▸ h

open FinitePrecision Target Program Script

theorem library [Finite G.Symbol] (hg : PolySource G)
    (hw : W.Valid) (hp : PolySet W.letters) :
    ∃ w d, 0 < w ∧ Nonempty (Bank G (Target.alphabet W).clocked w d) := by
  let _ := poly_alphabet hp
  have gen {A B : Ports} (K : Device Q A B) (hk : K.IsTP) (ha : PolyKraus K) :
      Generates (Target.alphabet W) (bus Q A) (bus Q B) K.map :=
    print_poly_channel W _ _ hw hp K hk ha
  obtain ⟨w, d, h, ⟨D⟩⟩ := bank_poly hg (Target.complete W hw) gen
  exact ⟨w, d, h, ⟨upgrade D⟩⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
