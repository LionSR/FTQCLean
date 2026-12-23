/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Ports
import FTQCLean.FT.AharonovBenOr.Printer.Raw.File

/-!
# The digit transformation applies at every external pin exactly once
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Selector Stored

variable (G : Alphabet Q) (x : Q) (g : Adapter Q (words E T)) (f : E → T → T)

theorem realize (u : Circuit x J A B) (b : Bool) :
    (enlarge G x g f).net (flag u b) =
      (g.expand (storeOn G u)).primeInputs (plan f A b) := by
  induction u generalizing b with
  | gate j a => rfl
  | thenDo u v hu hv =>
    rw [flag, Widen.serial, storeOn, hu, hv]
    rfl
  | @both A B C D u v hu hv =>
    rw [flag, Widen.parallel, storeOn, hu, hv]
    cases b <;> rfl
  | wires u i o hu =>
    rw [flag, Widen.wires, storeOn, hu]
    cases b <;> rfl

theorem relay_fast (a : (InputMap.alphabet (g.gates (menu G x))).Symbol → Bits) :
    Fast unary (file a) (relayFile G x g f) := by
  let _ : Finite (stamped (alphabet x)).Symbol :=
    inferInstanceAs (Finite (Op × Bool))
  let _ := Fintype.ofFinite (stamped (alphabet x)).Symbol
  let e := Fintype.equivFin (stamped (alphabet x)).Symbol
  exact (replace_fast (fixed_gate e a (gateFile G x g f)) _).comp (tape_fast x e)

theorem realize_script (ht : 0 < t) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = Press.copies t ∧
    ∃ a : z.pins → ℕ, Numbering (A := z.pins) a ∧ ∀ f : E → T → T,
      Spells ((g.expand (storeOn G z.circuit)).primeInputs (plan f z.pins true))
        (CircuitCode.blocksOf E a) (CircuitCode.blocksOf E (position one))
        (relayFile G x g f t) := by
  intro z
  obtain ⟨hc, a, ha⟩ := memory_script x ht
  refine ⟨hc, a, ha.numbered.1, fun f => ?_⟩
  rw [← realize]
  apply (enlarge G x g f).spells (gateFile G x g f) _ ha
  intro J j i
  exact specified (Net.gate (G := InputMap.alphabet (g.gates (menu G x))) j
    (letter G x g f i)) ((natural_order _).blocks E) ((natural_order _).blocks E)

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
