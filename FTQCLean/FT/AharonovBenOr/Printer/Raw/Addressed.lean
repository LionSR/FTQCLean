/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Rows
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Segments

/-!
# Parsing the expanded hardware rows with their actual initial operations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap
open CircuitCode.Wiring (placed base)
variable {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {i : C → X × A} {o : D → X × B} {R : ℕ → Wiring H} {x : A → ℕ} {y : B → ℕ}
    {z : X → ℕ} {b : ℕ}

variable (Z : Implementation (alphabet G) H m) (π : X → A → Q → Q)

def addressedInput (i : C → X × A) : Plan Q C :=
  some (fun k => π (i k).1 (i k).2)

theorem Tiling.distinct (g : Tiling u X s v i o)
    (h : ∀ j, Describes (Z.expand (u.primeInputs (some (π j)))) x y (R (z j)))
    (b : ℕ) :
    DistinctRows (Z.expand (v.primeInputs (addressedInput π i))) x y R s z i o b := by
  induction g with
  | leaf j tag =>
    rw [index_prime, index_expand]
    exact (h j).distinct _ _
  | side _ _ hd l r => exact l.side r hd
  | @wires C D U V s v i o _ l r hv =>
    have he : along (addressedInput π (i ∘ l)) l.symm = addressedInput π i := by
      simp only [along, addressedInput, Option.map_some]
      congr 1
      funext j
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [Net.primeInputs, he]
    exact hv.wires l r

theorem Tiling.addressed {p : Wiring H} (g : Tiling u X univ v i o)
    (h : ∀ j, Describes (Z.expand (u.primeInputs (some (π j)))) x y (R (z j)))
    (hy : Numbering (A := B) y) (hz : Numbering (A := X) z)
    (ht : Z.Fits t w)
    (hp : Wiring.Band (Fintype.card A) (Fintype.card B) (u.ticks * t) R (Fintype.card X) p) :
    Describes (Z.expand (v.primeInputs (addressedInput π i)))
      (productOrder (A := X) (B := A) z x ∘ i)
      (productOrder (A := X) (B := B) z y ∘ o) p := by
  obtain ⟨hi, ho, hd⟩ := g.dimensions
  rw [card_univ] at hi ho
  refine ⟨hp.inputs.trans hi.symm, hp.outputs.trans ho.symm, ?_, ?_⟩
  · rw [hp.ticks, ht.ticks_expand, Net.prime_ticks, hd]
  intro b
  obtain ⟨e, he, hj, hv⟩ := g.distinct Z π h b
  refine ⟨e, he, ?_, ?_⟩
  · rw [hj, hz.sum (fun j => interval (b + base R j) (R j).size),
      Wiring.base_intervals, hp.size]
  intro f hf t a
  change diagram _ _ (fun k => a (z (i k).1 * Fintype.card A + x (i k).2)) = _
  rw [hv f hf t a]
  refine Prod.ext ?_ ?_
  · funext k
    exact (hp.pin b t a _ _ (hz.lt (o k).1) (hy.lt (o k).2)).symm
  dsimp only
  rw [hz.sum (fun j => (placed (Fintype.card A) R b t a j).2), hp.gates]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
