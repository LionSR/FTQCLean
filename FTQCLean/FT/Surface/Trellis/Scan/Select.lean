/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan

/-!
# Terminal signal and its minimum-weight certificate

At the terminal cut the decoder reads only the zero-carry row.
Choose a minimizing signal from that row. The output is zero if
all of its entries are infinite, so even inconsistent measurements
have a specified causal output. The full correction below is a
mathematical certificate for existing cluster arguments. It is
never needed to compute the signal.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

variable {Q L : Type} {k : ℕ}

def terminal (a : Book Q L k) (x : Word L) := (a (0, x)).val

noncomputable def close (a : Book Q L k) : Word L :=
  let x := least (terminal a)
  if terminal a x ≤ k then x else 0

theorem close_le (a : Book Q L k) (x : Word L) (h : terminal a x ≤ k) :
    terminal a (close a) ≤ terminal a x := by
  have u := least_le (terminal a) x
  rw [close]
  dsimp only
  rw [ite_eq_left (u.trans h)]
  exact u

variable {N : ℕ} {O V : Type} [Fintype Q] [Fintype O] [Fintype V]
    {D : DistProblem (Fin N × Q) O V} (B : Port D L) (y : Word (Fin N × Q))

noncomputable def Port.read : Word L := close (B.scan (Fintype.card V) y N)

noncomputable def Port.price :=
  terminal (B.scan (Fintype.card V) y N) (B.read y)

theorem Port.cheaper {f : Word V} (h : D.H *ᵥ f = y) :
    B.price y ≤ hammingNorm f := by
  have l := B.lower (k := Fintype.card V) (B.complete.mpr h)
  rw [Port.key, row_end] at l
  have e : hammingNorm f ≤ Fintype.card V := card_le_univ _
  exact (close_le _ (B.signal f) (l.trans e)).trans l

theorem Port.finite (h : B.price y ≤ Fintype.card V) :
    ∃ f, D.H *ᵥ f = y ∧ B.signal f = B.read y ∧ B.price y = hammingNorm f := by
  obtain ⟨f, ready, e, q⟩ := B.attained (i := N) (k := Fintype.card V)
    (y := y) (0, B.read y) h
  exact ⟨f, B.complete.mp ready, congrArg Prod.snd e, q⟩

theorem Port.overflow (h : ¬ B.price y ≤ Fintype.card V) : B.read y = 0 := by
  let a := B.scan (Fintype.card V) y N
  by_cases e : terminal a (least (terminal a)) ≤ Fintype.card V
  · exact (h ((close_le a _ e).trans e)).elim
  change close a = 0
  simp only [close, e, ↓reduceIte]

noncomputable def Port.decoder : Decoder D where
  decode z := if h : B.price z ≤ Fintype.card V then (B.finite z h).choose else 0

theorem Port.projection : B.signal (B.decoder.decode y) = B.read y := by
  simp only [Port.decoder]
  split
  · rename_i h
    exact (B.finite y h).choose_spec.2.1
  rename_i h
  rw [map_zero, B.overflow y h]

theorem Port.minimum : B.decoder.IsMinWeight := by
  have ok (f : Word V) : B.price (D.H *ᵥ f) ≤ Fintype.card V :=
    (B.cheaper _ rfl).trans (card_le_univ _)
  constructor
  · intro f
    simp only [Port.decoder, dite_eq_left (ok f)]
    exact (B.finite _ (ok f)).choose_spec.1
  intro f e h
  simp only [Port.decoder, dite_eq_left (ok f)]
  rw [← (B.finite _ (ok f)).choose_spec.2.2]
  exact B.cheaper _ h

end SurfaceComputation.Frontier
