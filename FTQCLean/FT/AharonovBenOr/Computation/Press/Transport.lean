/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Delivery

/-!
# Transferring the printed programs to every matching installation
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

open Seam CircuitCode.Concise
open TwoBlockSumBoundary.PolynomialFrame.Thirteen (physicalAccuracy physicalAccuracy_transport)

variable {M : Printer G H} {L R : Processor} {j : ℕ} {C : Launch.Cost}
    {z : Seam.Panel H A B} {u : Net G J A B} {l : List (Token H.Symbol)}
    {p : CircuitCode.Wiring H} {a : z.pins → ℕ} {b : z.outputs → ℕ}

variable [DecidableEq I] {f : X → ℕ} {g : Y → ℕ} {v : Rows H I X Y}

omit [DecidableEq I] in
theorem Linked.transfer (h : Linked M L R u j z p a b)
    (ht : FitsTable p.table v f g)
    (i : z.pins ≃ X) (o : z.outputs ≃ Y) (hi : ∀ t, a t = f (i t))
    (ho : ∀ t, b t = g (o t)) :
    (∀ x : Wire A Q, L.applies (T := Q) M.read (query u j) (letters x)
      (symbols ht.first (move Q i (x ∘ z.source)))) ∧
    (∀ y : Wire Y Q, R.applies (T := Q) M.read (query u j) (symbols ht.last y)
      (letters (z.read ((move Q o).symm y)))) := by
  constructor
  · intro x
    rw [← symbols_move h.input ht.first i hi]
    exact h.first x
  intro y
  have hr := h.last ((move Q o).symm y)
  rwa [symbols_move h.output ht.last o ho, Equiv.apply_symm_apply] at hr

theorem transported {i : z.pins ≃ X} {o : z.outputs ≃ Y}
    {b : z.names → ℕ} {c : I → ℕ} (h : Exchange z.rows v i o b c n)
    (hp : Launch.Physical z u μ ε) (x : Wire A Q)
    {O : Type} [Fintype O] [DecidableEq O] (a : Wire B Q → O) :
    physicalAccuracy v (move Q i (x ∘ z.source)) (a ∘ z.read ∘ (move Q o).symm)
      (Entrance.expected u x a) μ ε := by
  apply physicalAccuracy_transport h _ (hp x O a)
  intro y
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
