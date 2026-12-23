/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Words

/-!
# Polynomial terminal running time relative to the circuit request alone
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

open Turing

/-- This capacity is computed from the actual installed block size and
reader depth. The bound is relative to the circuit request even when
the terminal program receives the whole physical readout. -/
theorem processor (T : Ports) {E : Type} (a : E → Bits)
    {cap : Request E → ℕ} (hc : Bound (length (input a)) cap)
    {f : Request E × List T → List T} (h : Fast (wordInput T a) (lists (letterCode T)) f) :
    ∃ P : Processor, ∀ p (s : List T), s.length ≤ cap p →
      P.applies (T := T) a p s (f (p, s)) := by
  have hd := (Bound.affine (length (input a)) 2 1).add
    ((hc.mul (Bound.const _ (stride (letterCode T)))).succ)
  obtain ⟨q, hq⟩ := hd
  obtain ⟨_, M, _, ⟨r, hr⟩, hf⟩ := h
  refine ⟨⟨M, r.comp q + 1⟩, ?_⟩
  intro p s hs
  have hk : (wordInput T a (p, s)).length ≤ q.eval (input a p).length := by
    rw [wordInput, both, pair_length]
    apply le_trans _ (hq p)
    exact Nat.add_le_add_left ((list_bound _ _).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ hs))) _
  unfold Processor.applies
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
  exact ((hf (p, s) []).mono ((hr _).trans (monotone_eval r hk))).finish

def levels (w d k : ℕ) (u : Request G.Symbol) :=
  height w d k u.1.1 (count u.2)

theorem levels_fast (a : G.Symbol → Bits) (w d k : ℕ) :
    Fast (input a) unary (levels (G := G) w d k) ∧
    Bound (length (input a)) (fun p => 2 ^ levels (G := G) w d k p) := by
  have ha : Fast (input a) unary (fun u => u.1.1) := Fast.fst.comp Fast.fst
  have hv := size_fast_at (G := G) k a
  exact ⟨rounds_fast _ ha hv, rounds_bound _ ha hv⟩

theorem levels_query (w d k j : ℕ) (u : Net G J A B) :
    levels (G := G) w d k (query u j) = height w d k j u.events.length := by
  rw [levels, query, count_encode]

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
