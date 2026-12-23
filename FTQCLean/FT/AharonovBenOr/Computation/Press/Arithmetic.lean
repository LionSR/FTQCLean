/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Ingress
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Quotient

/-!
# Variable radix addresses and port permutations on four Boolean stacks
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

theorem divide_fast : Fast₂ unary unary unary (fun x d => x / d) := by
  let f (z : ℕ × ℕ) (p : ℕ × ℕ) := if decide (z.2 = 0) then 0
    else if decide ((p.2 + 1) * z.2 ≤ p.1 + 1) then p.2 + 1 else p.2
  have h : Fast₂ (both unary unary) (both unary unary) unary f :=
    (Fast.isZero.comp (Fast.snd.comp Fast.fst)).cond (Fast.const 0)
      ((Fast₂.le.comp (Fast₂.mul.comp (Fast.succ.comp (Fast.snd.comp Fast.snd))
        (Fast.snd.comp Fast.fst)) (Fast.succ.comp (Fast.fst.comp Fast.snd))).cond
          (Fast.succ.comp (Fast.snd.comp Fast.snd)) (Fast.snd.comp Fast.snd))
  have hi : Fast (both unary unary) unary Prod.fst := Fast.fst
  have hz : Fast (both unary unary) unary fun z => 0 / z.2 := by
    simpa using (Fast.const (a := both unary unary) (b := unary) 0)
  refine Fast.recurse (s := fun z i => i / z.2) hi hz h ?_ hi.size ?_
  · intro p i _
    by_cases he : p.2 = 0
    · simp [f, he]
    simpa only [f, decide_eq_true_eq, he, ite_false] using
      quotient_step (Nat.pos_of_ne_zero he) i
  intro p i hi
  simp only [unary_length]
  exact (Nat.div_le_self _ _).trans hi

theorem remain_fast : Fast₂ unary unary unary (fun x d => x % d) := by
  apply (Fast₂.sub.comp Fast.fst (Fast₂.mul.comp divide_fast Fast.snd)).of_eq
  intro p
  exact Nat.mod_eq_sub_div_mul.symm

theorem positions_route {a b : A → ℕ} (h : Numbering (A := A) a) (f : ℕ → ℕ)
    (n : ℕ) (hn : Fintype.card A = n) (he : ∀ i, f (a i) = b i) :
    RouteFor (A := A) a b ((List.range n).map f) := by
  refine ⟨h, by rw [List.length_map, List.length_range, hn], fun i => ?_⟩
  have hi := (h.lt i).trans_eq hn
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, he]

theorem permutation_fast {D E : Type} {a : D → Bits} (b : E → Bits)
    {p q : D → List ℕ} (hp : Fast a (lists unary) p) (hq : Fast a (lists unary) q) :
    Fast a (file b) (fun d => [permute (p d) (q d)]) :=
  single_fast ((Fast.inr routeCode).comp ((Fast.const 2).pair (hp.pair hq)))

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
