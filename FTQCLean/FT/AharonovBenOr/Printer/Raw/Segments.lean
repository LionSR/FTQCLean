/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Concatenate
import FTQCLean.FT.AharonovBenOr.Printer.File.Lists

/-!
# A fixed number of input digits and a variable number of protected sites
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def segments (l : ℕ → List (Token E)) (k : ℕ) : ℕ → List (Token E)
  | 0 => repeatFile k (l 0)
  | n + 1 => repeatFile k (l 0) ++ segments (fun i => l (1 + i)) k n ++ [adjacent]

theorem segments_fast (b : E → Bits) (l : ℕ → List (Token E)) (n : ℕ) :
    Fast unary (file b) (fun k => segments l k n) := by
  induction n generalizing l with
  | zero => exact repeat_fast b (l 0)
  | succ n ih =>
    exact Fast₂.append.comp (Fast₂.append.comp (repeat_fast _ (l 0))
      (ih fun i => l (1 + i))) (Fast.const _)

theorem flexible_repeat (b : E → Bits) :
    Fast₂ unary (file b) (file b) (fun k l => repeatFile k l) := by
  apply Fast₂.mk
  have hc := (fixed_copies unary 0).comp
    (Fast.fst (a := unary) (b := file b))
  have ho : Fast₂ (both unary (file b)) unary (file b) (fun x _ => x.2) :=
    Fast₂.mk (Fast.snd.comp Fast.fst)
  have hl := hc.flatMap ho
  refine Fast₂.append.comp (hl.of_eq ?_) ((fixed_copies _ adjacent).comp
    (Fast.pred.comp Fast.fst))
  rintro ⟨k, l⟩
  change (List.replicate k 0).flatMap (fun _ : ℕ => l) = (List.replicate k l).flatten
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, List.flatten_cons, ih]

namespace Wiring

variable {p q : Wiring G} {R : ℕ → Wiring G} {h b k : ℕ}

theorem Band.uniform (hi : p.inputs = w) (ho : p.outputs = d)
    (ht : p.ticks = h) (k : ℕ) :
    Band w d h (fun _ => p) (k + 1) (p.copies k) := by
  have h0 := Band.first (R := fun _ => p) hi ho ht
  simpa only [Nat.mul_one] using h0.repeat (fun _ => rfl) k

theorem Band.block (hi : (R 0).inputs = w) (ho : (R 0).outputs = d)
    (ht : (R 0).ticks = h) (k : ℕ) :
    Band w d h (fun i => R (i / (k + 1))) (k + 1) ((R 0).copies k) :=
  (Band.uniform hi ho ht k).congr fun _ hv => congrArg R (Nat.div_eq_of_lt hv).symm

theorem Band.segments {l : ℕ → List (Token G.Symbol)} (hp : ∀ i, (R i).Parses (l i))
    (hi : ∀ i, (R i).inputs = w) (ho : ∀ i, (R i).outputs = d)
    (ht : ∀ i, (R i).ticks = h) (k n : ℕ) :
    ∃ p : Wiring G, p.Parses (CircuitCode.segments l (k + 1) n) ∧
      Band w d h (fun i => R (i / (k + 1))) ((n + 1) * (k + 1)) p := by
  have aux (R : ℕ → Wiring G) (i : ℕ) :
      R (1 + i / (k + 1)) = R ((k + 1 + i) / (k + 1)) := by
    rw [Nat.add_comm (k + 1) i, Nat.add_div_right _ (by omega), Nat.add_comm]
  induction n generalizing l R with
  | zero =>
    rw [zero_add, one_mul]
    exact ⟨_, (hp 0).copies k, Band.block (hi 0) (ho 0) (ht 0) k⟩
  | succ n ih =>
    obtain ⟨p, ha, hb⟩ := ih (R := fun i => R (1 + i)) (l := fun i => l (1 + i))
      (fun _ => hp _) (fun _ => hi _) (fun _ => ho _) (fun _ => ht _)
    rw [Nat.succ_mul, Nat.add_comm _ (k + 1)]
    exact ⟨_, ((hp 0).copies k).par ha, (Band.block (hi 0) (ho 0) (ht 0) k).join
      (hb.congr fun i _ => aux R i)⟩

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
