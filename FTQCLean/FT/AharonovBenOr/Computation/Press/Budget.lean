/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Allocation
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Compiler
import FTQCLean.FT.AharonovBenOr.Printer.File.Request

/-!
# Converting all five resource bounds back to the original input size and tolerance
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

open Entrance

def charge (c k : ℕ) (P : Polylog) := Launch.enlarge k (raiseCharge c P)

theorem charge_le (c k : ℕ) (P : Polylog) (hn : 0 < n) (hp : Precision s ε) :
    P.cost n (reserve c s (Launch.volume k n)) ≤ (charge c k P).cost n ε := by
  let v := Launch.volume k n
  let e := reserve c s v
  have he : 0 < e := reserve_pos _ _ _
  have hv : n ≤ v := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hp' : 0 ≤ logSize n e := by
    linarith [digits_scale hn he, digits_one n (min e 1)]
  have hh : logSize n e ≤ logSize v e :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hv) (by positivity))
  have hl : P.cost n e ≤ P.cost v e :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp' hh _) P.pos.le
  exact hl.trans ((charge_bound c P (hn.trans_le hv) hp.positive hp.efficient).trans
    (Launch.larger _ k hn hp.positive))

def prices (c k : ℕ) (C : Launch.Cost) : Launch.Cost :=
  ⟨⟨charge c k C.program.space, charge c k C.program.time, charge c k C.program.size⟩,
    charge c k C.input, charge c k C.output⟩

theorem charge_total {c k : ℕ} {u : Net G J A B} {z : Seam.Panel H A B}
    {C : Launch.Cost} (hp : Precision s ε)
    (h : C.Holds u z (reserve c s (Launch.volume k u.events.length))) :
    (prices c k C).Holds u z ε := by
  have hh := fun P => charge_le c k P u.events_pos hp
  obtain ⟨ho, ht, ⟨hS, hT, hV⟩, hi, he⟩ := h
  exact ⟨ho, ht, ⟨hS.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity)),
    hT.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity)),
    hV.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity))⟩,
    hi.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity)),
    he.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity))⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
