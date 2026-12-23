/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Coins
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Mass

/-!
# Bound the probability of a failed test on occupied parent labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W Z : Alphabet T} {μ ε η δ : ℝ}
variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] {Ω : Type} [Fintype Ω]
    {U : Finset I} {b : Net W J C F} {u : Net G L A B} {wire : I × Address m r → Option J}
    {t : Chain m w r U} {P : Implementation W Z s}

omit [Fintype J] in
theorem owner_probability [Finite J] {N : Type} [Fintype N] [DecidableEq N]
    (law : FaultRecordLaw N Ω)
    (owner : N → J) (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ strength m w)
    (t : Chain m w r U) (hw : ReuseLE wire 1) :
    (∑ x : Finset N × Ω with (t.coarse wire (x.1.image owner)).Nonempty,
      law.joint x.1 x.2) ≤ amount m w r (Fintype.card I) := by
  let _ := Fintype.ofFinite J
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => strength m w)
    (Draw.push law owner hb)
  let bad (F : Finset J) := (t.coarse wire F).Nonempty
  rw [sum_pairs law (fun F => F.image owner) bad]
  refine le_trans ?_ (t.failure wire hw p (fun _ => le_rfl))
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine le_of_eq (sum_congr rfl fun F _ => ?_)
  change (if bad F then ∑ o, p.joint F o else 0) = ∑ o, if bad F then p.joint F o else 0
  by_cases h : bad F <;> simp [h]

def Respects (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q))
    (u : Net G L A B) (b : Net W J C F) (t : Chain m w r U)
    (wire : I × Address m r → Option J) :=
  ∀ s, t.coarse wire s = ∅ → ∀ M : Device T C F,
    b.Supports (W.intact J) (fun j => decide (j ∈ s)) M →
    bridgeMap E D M.map = u.ideal.map

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
