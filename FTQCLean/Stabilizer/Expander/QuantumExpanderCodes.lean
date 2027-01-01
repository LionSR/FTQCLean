/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.ExpanderCodes
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# Quantum expander codes: distance from expansion

The hypergraph product of two parity-check matrices whose Tanner graphs expand on both sides is a
quantum LDPC code whose distance is bounded below by the expansion range
(`CSSCode.natCast_le_distance_hgp_of_expander`): if every nonempty set of at most `t` bits of
`H₁`, `H₂`, `H₁ᵀ` and `H₂ᵀ` has more than `c |S| / 2` neighbours (`c` bounding the bit degrees),
the code `CSSCode.hgp H₁ H₂` has distance at least `t + 1`. Each classical distance is bounded by
the unique-neighbour argument (`ExpanderCode.natCast_le_minDist`), and the quantum distance by the
Tillich–Zémor bound (`CSSCode.min_minDist_le_distance_hgp`).

Source: J.-P. Tillich and G. Zémor, arXiv:0903.0566, Theorem 15; A. Leverrier, J.-P. Tillich and
G. Zémor, *Quantum expander codes*, FOCS 2015, arXiv:1504.00822, Section 3.
-/

open Finset Matrix

namespace ExpanderCode

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The Tanner graph of `H` has bit degrees at most `c` and every nonempty set `S` of at most `t`
bits has more than `c |S| / 2` neighbours. -/
def IsUniqueExpander (H : Matrix κ ι F2) (c t : ℕ) : Prop :=
  (∀ j, colDeg H j ≤ c) ∧
    ∀ S : Finset ι, S.Nonempty → S.card ≤ t → c * S.card < 2 * (nbr H S).card

theorem IsUniqueExpander.natCast_le_minDist {H : Matrix κ ι F2} {c t : ℕ}
    (h : IsUniqueExpander H c t) :
    ((t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (ι → F2)) :=
  ExpanderCode.natCast_le_minDist H h.1 h.2

omit [Fintype ι] in
/-- Expansion with ratio above `3 / 4` (the Sipser–Spielman decoding hypothesis) implies unique
expansion. -/
theorem isUniqueExpander_of_expansion {H : Matrix κ ι F2} {c t : ℕ} (hcol : ∀ j, colDeg H j ≤ c)
    (hexp : ∀ S : Finset ι, S.Nonempty → S.card ≤ t → 3 * c * S.card < 4 * (nbr H S).card) :
    IsUniqueExpander H c t := by
  refine ⟨hcol, fun S hS hSt => ?_⟩
  have := hexp S hS hSt
  have : 3 * c * S.card = 3 * (c * S.card) := by ring
  omega

end ExpanderCode

namespace CSSCode

open ExpanderCode

/-- **Quantum expander codes have large distance.** If `H₁`, `H₂`, `H₁ᵀ`, `H₂ᵀ` are unique
expanders up to size `t`, the hypergraph product `CSSCode.hgp H₁ H₂` has distance at least
`t + 1`. -/
theorem natCast_le_distance_hgp_of_expander {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {t c₁ c₂ c₃ c₄ : ℕ}
    (h₁ : IsUniqueExpander H₁ c₁ t) (h₂ : IsUniqueExpander H₂ c₂ t)
    (h₃ : IsUniqueExpander H₁ᵀ c₃ t) (h₄ : IsUniqueExpander H₂ᵀ c₄ t) :
    ((t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.hgp H₁ H₂).toStabCode.distance :=
  le_trans (le_min (le_min h₁.natCast_le_minDist h₂.natCast_le_minDist)
    (le_min h₃.natCast_le_minDist h₄.natCast_le_minDist))
    (CSSCode.min_minDist_le_distance_hgp H₁ H₂)

/-- The symmetric case: if `H` and `Hᵀ` are unique expanders up to size `t`, the hypergraph product
`CSSCode.hgp H H` has distance at least `t + 1`. -/
theorem natCast_le_distance_hgp_self_of_expander {r n : Type*} [Fintype r] [Fintype n]
    [DecidableEq r] [DecidableEq n] {H : Matrix r n F2} {t c c' : ℕ}
    (h : IsUniqueExpander H c t) (hT : IsUniqueExpander Hᵀ c' t) :
    ((t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.hgp H H).toStabCode.distance :=
  natCast_le_distance_hgp_of_expander h h hT hT

end CSSCode
