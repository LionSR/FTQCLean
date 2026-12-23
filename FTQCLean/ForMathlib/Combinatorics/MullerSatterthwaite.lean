/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.GibbardSatterthwaite

/-!
# The Muller–Satterthwaite theorem

A social choice function `f : (N → Pref A) → A` on strict preferences is **Maskin monotone**
if, whenever `a` wins at `π` and no voter lowers `a` relative to any alternative when passing to
`π'`, `a` still wins at `π'`.

* `MullerSatterthwaite.strategyProof_of_maskinMonotone`: on the full domain of strict
  preferences, Maskin monotonicity implies strategy-proofness (if a voter could profit by
  reporting `P'`, lifting the profitable outcome `b` to the top of her true ranking makes both
  `b` and the truthful outcome win, by monotonicity from either profile).
* `MullerSatterthwaite.strategyProof_iff_maskinMonotone`: the two notions coincide (the other
  direction is `GibbardSatterthwaite.monotone`).
* `MullerSatterthwaite.muller_satterthwaite`: **with at least three alternatives every onto,
  Maskin monotone social choice function is dictatorial.**

## References

* E. Muller and M. A. Satterthwaite, *The equivalence of strong positive association and
  strategy-proofness*, J. Econ. Theory 14 (1977).
-/

open ArrowTheorem GibbardSatterthwaite

namespace MullerSatterthwaite

variable {A N : Type*} [DecidableEq N] {f : (N → Pref A) → A}

/-- Maskin monotonicity. -/
def MaskinMonotone (f : (N → Pref A) → A) : Prop :=
  ∀ π π' a, f π = a → (∀ i x, Prefers (π i) a x → Prefers (π' i) a x) → f π' = a

omit [DecidableEq N] in
lemma prefers_irrefl (P : Pref A) (x : A) : ¬ Prefers P x x := lt_irrefl _

variable [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
/-- Maskin monotonicity implies strategy-proofness. -/
theorem strategyProof_of_maskinMonotone [Finite A] (hm : MaskinMonotone f) : StrategyProof f := by
  classical
  have := Fintype.ofFinite A
  intro π i P' h
  set a := f π
  set b := f (Function.update π i P') with hb
  have hab : a ≠ b := fun e => prefers_irrefl _ _ (e ▸ h)
  set σ := Function.update π i (moveTop (π i) b) with hσ
  have h1 : f σ = b := hm _ σ b hb.symm fun k x hx => by
    by_cases hk : k = i
    · subst hk
      have hxb : x ≠ b := fun e => prefers_irrefl _ _ (e ▸ hx)
      rw [hσ, Function.update_self]
      exact isTop_moveTop _ _ x hxb
    · rw [hσ, Function.update_of_ne hk]
      rw [Function.update_of_ne hk] at hx
      exact hx
  have h2 : f σ = a := hm π σ a rfl fun k x hx => by
    by_cases hk : k = i
    · subst hk
      have hxb : x ≠ b := fun e => prefers_asymm h (e ▸ hx)
      rw [hσ, Function.update_self]
      exact (prefers_setVal hab hxb).mpr hx
    · rw [hσ, Function.update_of_ne hk]
      exact hx
  exact hab (h2.symm.trans h1)

omit [Fintype A] [DecidableEq A] in
/-- On strict preferences, strategy-proofness and Maskin monotonicity coincide. -/
theorem strategyProof_iff_maskinMonotone [Finite A] [Finite N] :
    StrategyProof f ↔ MaskinMonotone f :=
  ⟨fun hsp _ _ _ ha h => monotone hsp ha h, strategyProof_of_maskinMonotone⟩

omit [DecidableEq A] [DecidableEq N] in
/-- **Muller–Satterthwaite theorem.** With at least three alternatives, every onto, Maskin
monotone social choice function is dictatorial. -/
theorem muller_satterthwaite [Finite N] (h3 : 3 ≤ Fintype.card A) (hm : MaskinMonotone f)
    (hon : Function.Surjective f) : ∃ d, ∀ π x, x ≠ f π → Prefers (π d) (f π) x := by
  classical
  exact gibbard_satterthwaite h3 (strategyProof_of_maskinMonotone hm) hon

end MullerSatterthwaite
