/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsSim

/-!
# The noisy simulation with attempts

The noisy circuit of `FT(D)` with attempts (`CSSTower.SelectCircuit.noisy` of
`AGP.Compile.ftN`) has, at every realization, the outcome distribution of `FT(D)` with one attempt
per ancilla at the faults of the attempts used (`AGP.Compile.noisy_out_ftN`): the tape of the
attempts used is uniform when the whole tape is. Its locations are the sites with attempts
(`PSWiring.SN`) and the placeholders; adversarial local stochastic noise restricted to the first
summand of its locations is again adversarial local stochastic noise with the same rates and the
same outcome distribution (`AdvNoise.toLeft`, `AdvNoise.out_toLeft`), so that the placeholders,
which no witness family contains, play no part in the threshold argument.

## Main definitions

* `AdvNoise.toLeft`: adversarial noise restricted to the first summand of the locations.

## Main statements

* `AGP.Compile.noisy_out_ftN`: **the outcome distribution of a realization of `FT(D)` with
  attempts is that of `FT(D)` at the faults of the attempts used**.
* `AdvNoise.out_toLeft`, `AdvNoise.rate_toLeft`: the restriction has the same outcome distribution
  and the same rates.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Sections 14.1,
14.5.2.
-/

namespace AdvNoise

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {Out : Type*} [Fintype Out]
  {I : Type*} [Fintype I] {N : NoisyCircuit (α ⊕ β) Out} {N' : NoisyCircuit α Out}

/-- **Adversarial noise restricted to the first summand of the locations**: the same hidden
variable and weights, the faulty locations of the first summand, a realization `res r` of `N'`
for every realization `r` of `N`, and the rates of the first summand. It is local stochastic
with these rates (Gottesman, Section 14.1): all locations of `S` are faulty exactly when all
locations of `S` in the first summand are. -/
def toLeft (res : ∀ {Φ : Finset (α ⊕ β)}, N.Real Φ → N'.Real Φ.toLeft) (ν : AdvNoise N I) :
    AdvNoise N' I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path i := (ν.path i).toLeft
  real i := res (ν.real i)
  rate a := ν.rate (Sum.inl a)
  sum_superset_le S := by
    have hS := ν.sum_superset_le (S.disjSum ∅)
    rw [Finset.prod_disjSum, Finset.prod_empty, mul_one] at hS
    refine le_trans (le_of_eq ?_) hS
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hs l hl
      rcases l with a | b
      · exact Finset.mem_toLeft.mp (hs (by simpa using hl))
      · simp at hl
    · intro hs a ha
      exact Finset.mem_toLeft.mpr (hs (by simpa using ha))

theorem rate_toLeft (res : ∀ {Φ : Finset (α ⊕ β)}, N.Real Φ → N'.Real Φ.toLeft)
    (ν : AdvNoise N I) (a : α) : (ν.toLeft res).rate a = ν.rate (Sum.inl a) :=
  rfl

/-- **The restriction has the same outcome distribution** when every realization keeps its
outcome distribution. -/
theorem out_toLeft (res : ∀ {Φ : Finset (α ⊕ β)}, N.Real Φ → N'.Real Φ.toLeft)
    (hres : ∀ {Φ : Finset (α ⊕ β)} (r : N.Real Φ), N'.out (res r) = N.out r)
    (ν : AdvNoise N I) : (ν.toLeft res).out = ν.out := by
  funext x
  simp only [AdvNoise.out, toLeft, hres]

end AdvNoise

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit PSt)

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- The tape of the sites of `FT(D)` read at the attempts used. -/
def tapeU (u : AInst D.prog → Fin (M + 1)) :
    ((ftN D zf M).L → Bool) →+ ((ftS D zf).L → Bool) where
  toFun ω := pullU (D := D) u ω
  map_zero' := rfl
  map_add' _ _ := rfl

theorem tapeU_surjective (u : AInst D.prog → Fin (M + 1)) :
    Function.Surjective (tapeU (zf := zf) u) :=
  (labU_injective u).surjective_comp_right

variable [Fintype Out] [DecidableEq Out]

/-- **The outcome distribution of a realization of `FT(D)` with attempts is that of `FT(D)` at
the faults of the attempts used** (AGP §8.3): the tape of the attempts used is uniform. -/
theorem noisy_out_ftN {Φ : Finset (ftN D zf M).L} (F : (ftN D zf M).noisy.Real Φ) :
    (ftN D zf M).noisy.out F =
      CSSTower.lawOf ((ftS D zf).outcome (pullU (D := D) (usedU zf M F.val) F.val)) := by
  rw [SelectCircuit.noisy_out]
  have e : (ftN D zf M).outcome F.val = fun ω =>
      (ftS D zf).outcome (pullU (D := D) (usedU zf M F.val) F.val)
        (tapeU (zf := zf) (usedU zf M F.val) ω + (0 : (ftS D zf).L → Bool)) := by
    funext ω
    rw [add_zero]
    exact outcome_ftN F.val ω
  rw [e]
  exact CSSTower.lawOf_comp_add (tapeU (zf := zf) (usedU zf M F.val)) (tapeU_surjective _) 0 _

end Compile

end AGP
