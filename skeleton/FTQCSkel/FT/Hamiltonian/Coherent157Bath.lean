/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Coherent157Complete

/-!
# Lemma 15.7: the decoder with a bath, and the Hamiltonian model

The decoder of `QHam.exists_decoder_runSpanC` acts on the amplitude vectors of the
configurations; this file lets it act on the states of configurations and bath
(`QHam.liftH`), shows that the lift is an isometry preserving the distribution of the decoded
record, and states Gottesman's Lemma 15.7, eq. (15.63), in the form of the item: the decoder
sends `QCoh.runSpan (QHam.ftW E σ) Φ` into the fault runs of `E` on the bad locations of `Φ`
tensored with junk and bath, and the operator `W' Ω` of a Hamiltonian model on the simulation
(`QHam.levelW`) applied to the initial state into the fault runs of `E` on `Ω`.

## Main definitions

* `QHam.liftH`: a linear map of amplitude vectors acting on states with a bath.
* `QHam.slicesH`: the states of configurations, junk and bath spanned by products of a vector
  with slices in a subspace and a bath vector.

## Main statements

* `QHam.norm_liftH`, `QHam.outDistQ_liftH`: the lift of a record decoder is an isometry and
  preserves the distribution of the record.
* `QHam.exists_decoder_runSpan`: Lemma 15.7, eq. (15.63), for `QCoh.runSpan`.
* `QHam.HamModel.exists_decoder_levelW`: the same for the operators `W' Ω` of a model.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Lift

variable {X Y J Rc : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype J]

/-- **A linear map of amplitude vectors acting on states with a bath**: the map tensored with
the identity of the bath. -/
noncomputable def liftH (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (Ψ : StateSp X H) : StateSp Y H :=
  WithLp.toLp 2 fun y => ∑ x, D (Pi.single x 1) y • Ψ x

/-- **The states spanned by the products of a vector with slices in `F` and a bath vector.** -/
def slicesH (J : Type) (F : Submodule ℂ (Y → ℂ)) : Submodule ℂ (StateSp (Y × J) H) :=
  Submodule.span ℂ {w | ∃ ζ ∈ slices J F, ∃ h : H, w = tensV ζ h}

-- SKEL unit=g15.lc_bath size=S route=ξ = ∑ x, ξ x • Pi.single x 1, map_sum, sum_smul
omit [Fintype Y] in
/-- The lift on a product of an amplitude vector and a bath vector. -/
theorem liftH_tensV (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (ξ : X → ℂ) (h : H) :
    liftH D (tensV ξ h) = tensV (D ξ) h := by
  sorry

-- SKEL unit=g15.lc_bath size=S route=componentwise, smul_add, sum_add_distrib
omit [Fintype Y] in
/-- The lift is additive. -/
theorem liftH_add (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (Ψ Ψ' : StateSp X H) :
    liftH D (Ψ + Ψ') = liftH D Ψ + liftH D Ψ' := by
  sorry

-- SKEL unit=g15.lc_bath size=S route=componentwise, smul_comm, smul_sum
omit [Fintype Y] in
/-- The lift is homogeneous. -/
theorem liftH_smul (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (c : ℂ) (Ψ : StateSp X H) :
    liftH D (c • Ψ) = c • liftH D Ψ := by
  sorry

-- SKEL unit=g15.lc_bath size=M route=norm squared as a double sum; Gram identity at point masses
/-- **The lift of an isometry of amplitude vectors is an isometry.** -/
theorem norm_liftH (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (hD : ∀ ξ ξ' : X → ℂ, ∑ q, star (D ξ q) * D ξ' q = ∑ p, star (ξ p) * ξ' p)
    (Ψ : StateSp X H) : ‖liftH D Ψ‖ = ‖Ψ‖ := by
  sorry

-- SKEL unit=g15.lc_bath size=M route=D maps sector to sector; norm_liftH on a sector
/-- **The lift of a record decoder preserves the distribution of the record.** -/
theorem outDistQ_liftH [DecidableEq Rc] {f : X → Rc} {g : Y → Rc}
    {D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)} (hD : IsRecDecoder f g D) (Ψ : StateSp X H) (o : Rc) :
    outDistQ (fun q : Y × J => g q.1) (liftH D Ψ) o = outDistQ f Ψ o := by
  sorry

-- SKEL unit=g15.lc_bath size=S route=span_induction with liftH_tensV, liftH_add, liftH_smul
omit [Fintype Y] [Fintype J] in
/-- The lift of a map sending `R` into the vectors with slices in `F` sends the products of `R`
and the bath into the products of these vectors and the bath. -/
theorem liftH_mem_slicesH {D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)} {R : Submodule ℂ (X → ℂ)}
    {F : Submodule ℂ (Y → ℂ)} (hD : ∀ ξ ∈ R, D ξ ∈ slices J F) {v : StateSp X H}
    (hv : v ∈ Submodule.span ℂ {w : StateSp X H | ∃ ξ ∈ R, ∃ h : H, w = tensV ξ h}) :
    liftH D v ∈ slicesH (H := H) J F := by
  sorry

end Lift

-- SKEL unit=g15.lc_bath size=S route=exists_decoder_runSpanC, liftH_mem_slicesH
/-- **Lemma 15.7, eq. (15.63), the ideal operation outside `Ω`, with a decoder depending on
`Ω`.** For every set `Ω` of locations of `E` there is a record decoder `Dec` whose lift sends,
for every fault path `Φ` of the simulation with bad locations in `Ω`, the fault runs of the
simulation on `Φ` with a bath into the fault runs of `E` on `Ω` with junk and bath. -/
theorem exists_decoder_runSpan (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) (Ω : Finset E.L) :
    ∃ Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ]
        (Cfg E.L E.Q × Cfg (ftW E σ).L (ftW E σ).Q → ℂ),
      IsRecDecoder (decR E σ) (fun q : Cfg E.L E.Q => regRec E.prog q.1) Dec ∧
        ∀ Φ : Finset (ftW E σ).L, badW E σ Φ ⊆ Ω →
          ∀ v ∈ runSpan (H := H) (ftW E σ) Φ (ftW E σ).prog,
            liftH Dec v ∈ slicesH (H := H) _ (runSpanC E Ω) := by
  sorry

-- SKEL unit=g15.lc_bath size=S route=W_mem_runSpan, exists_decoder_runSpan, liftH_add
/-- **Lemma 15.7, eq. (15.63), for a Hamiltonian model on one level of the simulation**: for
every set `Ω` of locations of `E` there is a record decoder whose lift sends the operator
`W' Ω` applied to the initial state into the fault runs of `E` on `Ω` with junk and bath. -/
theorem HamModel.exists_decoder_levelW (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {r : ℕ}
    (M : HamModel (ftW E σ) H r) (h₀ : H) (Ω : Finset E.L) :
    ∃ Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ]
        (Cfg E.L E.Q × Cfg (ftW E σ).L (ftW E σ).Q → ℂ),
      IsRecDecoder (decR E σ) (fun q : Cfg E.L E.Q => regRec E.prog q.1) Dec ∧
        liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω) ∈
          slicesH (H := H) _ (runSpanC E Ω) := by
  sorry

end QHam
