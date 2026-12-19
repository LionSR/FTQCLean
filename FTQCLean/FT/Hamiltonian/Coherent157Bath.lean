/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent157Complete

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

omit [CompleteSpace H] [Fintype Y] in
/-- The component of the lift at `y`. -/
theorem liftH_apply (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (Ψ : StateSp X H) (y : Y) :
    liftH D Ψ y = ∑ x, D (Pi.single x 1) y • Ψ x :=
  rfl

omit [Fintype Y] in
/-- A linear map of amplitude vectors is determined by its values at the point masses. -/
theorem map_eq_sum_smul_single (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (ξ : X → ℂ) :
    D ξ = ∑ x, ξ x • D (Pi.single x 1) := by
  conv_lhs => rw [← Finset.univ_sum_single ξ]
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

omit [CompleteSpace H] [Fintype Y] in
/-- The lift on a product of an amplitude vector and a bath vector. -/
theorem liftH_tensV (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (ξ : X → ℂ) (h : H) :
    liftH D (tensV ξ h) = tensV (D ξ) h := by
  ext y
  rw [liftH_apply, tensV_apply, map_eq_sum_smul_single D ξ, Finset.sum_apply, sum_smul]
  refine sum_congr rfl fun x _ => ?_
  rw [tensV_apply, Pi.smul_apply, smul_eq_mul, mul_smul, smul_comm]

omit [CompleteSpace H] [Fintype Y] in
/-- The lift is additive. -/
theorem liftH_add (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (Ψ Ψ' : StateSp X H) :
    liftH D (Ψ + Ψ') = liftH D Ψ + liftH D Ψ' := by
  ext y
  simp only [liftH_apply, PiLp.add_apply, smul_add, sum_add_distrib]

omit [CompleteSpace H] [Fintype Y] in
/-- The lift is homogeneous. -/
theorem liftH_smul (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (c : ℂ) (Ψ : StateSp X H) :
    liftH D (c • Ψ) = c • liftH D Ψ := by
  ext y
  simp only [liftH_apply, PiLp.smul_apply, smul_sum, smul_comm c]

omit [CompleteSpace H] [Fintype Y] in
/-- The lift of the zero state is zero. -/
theorem liftH_zero (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) : liftH D (0 : StateSp X H) = 0 := by
  simpa using liftH_smul D 0 (0 : StateSp X H)

omit [CompleteSpace H] in
/-- **The lift of an isometry of amplitude vectors preserves the inner product.** -/
theorem inner_liftH (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (hD : ∀ ξ ξ' : X → ℂ, ∑ q, star (D ξ q) * D ξ' q = ∑ p, star (ξ p) * ξ' p)
    (Ψ Ψ' : StateSp X H) : inner ℂ (liftH D Ψ) (liftH D Ψ') = inner ℂ Ψ Ψ' := by
  have hG : ∀ x x' : X, ∑ y, star (D (Pi.single x 1) y) * D (Pi.single x' 1) y =
      if x' = x then 1 else 0 := fun x x' => by
    rw [hD]
    simp [Pi.single_apply]
  simp only [PiLp.inner_apply, liftH_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  calc
    _ = ∑ x', ∑ x, (∑ y, star (D (Pi.single x 1) y) * D (Pi.single x' 1) y) *
        inner ℂ (Ψ x) (Ψ' x') := by
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x' _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [starRingEnd_apply]
      ring
    _ = _ := by simp only [hG, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

omit [CompleteSpace H] in
/-- **The lift of an isometry of amplitude vectors is an isometry.** -/
theorem norm_liftH (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (hD : ∀ ξ ξ' : X → ℂ, ∑ q, star (D ξ q) * D ξ' q = ∑ p, star (ξ p) * ξ' p)
    (Ψ : StateSp X H) : ‖liftH D Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_liftH D hD]

omit [CompleteSpace H] in
/-- **The lift of a record decoder preserves the distribution of the record.** -/
theorem outDistQ_liftH [DecidableEq Rc] {f : X → Rc} {g : Y → Rc}
    {D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)} (hD : IsRecDecoder f g D) (Ψ : StateSp X H) (o : Rc) :
    outDistQ (fun q : Y × J => g q.1) (liftH D Ψ) o = outDistQ f Ψ o := by
  have hz : ∀ x q, f x ≠ g q.1 → D (Pi.single x 1) q = 0 := fun x q h =>
    not_not.mp fun h' => h (hD.2 x q h').symm
  set Ψo : StateSp X H := WithLp.toLp 2 fun x => if f x = o then Ψ x else 0 with hΨo
  have ha : ∀ q : Y × J, g q.1 = o → liftH D Ψ q = liftH D Ψo q := fun q hq => by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : f x = o
    · simp [hΨo, hx]
    · rw [hz x q (by rwa [hq]), zero_smul, zero_smul]
  have hb : ∀ q : Y × J, ‖liftH D Ψo q‖ ^ 2 ≠ 0 → g q.1 = o := fun q hq => by
    by_contra hne
    refine hq ?_
    rw [liftH_apply, sum_eq_zero fun x _ => ?_, norm_zero, zero_pow two_ne_zero]
    by_cases hx : f x = o
    · rw [hz x q (by rw [hx]; exact Ne.symm hne), zero_smul]
    · simp [hΨo, hx]
  unfold outDistQ
  rw [sum_congr rfl fun q hq => by rw [ha q (mem_filter.mp hq).2],
    sum_filter_of_ne fun q _ => hb q, ← PiLp.norm_sq_eq_of_L2, norm_liftH D hD.1 Ψo,
    PiLp.norm_sq_eq_of_L2, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = o <;> simp [hΨo, hx]

omit [CompleteSpace H] [Fintype Y] [Fintype J] in
/-- The lift of a map sending `R` into the vectors with slices in `F` sends the products of `R`
and the bath into the products of these vectors and the bath. -/
theorem liftH_mem_slicesH {D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)} {R : Submodule ℂ (X → ℂ)}
    {F : Submodule ℂ (Y → ℂ)} (hD : ∀ ξ ∈ R, D ξ ∈ slices J F) {v : StateSp X H}
    (hv : v ∈ Submodule.span ℂ {w : StateSp X H | ∃ ξ ∈ R, ∃ h : H, w = tensV ξ h}) :
    liftH D v ∈ slicesH (H := H) J F := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨ξ, hξ, h, rfl⟩ := hw
    rw [liftH_tensV]
    exact Submodule.subset_span ⟨D ξ, hD ξ hξ, h, rfl⟩
  | zero => rw [liftH_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [liftH_add]; exact add_mem hv hw
  | smul c v _ hv => rw [liftH_smul]; exact Submodule.smul_mem _ c hv

end Lift

omit [CompleteSpace H] in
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
  obtain ⟨Dec, hrec, hDec⟩ := exists_decoder_runSpanC E σ hE hσ Ω
  refine ⟨Dec, hrec, fun Φ hΦ v hv => liftH_mem_slicesH hDec (Submodule.span_mono ?_ hv)⟩
  rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
  exact ⟨_, runSpanC_le_badRuns E σ hΦ (Submodule.subset_span ⟨M, hM, rfl⟩), h, rfl⟩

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
  obtain ⟨Dec, hrec, hDec⟩ := exists_decoder_runSpan (H := H) E σ hE hσ Ω
  refine ⟨Dec, hrec, ?_⟩
  refine sum_induction _ (fun v => liftH Dec v ∈ slicesH (H := H) _ (runSpanC E Ω))
    (fun v w hv hw => by rw [liftH_add]; exact add_mem hv hw)
    (by rw [liftH_zero]; exact zero_mem _) fun Φ hΦ => ?_
  exact hDec Φ (mem_filter.mp hΦ).2.subset _ (M.W_mem_runSpan Φ h₀)

end QHam
