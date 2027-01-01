/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.BosonicBath.WeylDephasing
import FTQCLean.FT.Hamiltonian.BosonicBath.HistoryState

/-!
# Histories in a bosonic bath

Every letter `a` of a history carries the coupling vector `g a` of its noise period, and is
evaluated to the Weyl operator `W(g a)` (`weylEv`). A word `w = a_1 ⋯ a_n` (latest first) is
evaluated to `W(g a_1) ⋯ W(g a_n) = c(w) W(∑ g a_i)`, with the phase `c(w)` of the Weyl relations
(`weylEv_of`). The kernel of a quasi-free state on pairs of histories follows (`weylKernel_eq`):
it is the Gaussian factor of `T` times the phases of the commutators
(`docs/research/baths/noncommuting_bath_proof.md`, Lemma 1).

No commutation of the couplings is assumed.
-/

open Finset Matrix Complex HistoryState
open scoped InnerProductSpace

namespace WeylDephasing

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {α : Type*}

/-- The sum of the coupling vectors of a word. -/
def wordSum (g : α → H) (w : FreeMonoid α) : H := (w.toList.map g).sum

/-- The phase of the Weyl relations along a word, latest letter first. -/
noncomputable def wordPhase (g : α → H) : List α → ℂ
  | [] => 1
  | a :: w => cexp (-((⟪g a, (w.map g).sum⟫_ℂ).im / 2 : ℝ) * I) * wordPhase g w

/-- **The evaluation of histories in the bath**: a letter is the Weyl operator of its coupling. -/
noncomputable def weylEv (S : WeylSystem 𝒜 H) (g : α → H) : Hist α →ₐ[ℂ] 𝒜 :=
  MonoidAlgebra.lift ℂ 𝒜 (FreeMonoid α) (FreeMonoid.lift fun a => S.W (g a))

omit [StarModule ℂ 𝒜] in
/-- **A word is evaluated to the phase of the Weyl relations times the Weyl operator of its
sum.** -/
theorem weylEv_of (S : WeylSystem 𝒜 H) (g : α → H) (w : FreeMonoid α) :
    weylEv S g (MonoidAlgebra.of ℂ _ w) = wordPhase g w.toList • S.W (wordSum g w) := by
  rw [weylEv, MonoidAlgebra.lift_of, wordSum]
  induction w using FreeMonoid.inductionOn' with
  | one => simp [wordPhase, S.W_zero]
  | of_mul a w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ih, mul_smul_comm, S.mul_W]
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.map_cons,
      List.sum_cons, wordPhase, smul_smul]
    congr 1
    rw [mul_comm]
    congr 2
    push_cast
    ring

/-- **The kernel of a quasi-free state on pairs of histories.** -/
theorem weylKernel_eq {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (g : α → H) (w w' : FreeMonoid α) :
    Q.ω (star (weylEv S g (MonoidAlgebra.of ℂ _ w')) * weylEv S g (MonoidAlgebra.of ℂ _ w)) =
      star (wordPhase g w'.toList) * wordPhase g w.toList *
        cexp (((⟪wordSum g w', wordSum g w⟫_ℂ).im / 2 : ℝ) * I) *
        cexp (-(((⟪wordSum g w - wordSum g w', Q.T (wordSum g w - wordSum g w')⟫_ℂ).re / 4 : ℝ) :
          ℂ)) := by
  rw [weylEv_of, weylEv_of, star_smul, smul_mul_smul_comm, S.star_W, S.mul_W, map_smul, map_smul,
    Q.apply_W, smul_eq_mul, smul_eq_mul, inner_neg_left, neg_add_eq_sub]
  rw [mul_assoc (star _ * _) (cexp _) (cexp _)]
  congr 2
  · congr 1
    simp only [Complex.neg_im, Complex.ofReal_neg]
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- **The state of the system with the bath traced out**, for operators `K k` of the system with
entries in the algebra of the bath (for example the circuit with the Weyl operators of the
couplings in the noise periods, for the records `k`), the input vector `v` and the state `ω`. -/
noncomputable def bathState {S : WeylSystem 𝒜 H} (Q : QuasiFree S) {K N M : Type*} [Fintype K]
    [Fintype M] (A : K → Matrix N M 𝒜) (v : M → ℂ) : Matrix N N ℂ :=
  ∑ k, Matrix.of fun y y' => ∑ x, ∑ x', (v x * star (v x')) * Q.ω (star (A k y' x') * A k y x)

/-- **The state with the bath traced out is the state of pairs of histories** with the kernel of
the quasi-free state. -/
theorem bathState_eq_pairHist {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (g : α → H)
    {K N M : Type*} [Fintype K] [Fintype M] (A : K → Matrix N M (Hist α)) (v : M → ℂ) :
    bathState Q (fun k => (A k).map (weylEv S g)) v =
      pairHist (fun w w' => Q.ω (star (weylEv S g (MonoidAlgebra.of ℂ _ w')) *
        weylEv S g (MonoidAlgebra.of ℂ _ w))) A A v := by
  unfold bathState pairHist
  refine sum_congr rfl fun k _ => ?_
  ext y y'
  simp only [of_apply, map_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  rw [gammaForm_hom (weylEv S g) Q.ω]

end WeylDephasing
