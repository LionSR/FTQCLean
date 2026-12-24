/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianCut
import FTQCLean.FT.Generic.Lemma157CutTower
import FTQCLean.FT.Generic.Lemma157Inputs

/-!
# Hamiltonian noise with logical operators between two locations of the simulation

Gottesman, Theorem 15.5 with Section 15.8.3. In a circuit `s` a unitary operator `U o` for every
outcome `o` is inserted before the location `k`, and in the simulation by `L` levels the
corresponding logical operator. Suppose that on the good fault paths of `s` the runs with `U o` give
the outcome `o`, and that the runs with the operator `1 - ∑ o, c o • U o` vanish. Then the outcome
distribution of the simulation, without an inserted operator, is close to `‖c o‖ ^ 2`, for every
initial state of the physical systems and the bath.

For `U o` the operators that map the state prepared by the locations before `k` to the input on
which the computation gives `o`, this is the outcome distribution of the computation on a prepared
input.

## Main statements

* `Kit.statDist_le_of_cut_of_hamModel`: **the bound for a Hamiltonian model** in which the locations
  before the cut come at earlier time steps than the others.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2, Theorem 15.5, Lemmas 15.6 and 15.7, Section 15.8.3, eqs. (15.97)-(15.104).
-/

open Finset Matrix Kronecker

namespace HilbertMB

namespace Kit

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianModel HamNoise

universe w

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)] [∀ m, Inhabited (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type} [Fintype Out] [DecidableEq Out]
  {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {fr : ∀ m, (A m).Sh → Bool} {t : ℕ}
  {L : ℕ} {s : KSpec (A L) Out} {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ}

/-- **The final state of a fault path with a logical operator inserted** before the time step `c`,
as a linear map of the operator. -/
noncomputable def cutL {b : (levSeq K L s).circ.Rec}
    (M : HamModel (kitData (levSeq K L s).circ b) H r) (c : ℕ)
    (Φ : Finset (Fin ((levSeq K L s).n + 2))) :
    Matrix (s.B → Lb L) (s.B → Lb L) ℂ →ₗ[ℂ]
      StateSp ((levSeq K L s).B → Lb 0) H →L[ℂ]
        StateSp ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0)) H where
  toFun U := M.cutW c Φ (matB ((1 : Matrix (levSeq K L s).circ.Rec (levSeq K L s).circ.Rec ℂ) ⊗ₖ
    logSeq K L s U) 1) ∘L (blankI b H).toContinuousLinearMap
  map_add' U U' := by
    rw [logSeq_add, kronecker_add, matB_add_left, map_add, ContinuousLinearMap.add_comp]
  map_smul' z U := by
    rw [logSeq_smul, kronecker_smul, matB_smul_left, map_smul, ContinuousLinearMap.smul_comp]
    rfl

/-- **The outcome distribution for a computation on a prepared input** (Gottesman, Theorem 15.5,
eqs. (15.97)-(15.104)): let the shapes `Q` idle at every level, and let the first location on every
system of `s`, from the beginning and from the location `k` on, have a shape in `Q`. Let the runs of
`s` on the good fault paths `𝒢` with the unitary operator `U o` before the location `k` give the
outcome `o`, and let those with the operator `1 - ∑ o, c o • U o` vanish. Then for a Hamiltonian
model of the simulation by `L` levels in which the locations before the cut come before the time
step `c'` and the others not, the outcome distribution from every state `h₀` of systems and bath is
within `e (2 + 3 e)` of `‖c o‖ ^ 2`, `e` the total amplitude of the fault paths outside `𝒢`. -/
theorem statDist_le_of_cut_of_hamModel (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hsz : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) {Q : ∀ m, (A m).Sh → Prop}
    (hQ : ∀ m σ, Q (m + 1) σ → (K m).Idle (Q m) σ) {k : ℕ} (hk : k ≤ s.n + 2)
    (hf : s.circ.FirstIn (Q L) 0) (hf' : s.circ.FirstIn (Q L) k)
    {b : (levSeq K L s).circ.Rec} {M : HamModel (kitData (levSeq K L s).circ b) H r}
    (hM : M.IsStepwise) {c' : ℕ} (hc' : ∀ i, M.time i < c' ↔ i.val < cutSeq K L s k)
    (hcs : c' ≤ M.steps) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) {ρ : Fin (s.n + 2) → ℝ}
    (hq : ∀ Wt : Finset (Fin ((levSeq K L s).n + 2)) → StateSp ((levSeq K L s).B → Lb 0) H →L[ℂ]
      StateSp ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0)) H,
      IsLocallyBounded Wt (fun _ => m * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF K fr t L s Φ = Ω, Wt Φ) ρ)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e)
    {U : Out → Matrix (s.B → Lb L) (s.B → Lb L) ℂ} (hU : ∀ o, (U o)ᴴ * U o = 1) {c : Out → ℂ}
    (hc : ∑ o, ‖c o‖ ^ 2 = 1)
    (h0 : ∀ Φ ∈ 𝒢, ∀ ξ ∈ s.circ.cutSpan (1 - ∑ o, c o • U o) k Φ, ξ = 0)
    (hG : ∀ o, ∀ Φ ∈ 𝒢, ∀ ξ ∈ s.circ.cutSpan (U o) k Φ, ∀ p, s.circ.readR p ≠ o → ξ p = 0)
    {h₀ : StateSp ((levSeq K L s).B → Lb 0) H} (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ (levSeq K L s).circ.readR (M.evolution (blankI b H h₀)))
      (fun o => ‖c o‖ ^ 2) ≤ e * (2 + 3 * e) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_seqDec_cut (Q := Q) hK hsz hQ L s
  have hDec' := fun U => hDec U k hk hf hf'
  have hmem : ∀ U Φ h, cutL M c' Φ U h ∈
      tensSp H ((levSeq K L s).circ.cutSpan (logSeq K L s U) (cutSeq K L s k) Φ) := fun U Φ h =>
    hM.cutW_mem_tensSp_cutSpan hc' hcs (cutSeq_le K L s hk) (logSeq K L s U) Φ h
  have hV : ∀ {U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ}, Uᴴ * U = 1 →
      (matB ((1 : Matrix (levSeq K L s).circ.Rec (levSeq K L s).circ.Rec ℂ) ⊗ₖ logSeq K L s U)
        (1 : H →L[ℂ] H)) ∈ unitary (CoherentTower.Op _ H) := fun {U} hU => matB_one_mem_unitary (by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
      logSeq_isometry K L s hU, one_kronecker_one])
  have hsum : ∀ U, (∑ Φ, cutL M c' Φ U) =
      M.cutEv c' (matB ((1 : Matrix (levSeq K L s).circ.Rec (levSeq K L s).circ.Rec ℂ) ⊗ₖ
        logSeq K L s U) 1) ∘L (blankI b H).toContinuousLinearMap := fun U => by
    rw [← M.sum_cutW hcs, LinearMap.sum_apply, ContinuousLinearMap.finsetSum_comp]
    rfl
  have h := statDist_le_of_dec_of_sum (E := {U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ // Uᴴ * U = 1})
    (S₁ := fun U => s.circ.cutSpan U.val k) (g := s.circ.readR) (fun U => hDec' U.val)
    (Wt := fun U Φ => cutL M c' Φ U.val) (fun U Φ h => hmem U.val Φ h) (ρ := ρ)
    (fun U => hq _ fun T => ?_) he (u := fun o => ⟨U o, hU o⟩) hc
    (v := ⟨1, by rw [conjTranspose_one, one_mul]⟩) (h₀ := h₀) (fun Φ hΦ => ?_) hG h1.le fun U => ?_
  · rw [hsum, logSeq_one, one_kronecker_one, matB_one, hM.cutEv_one hcs] at h
    exact h
  · -- the rates
    have h2 := hM.isLocallyBounded_cutW hcs hη (hV U.property) T
    have h3 : ∑ Φ with T ⊆ Φ, cutL M c' Φ U.val = (∑ Φ with T ⊆ Φ, M.cutW c' Φ
        (matB ((1 : Matrix (levSeq K L s).circ.Rec (levSeq K L s).circ.Rec ℂ) ⊗ₖ
          logSeq K L s U.val) 1)) ∘L (blankI b H).toContinuousLinearMap := by
      rw [ContinuousLinearMap.finsetSum_comp]
      rfl
    have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
    rw [h3]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _)
        (LinearIsometry.norm_toContinuousLinearMap_le _)).trans
          (h2.trans (prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_)))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hm i)) hη0
  · -- the operator that vanishes on the prepared state
    have h2 : decI Dec (hDec' 1).isRec.1 (cutL M c' Φ (1 - ∑ o, c o • U o) h₀) = 0 := by
      have h3 := (hDec' (1 - ∑ o, c o • U o)).decI_mem (hmem _ Φ h₀)
      refine Submodule.span_induction (p := fun Ψ _ => Ψ = 0) ?_ rfl
        (fun Ψ Ψ' _ _ h h' => by rw [h, h', add_zero]) (fun c Ψ _ h => by rw [h, smul_zero]) h3
      rintro _ ⟨ξ, hξ, h, rfl⟩
      rw [h0 _ hΦ ξ hξ]
      exact PiLp.ext fun p => (tensV_apply _ h p).trans (zero_smul ℂ h)
    rw [map_sub, map_sum, _root_.sub_apply, _root_.sum_apply, map_sub, sub_eq_zero, map_sum] at h2
    refine h2.trans (sum_congr rfl fun o _ => ?_)
    rw [map_smul, _root_.smul_apply, map_smul]
  · -- the norm of the final state
    rw [hsum]
    have h2 := hM.cutEv_mem_unitary hcs (hV U.property)
    exact ((ContinuousLinearMap.norm_map_of_mem_unitary h2 _).trans
      ((blankI b H).norm_map h₀)).trans h1

end Kit

end HilbertMB
