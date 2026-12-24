/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157CutTower
import FTQCLean.FT.Generic.Lemma157Inputs

/-!
# Coherent families with an operator between two locations of the simulation

Gottesman, Theorem 15.5 with Section 15.8.3. In a circuit `s` a unitary operator `U o` for every
outcome `o` is inserted before the location `k`, and in the simulation by `L` levels the
corresponding logical operator. Suppose that on the good fault paths of `s` the runs with `U o` give
the outcome `o`, and that the runs with the operator `1 - ∑ o, c o • U o` vanish. Then the outcome
distribution of the simulation, without an inserted operator, is close to `‖c o‖ ^ 2`, for every
initial state of the physical systems and the bath.

For `U o` the operators that map the state prepared by the locations before `k` to the input on
which the computation gives `o`, this is the outcome distribution of the computation on a prepared
input.

The noise enters only through its fault-path operators, which are linear in the inserted operator
and locally bounded. Hamiltonian noise (Definition 15.2) and independent coherent errors
(Section 15.8.2) are the two instances.

## Main definitions

* `Kit.ACircuit.IsCutFamily`: **the fault-path operators with an operator between two locations.**
* `Kit.ACircuit.CutClose`: the outcome distributions of all these families of the rate `p`, from all
  initial states, are within `ε` of a distribution.

## Main statements

* `Kit.cutClose_levSeq`: **the outcome distribution for a computation on a prepared input.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 15.5, Lemma 15.7, Sections 15.8.2 and 15.8.3, eqs. (15.97)-(15.104).
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianModel

universe w

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B]

/-- **Fault-path operators with an operator inserted before the location `k`** (Gottesman,
eqs. (15.34)-(15.42) and (15.59)): for every fault path `Φ` a map from the initial states to the
states of computer and bath, linear in the inserted operator `U`. Its values have the amplitudes of
the fault runs on `Φ` with `U` before the location `k`; for a unitary `U` the operators of all fault
paths with faults at the locations of `S` sum to an operator of norm at most `p ^ |S|`, and the
operators of all fault paths sum to an isometry. -/
structure IsCutFamily (C : ACircuit A n B M Out) (k : ℕ) {H₀ H : Type*} [NormedAddCommGroup H₀]
    [NormedSpace ℂ H₀] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Wt : Finset (Fin (n + 2)) → Matrix (B → Lb) (B → Lb) ℂ →ₗ[ℂ]
      H₀ →L[ℂ] StateSp (C.Rec × (B → Lb)) H) (p : ℝ) : Prop where
  mem : ∀ U Φ h, Wt Φ U h ∈ tensSp H (C.cutSpan U k Φ)
  bound : ∀ U, Uᴴ * U = 1 → IsLocallyBounded (fun Φ => Wt Φ U) fun _ => p
  norm : ∀ U, Uᴴ * U = 1 → ∀ h, ‖(∑ Φ, Wt Φ U) h‖ = ‖h‖

variable [Fintype Out] [DecidableEq Out]

/-- **Every coherent family of the rate `p` that allows an operator before the location `k` is
within `ε` of `τ`**, without an operator, from every normalized initial state. -/
def CutClose (C : ACircuit A n B M Out) (k : ℕ) (p : ℝ) (τ : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ (H₀ H : Type w) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Wt : Finset (Fin (n + 2)) → Matrix (B → Lb) (B → Lb) ℂ →ₗ[ℂ]
      H₀ →L[ℂ] StateSp (C.Rec × (B → Lb)) H),
    C.IsCutFamily k Wt p → ∀ h₀ : H₀, ‖h₀‖ = 1 →
      statDist (outDistQ C.readR ((∑ Φ, Wt Φ 1) h₀)) τ ≤ ε

variable {C : ACircuit A n B M Out} {k : ℕ} {p ε ε' : ℝ} {τ τ' : Out → ℝ}

/-- A distribution at a small distance from the target may be replaced by it. -/
theorem CutClose.of_statDist_le (h : CutClose.{w} C k p τ ε)
    (h' : ∀ P, statDist P τ ≤ ε → statDist P τ' ≤ ε') : CutClose.{w} C k p τ' ε' :=
  fun H₀ H _ _ _ _ Wt hW h₀ h1 => h' _ (h H₀ H Wt hW h₀ h1)

end ACircuit

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)] [∀ m, Inhabited (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type} [Fintype Out] [DecidableEq Out]
  {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {fr : ∀ m, (A m).Sh → Bool} {t : ℕ}
  {L : ℕ} {s : KSpec (A L) Out}

/-- **The outcome distribution for a computation on a prepared input** (Gottesman, Theorem 15.5,
eqs. (15.97)-(15.104)): let the shapes `Q` idle at every level, and let the first location on every
system of `s`, from the beginning and from the location `k` on, have a shape in `Q`. Let the runs of
`s` on the good fault paths `𝒢` with the unitary operator `U o` before the location `k` give the
outcome `o`, and let those with the operator `1 - ∑ o, c o • U o` vanish. Then for a coherent family
of the simulation by `L` levels with the rate `p`, the outcome distribution from every initial state
is within `e (2 + 3 e)` of `‖c o‖ ^ 2`, `e` the total amplitude of the fault paths outside `𝒢` at
the rates `ρ` of the sums over the fault paths with the same bad locations. -/
theorem cutClose_levSeq (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hsz : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) {Q : ∀ m, (A m).Sh → Prop}
    (hQ : ∀ m σ, Q (m + 1) σ → (K m).Idle (Q m) σ) {k : ℕ} (hk : k ≤ s.n + 2)
    (hf : s.circ.FirstIn (Q L) 0) (hf' : s.circ.FirstIn (Q L) k) {p : ℝ} {ρ : Fin (s.n + 2) → ℝ}
    (hq : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (Fin ((levSeq K L s).n + 2)) → E), IsLocallyBounded Wt (fun _ => p) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF K fr t L s Φ = Ω, Wt Φ) ρ)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e)
    {U : Out → Matrix (s.B → Lb L) (s.B → Lb L) ℂ} (hU : ∀ o, (U o)ᴴ * U o = 1) {c : Out → ℂ}
    (hc : ∑ o, ‖c o‖ ^ 2 = 1)
    (h0 : ∀ Φ ∈ 𝒢, ∀ ξ ∈ s.circ.cutSpan (1 - ∑ o, c o • U o) k Φ, ξ = 0)
    (hG : ∀ o, ∀ Φ ∈ 𝒢, ∀ ξ ∈ s.circ.cutSpan (U o) k Φ, ∀ p, s.circ.readR p ≠ o → ξ p = 0) :
    (levSeq K L s).circ.CutClose.{w} (cutSeq K L s k) p (fun o => ‖c o‖ ^ 2)
      (e * (2 + 3 * e)) := by
  intro H₀ H _ _ _ _ Wt hW h₀ h1
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_seqDec_cut (Q := Q) hK hsz hQ L s
  have hDec' := fun U => hDec U k hk hf hf'
  have hV : ∀ {U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ}, Uᴴ * U = 1 →
      (logSeq K L s U)ᴴ * logSeq K L s U = 1 := fun hU => logSeq_isometry K L s hU
  have h := statDist_le_of_dec_of_sum (E := {U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ // Uᴴ * U = 1})
    (S₁ := fun U => s.circ.cutSpan U.val k) (g := s.circ.readR) (fun U => hDec' U.val)
    (Wt := fun U Φ => Wt Φ (logSeq K L s U.val)) (fun U Φ h => hW.mem _ Φ h) (ρ := ρ)
    (fun U => hq _ _ (hW.bound _ (hV U.property))) he (u := fun o => ⟨U o, hU o⟩) hc
    (v := ⟨1, by rw [conjTranspose_one, one_mul]⟩) (h₀ := h₀) (fun Φ hΦ => ?_) hG h1.le
    fun U => (hW.norm _ (hV U.property) h₀).trans h1
  · simp only [logSeq_one] at h
    exact h
  · -- the operator that vanishes on the prepared state
    have h2 : decI Dec (hDec' 1).isRec.1 (Wt Φ (logSeq K L s (1 - ∑ o, c o • U o)) h₀) = 0 := by
      have h3 := (hDec' (1 - ∑ o, c o • U o)).decI_mem (hW.mem _ Φ h₀)
      refine Submodule.span_induction (p := fun Ψ _ => Ψ = 0) ?_ rfl
        (fun Ψ Ψ' _ _ h h' => by rw [h, h', add_zero]) (fun c Ψ _ h => by rw [h, smul_zero]) h3
      rintro _ ⟨ξ, hξ, h, rfl⟩
      rw [h0 _ hΦ ξ hξ]
      exact PiLp.ext fun p => (tensV_apply _ h p).trans (zero_smul ℂ h)
    let Lg : Matrix (s.B → Lb L) (s.B → Lb L) ℂ →ₗ[ℂ] _ :=
      ⟨⟨logSeq K L s, logSeq_add K L s⟩, logSeq_smul K L s⟩
    change decI Dec (hDec' 1).isRec.1 ((Wt Φ ∘ₗ Lg) (1 - ∑ o, c o • U o) h₀) = 0 at h2
    rw [map_sub, map_sum, _root_.sub_apply, _root_.sum_apply, map_sub, sub_eq_zero, map_sum] at h2
    refine h2.trans (sum_congr rfl fun o _ => ?_)
    rw [map_smul, _root_.smul_apply, map_smul]
    rfl

end Kit

end HilbertMB
