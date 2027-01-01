/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.CutClose
import FTQCLean.FT.Generic.CoherentNoise.Cuts

/-!
# Coherent families with operators at several cuts of the simulation

Gottesman, Theorem 15.5 with Section 15.8.3, for circuits with measurements between the gates. The
operator inserted before the measurement `i` depends on the outcomes of the measurements before it.
For every sequence `o` of outcomes let `u o` be the list of operators that lead to the outcomes `o`
with certainty. The runs without an operator are the superposition of the runs with the lists `u o`
with the amplitudes `c o` of the outcomes (`Kit.Resolves`): this follows from the linearity in each
of the operators, one measurement after the other. Then the outcome distribution of the simulation
is close to `‖c o‖ ^ 2`, for every initial state of the physical systems and the bath, and for noise
that is not causal.

## Main definitions

* `Kit.ACircuit.IsCutsFamily`: **the fault-path operators with operators at several cuts.**
* `Kit.ACircuit.CutsClose`: the outcome distributions of all these families of the rate `p`, from
  all initial states, are within `ε` of a distribution.
* `Kit.KSpec.CutsSim`: **a circuit that simulates another one with operators at several cuts.**
* `Kit.Resolves`: the runs without an operator are a superposition of those with the lists `u o`.

## Main statements

* `Kit.KSpec.CutsSim.cutsClose`: **the outcome distribution of a computation with measurements
  between its gates.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 15.5, Lemma 15.7, Sections 15.8.2 and 15.8.3, eqs. (15.97)-(15.104).
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianModel

universe w

/-- A function of a list of `r` operators is linear in each of them. -/
def SlotLinear {X E : Type*} [AddCommGroup E] [Module ℂ E] (r : ℕ)
    (G : List (Matrix X X ℂ) → E) : Prop :=
  ∀ P Q, P.length + Q.length + 1 = r → IsLinearMap ℂ fun U => G (P ++ U :: Q)

/-- **The runs without an operator are a superposition of the runs with the lists `u o`**, with the
coefficients `c o`: this holds for every function of the lists of `r` operators that is linear in
each operator and vanishes on the lists `Us` with `Z Us`. -/
def Resolves {X Out : Type} [DecidableEq X] [Fintype Out] (r : ℕ)
    (Z : List (Matrix X X ℂ) → Prop) (u : Out → List (Matrix X X ℂ)) (c : Out → ℂ) : Prop :=
  ∀ (E : Type w) [AddCommGroup E] [Module ℂ E] (G : List (Matrix X X ℂ) → E), SlotLinear r G →
    (∀ Us, Us.length = r → Z Us → G Us = 0) → G (List.replicate r 1) = ∑ o, c o • G (u o)

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B]

/-- **Fault-path operators with operators inserted before the locations `ks`** (Gottesman,
eqs. (15.34)-(15.42) and (15.59)): for every fault path `Φ` and every list of operators, one for
each cut, a map from the initial states to the states of computer and bath, linear in each of the
operators. Its values have the amplitudes of the fault runs on `Φ` with the operators at the cuts;
for unitary operators the operators of all fault paths with faults at the locations of `S` sum to an
operator of norm at most `p ^ |S|`, and those of all fault paths to an isometry. -/
structure IsCutsFamily (C : ACircuit A n B M Out) (ks : List ℕ) {H₀ H : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Wt : Finset (Fin (n + 2)) → List (Matrix (B → Lb) (B → Lb) ℂ) →
      H₀ →L[ℂ] StateSp (C.Rec × (B → Lb)) H) (p : ℝ) : Prop where
  mem : ∀ Us, Us.length = ks.length → ∀ Φ h, Wt Φ Us h ∈ tensSp H (C.cutsSpan (ks.zip Us) Φ)
  lin : ∀ Φ, SlotLinear ks.length (Wt Φ)
  bound : ∀ Us, Us.length = ks.length → (∀ U ∈ Us, Uᴴ * U = 1) →
    IsLocallyBounded (fun Φ => Wt Φ Us) fun _ => p
  norm : ∀ Us, Us.length = ks.length → (∀ U ∈ Us, Uᴴ * U = 1) → ∀ h, ‖(∑ Φ, Wt Φ Us) h‖ = ‖h‖

variable [Fintype Out] [DecidableEq Out]

/-- **Every coherent family of the rate `p` that allows operators before the locations `ks` is
within `ε` of `τ`**, without an operator, from every normalized initial state. -/
def CutsClose (C : ACircuit A n B M Out) (ks : List ℕ) (p : ℝ) (τ : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ (H₀ H : Type w) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Wt : Finset (Fin (n + 2)) → List (Matrix (B → Lb) (B → Lb) ℂ) →
      H₀ →L[ℂ] StateSp (C.Rec × (B → Lb)) H),
    C.IsCutsFamily ks Wt p → ∀ h₀ : H₀, ‖h₀‖ = 1 →
      statDist (outDistQ C.readR ((∑ Φ, Wt Φ (List.replicate ks.length 1)) h₀)) τ ≤ ε

variable {C : ACircuit A n B M Out} {ks : List ℕ} {p ε ε' : ℝ} {τ τ' : Out → ℝ}

/-- A distribution at a small distance from the target may be replaced by it. -/
theorem CutsClose.of_statDist_le (h : CutsClose.{w} C ks p τ ε)
    (h' : ∀ P, statDist P τ ≤ ε → statDist P τ' ≤ ε') : CutsClose.{w} C ks p τ' ε' :=
  fun H₀ H _ _ _ _ Wt hW h₀ h1 => h' _ (h H₀ H Wt hW h₀ h1)

end ACircuit

/-! ### Simulations with operators at several cuts -/

variable {Lb Lb' Lb'' : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Lb''] [DecidableEq Lb''] {A : Alphabet Lb} {A' : Alphabet Lb'} {A'' : Alphabet Lb''}
  {Out : Type}

/-- **A circuit `s'` simulates `s`, with operators before the locations `ks'` of `s'` for operators
before the locations `ks` of `s`** (Gottesman, Lemma 15.7 with eqs. (15.62)-(15.69)): as
`Kit.KSpec.CutSim`, for lists of operators. -/
def KSpec.CutsSim (s' : KSpec A' Out) (ks' : List ℕ) (ρ' : Fin (s'.n + 2) → ℝ) (s : KSpec A Out)
    (ks : List ℕ) (ρ : Fin (s.n + 2) → ℝ) : Prop :=
  ∃ (bad : Finset (Fin (s'.n + 2)) → Finset (Fin (s.n + 2)))
    (Lg : Matrix (s.B → Lb) (s.B → Lb) ℂ →ₗ[ℂ] Matrix (s'.B → Lb') (s'.B → Lb') ℂ)
    (J : Type) (_ : Fintype J) (Dec : (s'.circ.Rec × (s'.B → Lb') → ℂ) →ₗ[ℂ]
      ((s.circ.Rec × (s.B → Lb)) × J → ℂ)),
    ks'.length = ks.length ∧ Lg 1 = 1 ∧ (∀ U, Uᴴ * U = 1 → (Lg U)ᴴ * Lg U = 1) ∧
    (∀ Us, Us.length = ks.length → IsSpanDecoder (s'.circ.cutsSpan (ks'.zip (Us.map Lg)))
      (s.circ.cutsSpan (ks.zip Us)) bad s'.circ.readR s.circ.readR J Dec) ∧
    ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] (Wt : Finset (Fin (s'.n + 2)) → E),
      IsLocallyBounded Wt ρ' → IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, Wt Φ) ρ

theorem KSpec.CutsSim.refl (s : KSpec A Out) (ks : List ℕ) (ρ : Fin (s.n + 2) → ℝ) :
    s.CutsSim.{w} ks ρ s ks ρ := by
  refine ⟨fun Φ => Φ, LinearMap.id, Unit, inferInstance, idDec _, rfl, rfl, fun _ h => h,
    fun Us _ => ?_, fun E _ _ Wt hW => ?_⟩
  · rw [show Us.map (LinearMap.id : _ →ₗ[ℂ] Matrix (s.B → Lb) (s.B → Lb) ℂ) = Us from
      List.map_id Us]
    exact IsSpanDecoder.refl _ _
  · have h : (fun Ω => ∑ Φ with Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h]
    exact hW

/-- **Simulations compose.** -/
theorem KSpec.CutsSim.trans {s'' : KSpec A'' Out} {s' : KSpec A' Out} {s : KSpec A Out}
    {ks'' ks' ks : List ℕ} {ρ'' : Fin (s''.n + 2) → ℝ} {ρ' : Fin (s'.n + 2) → ℝ}
    {ρ : Fin (s.n + 2) → ℝ} (h₁ : s''.CutsSim.{w} ks'' ρ'' s' ks' ρ')
    (h₂ : s'.CutsSim.{w} ks' ρ' s ks ρ) : s''.CutsSim.{w} ks'' ρ'' s ks ρ := by
  obtain ⟨bad₁, Lg₁, J₁, _, D₁, hl₁, h1, h2, h3, h4⟩ := h₁
  obtain ⟨bad₂, Lg₂, J₂, _, D₂, hl₂, h5, h6, h7, h8⟩ := h₂
  refine ⟨fun Φ => bad₂ (bad₁ Φ), Lg₁ ∘ₗ Lg₂, J₂ × J₁, inferInstance, compDec D₁ D₂,
    hl₁.trans hl₂, (congrArg Lg₁ h5).trans h1, fun U hU => h2 _ (h6 U hU), fun Us hUs => ?_,
    fun E _ _ Wt hW => ?_⟩
  · have h := (h3 (Us.map Lg₂) (by rw [List.length_map, hUs, hl₂])).comp (h7 Us hUs)
    rw [List.map_map] at h
    exact h
  · exact (congrArg (IsLocallyBounded · _)
      (funext fun Ω => BitTower.sum_filter_comp_eq bad₁ bad₂ Wt Ω)).mpr (h8 E _ (h4 E Wt hW))

theorem KSpec.CutsSim.mono {s' : KSpec A' Out} {s : KSpec A Out} {ks' ks : List ℕ}
    {ρ' : Fin (s'.n + 2) → ℝ} {ρ ρ₁ : Fin (s.n + 2) → ℝ} (h : s'.CutsSim.{w} ks' ρ' s ks ρ)
    (h0 : ∀ j, 0 ≤ ρ j) (h1 : ∀ j, ρ j ≤ ρ₁ j) : s'.CutsSim.{w} ks' ρ' s ks ρ₁ := by
  obtain ⟨bad, Lg, J, hJ, Dec, hl, h2, h3, h4, h5⟩ := h
  exact ⟨bad, Lg, J, hJ, Dec, hl, h2, h3, h4, fun E _ _ Wt hW T => (h5 E Wt hW T).trans
    (prod_le_prod₀ (fun j _ => h0 j) fun j _ => h1 j)⟩

variable [Fintype Out] [DecidableEq Out]

/-- **The outcome distribution of a computation with measurements between its gates** (Gottesman,
Theorem 15.5, eqs. (15.97)-(15.104)): let the circuit `s'` simulate `s`. Let the runs of `s` on the
good fault paths `𝒢` with the unitary operators `u o` at the cuts give the outcome `o`, and let the
runs without an operator be the superposition of these runs with the coefficients `c o`. Then for a
coherent family of `s'` with the rate `p`, the outcome distribution from every initial state is
within `e (2 + 3 e)` of `‖c o‖ ^ 2`, `e` the total amplitude of the fault paths outside `𝒢` at the
rates `ρ`. -/
theorem KSpec.CutsSim.cutsClose {s' : KSpec A' Out} {s : KSpec A Out} {ks' ks : List ℕ} {p : ℝ}
    {ρ : Fin (s.n + 2) → ℝ} (h : s'.CutsSim.{w} ks' (fun _ => p) s ks ρ)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e)
    {u : Out → List (Matrix (s.B → Lb) (s.B → Lb) ℂ)} (hul : ∀ o, (u o).length = ks.length)
    (hu : ∀ o, ∀ U ∈ u o, Uᴴ * U = 1) {c : Out → ℂ} (hc : ∑ o, ‖c o‖ ^ 2 = 1)
    (h0 : ∀ Φ ∈ 𝒢, Resolves.{w} ks.length
      (fun Us => ∀ ξ ∈ s.circ.cutsSpan (ks.zip Us) Φ, ξ = 0) u c)
    (hG : ∀ o, ∀ Φ ∈ 𝒢, ∀ ξ ∈ s.circ.cutsSpan (ks.zip (u o)) Φ, ∀ p,
      s.circ.readR p ≠ o → ξ p = 0) :
    s'.circ.CutsClose.{w} ks' p (fun o => ‖c o‖ ^ 2) (e * (2 + 3 * e)) := by
  intro H₀ H _ _ _ _ Wt hW h₀ h1
  obtain ⟨bad, Lg, J, hJ, Dec, hl, hLg1, hLg, hDec, hq⟩ := h
  have hl' : ∀ Us : List (Matrix (s.B → Lb) (s.B → Lb) ℂ), Us.length = ks.length →
      (Us.map Lg).length = ks'.length := fun Us h => by rw [List.length_map, h, hl]
  have hLg' : ∀ Us : List (Matrix (s.B → Lb) (s.B → Lb) ℂ), (∀ U ∈ Us, Uᴴ * U = 1) →
      ∀ U ∈ Us.map Lg, Uᴴ * U = 1 := fun Us h U hU => by
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.1 hU
    exact hLg U₀ (h U₀ hU₀)
  have hrep : (List.replicate ks.length 1).map Lg = List.replicate ks'.length 1 := by
    rw [List.map_replicate, hLg1, hl]
  have h := statDist_le_of_dec_of_sum
    (E := {Us : List (Matrix (s.B → Lb) (s.B → Lb) ℂ) //
      Us.length = ks.length ∧ ∀ U ∈ Us, Uᴴ * U = 1})
    (S₁ := fun Us => s.circ.cutsSpan (ks.zip Us.val)) (g := s.circ.readR)
    (fun Us => hDec Us.val Us.property.1) (Wt := fun Us Φ => Wt Φ (Us.val.map Lg))
    (fun Us Φ h => hW.mem _ (hl' _ Us.property.1) Φ h) (ρ := ρ)
    (fun Us => hq _ _ (hW.bound _ (hl' _ Us.property.1) (hLg' _ Us.property.2))) he
    (u := fun o => ⟨u o, hul o, hu o⟩) hc
    (v := ⟨List.replicate ks.length 1, List.length_replicate, fun U hU => by
      rw [List.eq_of_mem_replicate hU, conjTranspose_one, one_mul]⟩)
    (h₀ := h₀) (fun Φ hΦ => ?_) hG h1.le
    fun Us => (hW.norm _ (hl' _ Us.property.1) (hLg' _ Us.property.2) h₀).trans h1
  · simp only [hrep] at h
    exact h
  · refine h0 _ hΦ _ (fun Us => decI Dec _ (Wt Φ (Us.map Lg) h₀)) (fun P Q hPQ => ?_)
      fun Us hUs hZ => ?_
    · have h3 := hW.lin Φ (P.map Lg) (Q.map Lg) (by
        rw [List.length_map, List.length_map, hPQ, hl])
      constructor
      · intro U U'
        simp only [List.map_append, List.map_cons, map_add]
        rw [h3.map_add, _root_.add_apply, map_add]
      · intro a U
        simp only [List.map_append, List.map_cons, map_smul]
        rw [h3.map_smul, _root_.smul_apply, map_smul]
    · have h3 := (hDec Us hUs).decI_mem (hW.mem _ (hl' _ hUs) Φ h₀)
      refine Submodule.span_induction (p := fun Ψ _ => Ψ = 0) ?_ rfl
        (fun Ψ Ψ' _ _ h h' => by rw [h, h', add_zero]) (fun c Ψ _ h => by rw [h, smul_zero]) h3
      rintro _ ⟨ξ, hξ, h, rfl⟩
      rw [hZ ξ hξ]
      exact PiLp.ext fun p => (tensV_apply _ h p).trans (zero_smul ℂ h)

end Kit

end HilbertMB
