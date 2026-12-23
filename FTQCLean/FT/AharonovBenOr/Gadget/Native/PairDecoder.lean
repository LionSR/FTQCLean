/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.CleanDecoder
import FTQCLean.FT.AharonovBenOr.Gadget.Native.CutPauli
import FTQCLean.FT.Location.DecodedCutSpan

/-!
# The two-block clean decoder with both report records retained

Changing the active word is a coordinate equivalence, not a physical
gate or a new record. The output remains in the second active-word
convention of the native clean pair observation.
-/

open Matrix
open scoped Matrix BigOperators
namespace FTQCLean.AharonovBenOr.NativeCleanStack

open CleanPhaseRange NativeEncodedCut CleanRawSyndromeInstrument

noncomputable section

section Reindex

variable {A B C E F : Type}

/-- Move only the input coordinates of a linear stack. -/
def pullKet (e : B ≃ A) : (A → ℂ) →ₗ[ℂ] (B → ℂ) where
  toFun u := u ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The same coordinate change on both matrix legs. -/
def pullOperator (e : B ≃ A) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ x y := ρ (e x) (e y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullOperator_dyad (e : B ≃ A) (u v : A → ℂ) :
    pullOperator e (dyad u v) = dyad (pullKet e u) (pullKet e v) := rfl

theorem pullOperator_trace [Fintype A] [Fintype B] (e : B ≃ A) (ρ : Matrix A A ℂ) :
    (pullOperator e ρ).trace = ρ.trace := by
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Transfer to the next active register without adding an ancilla or
erasing any of the first stage's records. -/
def bindReindexed (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (e : C ≃ B)
    (N : (C → ℂ) →ₗ[ℂ] (C × F → ℂ)) :
    (A → ℂ) →ₗ[ℂ] (C × (E × F) → ℂ) :=
  bindStack M (N.comp (pullKet e))

theorem bindReindexed_apply (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (e : C ≃ B)
    (N : (C → ℂ) →ₗ[ℂ] (C × F → ℂ)) (u : A → ℂ) (x : C) (a : E) (b : F) :
    bindReindexed M e N u (x, a, b) = N (fun y => M u (e y, a)) (x, b) := rfl

theorem bindReindexed_observes [Fintype E] [Fintype F]
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (e : C ≃ B)
    (N : (C → ℂ) →ₗ[ℂ] (C × F → ℂ)) (Φ : Matrix C C ℂ →ₗ[ℂ] Matrix C C ℂ)
    (hΦ : ∀ u v, crossGram (N u) (N v) = Φ (dyad u v)) (u v : A → ℂ) :
    crossGram (bindReindexed M e N u) (bindReindexed M e N v) =
      Φ (pullOperator e (crossGram (M u) (M v))) := by
  apply bindStack_observes M (N.comp (pullKet e)) (Φ.comp (pullOperator e))
  intro a b
  exact hΦ (pullKet e a) (pullKet e b)

theorem bindReindexed_trace [Fintype B] [Fintype C] [Fintype E] [Fintype F]
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (e : C ≃ B)
    (N : (C → ℂ) →ₗ[ℂ] (C × F → ℂ))
    (hN : ∀ u v, (crossGram (N u) (N v)).trace = (dyad u v).trace) (u v : A → ℂ) :
    (crossGram (bindReindexed M e N u) (bindReindexed M e N v)).trace =
      (crossGram (M u) (M v)).trace := by
  apply bindStack_trace M (N.comp (pullKet e))
  intro a b
  change (crossGram (N (pullKet e a)) (N (pullKet e b))).trace = _
  rw [hN, ← pullOperator_dyad, pullOperator_trace]

end Reindex

/-- Raw and discarded words kept by one correction half. -/
abbrev HalfHist (I : Type) (p : ℕ) := (I → I → ZMod p) × (I → ZMod p)

/-- Raw records plus discarded words of a complete single-block decoder. -/
abbrev WordHist (I : Type) (p : ℕ) :=
  (((HalfHist I p × Unit) × HalfHist I p) × Unit)

local instance wordHistFintype {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] :
    Fintype (WordHist I p) :=
  @instFintypeProd _ _ (@instFintypeProd _ _
    (@instFintypeProd _ _ (inferInstance : Fintype (HalfHist I p)) inferInstance)
    inferInstance) inferInstance

section Pair

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "W" => I → ZMod p
local notation "V" => W × (R × W)
local notation "Hist" => WordHist I p

/-- The actual cut swap, preserving the middle reference index. -/
def activeSwap : V ≃ V where
  toFun := swapCut
  invFun := swapCut
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Run the same fixed clean decoder on both blocks. The output cut is in
the convention with the second block active, as in the paper-facing lemma. -/
def pairStack (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ) :
    (V → ℂ) →ₗ[ℂ] (V × (Hist × Hist) → ℂ) :=
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  let M := wordStack (R := R × W) F.op F.adjoint.op checkDit checkPhase
    (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1)) qx qz cx cz j reserveDit reservePhase
  bindReindexed M activeSwap M

/-- Linear observed channel on a single word for use between record stacks. -/
def encodedWordObserved (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ) :
    Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ :=
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  (gateObserved F.adjoint.op).comp
    ((halfObserved checkPhase (reedSolomon α (2 * d + 1)) qz cz j reservePhase).comp
      ((gateObserved F.op).comp (halfObserved checkDit (reedSolomon α (d + 1))
        qx cx j reserveDit)))

/-- Identify the linear stage on arbitrary matrices, not only on a
generator's diagonal dyad. -/
theorem encodedWordObserved_native [Fintype R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (ρ : Matrix V V ℂ) :
    encodedWordObserved α hα hα₀ d checkDit checkPhase qx qz cx cz j reserveDit reservePhase ρ =
      cleanWordObservation α hα hα₀ d checkDit checkPhase qx qz order
        cx cz reserveDit reservePhase ρ := by
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  change conjData F.adjoint.op (halfObserved checkPhase (reedSolomon α (2 * d + 1))
    qz cz j reservePhase (conjData F.op
      (halfObserved checkDit (reedSolomon α (d + 1)) qx cx j reserveDit ρ))) = _
  rw [halfObserved_eq_physical checkDit _ hd qx order hn hall cx j,
    halfObserved_eq_physical checkPhase _ hz qz order hn hall cz j]
  rfl

/-- The chronological pair stack realizes exactly the two native
observations with the same active-word change between them. -/
theorem pairStack_native [Fintype R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (u v : V → ℂ) :
    let M := pairStack α hα hα₀ d checkDit checkPhase qx qz cx cz j reserveDit reservePhase
    let C := cleanWordObservation (R := R) α hα hα₀ d checkDit checkPhase qx qz
      order cx cz reserveDit reservePhase
    crossGram (M u) (M v) = C (swapCutOperator (C (dyad u v))) := by
  dsimp only
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  let Φ := encodedWordObserved (R := R) α hα hα₀ d checkDit checkPhase qx qz
    cx cz j reserveDit reservePhase
  let N := wordStack (R := R × W) F.op F.adjoint.op checkDit checkPhase
    (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1))
    qx qz cx cz j reserveDit reservePhase
  let C := cleanWordObservation (R := R) α hα hα₀ d checkDit checkPhase qx qz
    order cx cz reserveDit reservePhase
  let e : V ≃ V := activeSwap
  have hobs (a b : V → ℂ) : crossGram (N a) (N b) = Φ (dyad a b) :=
    wordStack_observes F.op F.adjoint.op checkDit checkPhase _ _ qx qz cx cz j
      reserveDit reservePhase a b
  have hfirst : crossGram (N u) (N v) = C (dyad u v) :=
    wordStack_native α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall cx cz j
      reserveDit reservePhase u v
  change crossGram (bindReindexed N e N u) (bindReindexed N e N v) =
    C (pullOperator e (C (dyad u v)))
  calc
    _ = Φ (pullOperator e (crossGram (N u) (N v))) :=
      bindReindexed_observes N e N Φ hobs u v
    _ = Φ (pullOperator e (C (dyad u v))) := congrArg (fun x => Φ (pullOperator e x)) hfirst
    _ = _ := encodedWordObserved_native α hα hα₀ d checkDit checkPhase hd hz qx qz
      order hn hall cx cz j reserveDit reservePhase _

/-- Completeness for the actual pair stack holds on every cross input,
including those entangled with an arbitrary external reference. -/
theorem pairStack_trace [Fintype R] (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    (u v : V → ℂ) :
    let M := pairStack α hα hα₀ d checkDit checkPhase qx qz cx cz j reserveDit reservePhase
    (crossGram (M u) (M v)).trace = (dyad u v).trace := by
  dsimp only
  have h := wordStack_weighted_trace (R := R × W) α hα hα₀ d checkDit checkPhase hd hz
    qx qz order hn hall cx cz j reserveDit reservePhase hvD hvZ hcD hcZ
  unfold pairStack
  dsimp only
  exact (bindReindexed_trace _ _ _ h u v).trans (h u v)

end Pair

section Coherent

open TwoBlockSumBoundary
open FTQCLean.Location.DecodedCutSpan

/-- Cross coherences of two columns in one decoded ray are fixed by their
full cross trace, even when their environment vectors are different. -/
theorem crossGram_of_common_ray {A E : Type} [Fintype A] [Fintype E]
    (ψ : A → ℂ) (hψ : (dyad ψ ψ).trace = 1) (u v : A × E → ℂ)
    (hu : u ∈ ray ψ) (hv : v ∈ ray ψ) :
    crossGram u v = (crossGram u v).trace • dyad ψ ψ := by
  obtain ⟨η, rfl⟩ := hu
  obtain ⟨θ, rfl⟩ := hv
  have h :
      crossGram (fun x => ψ x.1 * η x.2) (fun x => ψ x.1 * θ x.2) =
        (∑ e, η e * star (θ e)) • dyad ψ ψ := by
    ext x y
    change (∑ e, (ψ x * η e) * star (ψ y * θ e)) =
      (∑ e, η e * star (θ e)) * (ψ x * star (ψ y))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [star_mul]
    ring
  change crossGram (fun x => ψ x.1 * η x.2) (fun x => ψ x.1 * θ x.2) =
    (crossGram (fun x => ψ x.1 * η x.2) (fun x => ψ x.1 * θ x.2)).trace • dyad ψ ψ
  rw [h, Matrix.trace_smul, hψ, smul_eq_mul, mul_one]

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] [Fintype R]
variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "W" => I → ZMod p
local notation "V" => W × (R × W)

/-- The coordinate bijection from the first active cut to the actual
addressed SUM wires, keeping the reference as an independent index. -/
def firstCutEquiv : V ≃ (R × WordPair I p) where
  toFun x := (x.2.1, RepeatedExtraction.wordBasis.symm (x.1, fun _ => x.2.2))
  invFun x := ((RepeatedExtraction.wordBasis x.2).1,
    x.1, (RepeatedExtraction.wordBasis x.2).2 ())
  left_inv x := by simp
  right_inv x := by
    have h : (fun _ : Unit => (RepeatedExtraction.wordBasis x.2).2 ()) =
        (RepeatedExtraction.wordBasis x.2).2 := by
      funext b
      cases b
      rfl
    change (x.1, RepeatedExtraction.wordBasis.symm
      ((RepeatedExtraction.wordBasis x.2).1, fun _ => (RepeatedExtraction.wordBasis x.2).2 ())) = x
    rw [h, Prod.eta, Equiv.symm_apply_apply]

/-- Reexpress an addressed SUM output in the first active-word basis.
This acts on amplitudes before any report is observed. -/
def firstCut : (R × WordPair I p → ℂ) →ₗ[ℂ] (V → ℂ) :=
  pullKet firstCutEquiv

theorem firstCut_trace (u v : R × WordPair I p → ℂ) :
    (dyad (firstCut u) (firstCut v)).trace = (dyad u v).trace := by
  exact pullOperator_trace firstCutEquiv (dyad u v)

omit [Fintype I] [DecidableEq I] [Fact p.Prime] [Fintype R] in
theorem firstCut_dyad (u v : R × WordPair I p → ℂ) :
    dyad (firstCut u) (firstCut v) = NativeCutPauli.cutDyad u v := rfl

set_option maxHeartbeats 1000000 in
-- The addressed Pauli and two-block report types must normalize at the span interface.
omit [Fintype R] in
/-- A single native decoder puts every coherent linear combination of
admitted physical Pauli successors on the same encoded target ray. The
amplitudes of the retained records can still depend on the successor. -/
theorem pairStack_coherent_ray [Finite R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    (A : Finset I) (hx : A.card ≤ qx) (hz' : A.card ≤ qz)
    (hxx : A.card + qx < DX) (hzz : A.card + qz < DZ)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (k : V) (hk : pairCutKet true α hα₀ d ψ k ≠ 0)
    (u : R × WordPair I p → ℂ) (hu : u ∈ pairSpan A (encodedPair α hα₀ d ψ)) :
    pairStack α hα hα₀ d checkDit checkPhase qx qz cx cz j reserveDit reservePhase
      (firstCut u) ∈ ray (pairCutKet true α hα₀ d ψ) := by
  let _ : Fintype R := Fintype.ofFinite R
  let M := pairStack (R := R) α hα hα₀ d checkDit checkPhase qx qz
    cx cz j reserveDit reservePhase
  change (M.comp firstCut) u ∈ ray (pairCutKet true α hα₀ d ψ)
  let G : Set (R × WordPair I p → ℂ) :=
    {v | ∃ Q : QuditPauli p (Wire I), Q.support ⊆ region A ∧
      onPair (QuditPauli.toMatrix Q) (encodedPair α hα₀ d ψ) = v}
  change u ∈ Submodule.span ℂ G at hu
  refine maps_span_to_ray (M.comp firstCut) _ G ?_ hu
  rintro _ ⟨Q, hQ, rfl⟩
  let v := onPair (QuditPauli.toMatrix Q) (encodedPair α hα₀ d ψ)
  exact mem_ray_of_reduced (pairCutKet true α hα₀ d ψ) (M (firstCut v)) k hk 1 (by
    intro x y
    change crossGram (M (firstCut v)) (M (firstCut v)) x y =
      1 * (pairCutKet true α hα₀ d ψ x * star (pairCutKet true α hα₀ d ψ y))
    have h := pairStack_native α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall cx cz j
      reserveDit reservePhase (firstCut v) (firstCut v)
    rw [firstCut_dyad] at h
    have hQ' := NativeCutPauli.clean_pair_generator α hα hα₀ hm checkDit checkPhase hd hz
      qx qz order hn hall j cx cz reserveDit reservePhase hvD hvZ hcD hcZ hDX hDZ
      A Q hQ hx hz' hxx hzz ψ ψ
    have hfixed := h.trans hQ'
    rw [one_mul]
    exact congrFun (congrFun hfixed x) y)


/-- The full observed cross output on the ray has precisely the physical
input inner product as its coefficient. In particular this is not a
per-generator probability mixture. -/
theorem pairStack_reduced_on_ray (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    (ψ : V → ℂ) (hψ : (dyad ψ ψ).trace = 1)
    (u v : R × WordPair I p → ℂ) :
    let M := pairStack (R := R) α hα hα₀ d checkDit checkPhase qx qz
      cx cz j reserveDit reservePhase
    M (firstCut u) ∈ ray ψ → M (firstCut v) ∈ ray ψ →
    crossGram (M (firstCut u)) (M (firstCut v)) = (dyad u v).trace • dyad ψ ψ := by
  intro M hu hv
  rw [crossGram_of_common_ray ψ hψ _ _ hu hv]
  dsimp only [M]
  rw [pairStack_trace α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall
    cx cz j reserveDit reservePhase hvD hvZ hcD hcZ, firstCut_trace]


end Coherent

end

end FTQCLean.AharonovBenOr.NativeCleanStack
