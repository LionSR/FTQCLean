/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Realize
import FTQCLean.FT.NearestNeighbor.Routed.SharpRates

/-!
# The two rates of coherent noise with wait locations

Gottesman, Section 15.8.3 with Section 13.2. Filling a circuit with wait locations changes the rate
`c` of an ordinary location into `(1 + c) ^ m - 1`, if at most `m` locations are charged to one, and
leaves the rate of an injection unchanged, since an injection is preceded by no wait location.

## Main definitions

* `HilbertMB.MemTower.attrStep`: the two rates after charging at most `m` locations to one.

## Main statements

* `HilbertMB.MemTower.QSpec.SharpOn.wfill`, `HilbertMB.MemTower.QSpec.SharpClose.wfill`: the outcome
  law and the two rates of a circuit with wait locations.
* `HilbertMB.MemTower.QSpec.SharpClose.compile_attrStep`: the level reduction with a number of
  locations charged to a location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Sections 13.2 and 13.5.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

universe w

/-- **The two rates after attributing at most `m` ordinary locations to an ordinary location**, and
one injection to an injection. -/
def attrStep (m : ℕ) (r : Bool → ℝ) : Bool → ℝ
  | false => (1 + r false) ^ m - 1
  | true => r true

theorem attrStep_nonneg (m : ℕ) {r : Bool → ℝ} (hr : 0 ≤ r) : 0 ≤ attrStep m r := by
  rintro (_ | _)
  · exact sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right (hr false)))
  · exact hr true

/-- The rates of attributed locations of two kinds. -/
theorem isLocallyBounded_attrStep {L L' : Type*} [Fintype L] [DecidableEq L] [Fintype L']
    [DecidableEq L'] {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (f : L' → Option L)
    {bad : Finset L' → Finset L} (hbad : ∀ Φ j, j ∈ bad Φ ↔ ∃ y ∈ Φ, f y = some j)
    {k' : L' → Bool} {k : L → Bool} (hk : ∀ y j, f y = some j → k' y = k j) {m : ℕ}
    (hm : ∀ j, #{y | f y = some j} ≤ m) (h1 : ∀ j, k j = true → #{y | f y = some j} ≤ 1)
    {r : Bool → ℝ} (hr : 0 ≤ r) {W : Finset L' → V} (hW : IsLocallyBounded W fun y => r (k' y)) :
    IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, W Φ) fun j => attrStep m r (k j) := by
  refine AmplitudeRep.isLocallyBounded_attr f hbad (fun y => hr _) (fun j => ?_) hW
  have h2 : ∏ y with f y = some j, (1 + r (k' y)) = (1 + r (k j)) ^ #{y | f y = some j} := by
    rw [← prod_const]
    exact prod_congr rfl fun y hy => by rw [hk y j (mem_filter.1 hy).2]
  rw [h2]
  cases hj : k j with
  | false =>
    simp only [attrStep]
    rw [add_sub_cancel]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (hr false)) (hm j)
  | true =>
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right (hr true)) (h1 j hj)).trans ?_
    rw [pow_one]
    rfl

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [DecidableEq Out]
  {S : QSpec Q n Out} {ν : Out → ℝ} {e : ℝ}

/-- **The outcome law passes to the circuit with wait locations**: a fault path is good if the
locations to which its locations are attributed form a good fault path. -/
theorem SharpOn.wfill {𝒢 : Set (Finset (Fin (n + 2)))} (h : S.SharpOn 𝒢 ν) (τ : Fin (n + 2) → ℕ) :
    (S.wfill τ).SharpOn {Φ | Φ.image (S.wattr τ) ∈ 𝒢} ν := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨E, hE, fun Φ hΦ r m e z => ?_⟩
  obtain ⟨r₀, h2⟩ := S.exists_real_wfill_state τ r.real
  have h1 := h _ hΦ ⟨r.Eb, r₀⟩ m e z
  replace h2 := congrFun h2 m
  exact (congrArg (fun ρ => (fun x => ρ (x, e) z) ∈ E m) h2).mp h1

/-- **The step for wait locations** with two rates. -/
theorem SharpClose.wfill {τ : Fin (n + 2) → ℕ} {m : ℕ} (hm : ∀ j, S.wlen τ j ≤ m) {r : Bool → ℝ}
    (hr : 0 ≤ r) (h : SharpClose.{w} S (fun j => attrStep m r (S.injKind j)) ν e) :
    SharpClose.{w} (S.wfill τ) (fun y => r ((S.wfill τ).injKind y)) ν e := by
  classical
  have hc : ∀ j, #{y | some (S.wattr τ y) = some j} = S.wlen τ j := fun j => by
    simp only [Option.some_inj]
    exact S.card_fibre_wattr τ j
  refine h.step (fun Φ => Φ.image (S.wattr τ)) (fun 𝒢 hg => hg.wfill τ) fun V _ _ W hW =>
    isLocallyBounded_attrStep (fun y => some (S.wattr τ y)) (fun Φ j => by simp)
      (fun y j hy => (S.injKind_wfill τ y).trans (congrArg S.injKind (Option.some_inj.1 hy)))
      (fun j => (hc j).trans_le (hm j)) (fun j hj => ?_) hr hW
  rw [hc, S.wlen_of_isReset]
  have hj' : (S.kind j).IsInj := by simpa [injKind] using hj
  cases hk : S.kind j with
  | inj q => trivial
  | _ => rw [hk] at hj'; exact hj'.elim

/-- **The level reduction with `M` locations charged to a location** (Lemma 15.7): the rates
`attrStep M r` of the compiled circuit become `fragStep (29702496 (2 M) ^ 2) (5472 (2 M)) 1 r`. -/
theorem SharpClose.compile_attrStep [Nonempty Q] {M : ℕ} (hM : (1 : ℝ) ≤ M) {r : Bool → ℝ}
    (hr : 0 ≤ r) (hc : 29702496 * (2 * (M : ℝ)) ^ 2 * r false ≤ 1 / 2) (hω : 8 * r true ≤ 1)
    (h : SharpClose.{w} S
      (fun j => fragStep (29702496 * (2 * (M : ℝ)) ^ 2) (5472 * (2 * (M : ℝ))) 1 r
        (S.injKind j)) ν e) :
    SharpClose.{w} S.compile (fun y => attrStep M r (S.compile.injKind y)) ν e := by
  have hc0 : 0 ≤ r false := hr false
  set x := attrStep M r with hx
  have hx0 : 0 ≤ x := attrStep_nonneg M hr
  have hMc : 65424 * (M * r false) ≤ 1 := by
    have h1 : (M : ℝ) * r false ≤ M ^ 2 * r false :=
      mul_le_mul_of_nonneg_right (by nlinarith) hc0
    nlinarith
  have hx1 : x false ≤ 2 * M * r false := QHam.one_add_pow_sub_one_le M hc0 (by linarith)
  have hx0' : 0 ≤ x false := hx0 false
  refine SharpClose.compile hx0 (by linarith) hω (h.anti (fun j => ?_) fun j => ?_)
  · exact mapsTo_fragStep (by norm_num) (by norm_num) 1 hx0 _
  · have h2 : x false ^ (1 + 1) ≤ (2 * M) ^ 2 * r false ^ (1 + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hx0' hx1 2
    have hxt : x true = r true := rfl
    change fragStep 29702496 5472 1 x (S.injKind j) ≤ _
    cases S.injKind j <;> simp only [fragStep] <;> [skip; rw [hxt]] <;> linarith

end QSpec

end MemTower

end HilbertMB
