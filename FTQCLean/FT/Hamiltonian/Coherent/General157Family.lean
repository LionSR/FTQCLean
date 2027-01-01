/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Levels157Family

/-!
# Lemma 15.7 for a general protocol: families of fault-path operators and their decoders

Gottesman, Section 15.8.3. This file states the hypotheses and the conclusion of Lemma 15.7
without reference to a code, to gadgets or to a gate set. A computation is given by

* its configurations `X` (the register and the record of the outcomes);
* its locations `L`, and for every set `Φ` of locations the space `S Φ` of the amplitude vectors
  reached when the locations outside `Φ` perform their ideal operation and those of `Φ` may do
  anything;
* its readout `f : X → Rc`.

A family of fault-path operators `W Φ` maps the states of the bath to states of the computer and
the bath in `S Φ ⊗ bath`, and is locally bounded with a rate `p` (eqs. (15.59)-(15.61)). A decoder
from one computation to another is an isometry of the amplitude vectors, with junk, that respects
the readouts and maps `S Φ` to `S₀ (bad Φ)`. It turns a family of the first computation into a
family of the second one, with the same outcome distribution. Decoders compose, so the lemma
applies to every level of a concatenated protocol.

## Main definitions

* `QHam.tensSp`: the states of the computer and the bath with amplitudes in a given space.
* `QHam.IsSpanFamily`: the hypotheses of Lemma 15.7.
* `QHam.IsSpanDecoder`: a decoder from one computation to another.
* `QHam.spanFam`: the decoded family (eq. (15.67)).

## Main statements

* `QHam.IsSpanDecoder.refl`, `QHam.IsSpanDecoder.comp`: decoders compose.
* `QHam.IsSpanDecoder.isSpanFamily`: **the decoded family satisfies the hypotheses again**, with
  the rate of the images of the fault paths.
* `QHam.IsSpanDecoder.outDistQ_sum_spanFam`, `QHam.IsSpanDecoder.norm_sum_spanFam`: **the decoder
  keeps the outcome distribution and the norm**.
* `QHam.IsSpanFamily.statDist_le`: the outcome distribution of a family of a computation whose
  ideal runs have one outcome law.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312), eqs. (15.59)-(15.67), (15.97)-(15.104).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

section Space

variable {X : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The states of the computer and the bath with amplitudes in `F`**: the combinations of the
products `ξ ⊗ h` with `ξ ∈ F`. -/
def tensSp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : Submodule ℂ (X → ℂ)) : Submodule ℂ (StateSp X H) :=
  Submodule.span ℂ {w | ∃ ξ ∈ F, ∃ h : H, w = tensV ξ h}

theorem tensV_mem_tensSp {F : Submodule ℂ (X → ℂ)} {ξ : X → ℂ} (hξ : ξ ∈ F) (h : H) :
    tensV ξ h ∈ tensSp H F :=
  Submodule.subset_span ⟨ξ, hξ, h, rfl⟩

theorem tensSp_mono {F F' : Submodule ℂ (X → ℂ)} (h : F ≤ F') : tensSp H F ≤ tensSp H F' :=
  Submodule.span_mono fun _ ⟨ξ, hξ, h', hw⟩ => ⟨ξ, h hξ, h', hw⟩

end Space

section Family

variable {X Y Z L L₁ L₂ Rc J J₁ J₂ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
  [DecidableEq L₂] [Fintype J] [Fintype J₁] [Fintype J₂]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]

/-- **A locally bounded family of fault-path operators** (Gottesman, the hypotheses of Lemma 15.7,
eqs. (15.59)-(15.61)) of a computation with the amplitude spaces `S`: operators `W Φ` from the
states `H₀` of the bath to the states of the computer and the bath, one for every set `Φ` of
locations, with values in `S Φ ⊗ H` (the ideal operation outside `Φ`), such that the sum of the
`W Φ` over `Φ ⊇ T` has norm at most `p ^ |T|`. -/
structure IsSpanFamily (S : Finset L → Submodule ℂ (X → ℂ))
    (W : Finset L → H₀ →L[ℂ] StateSp X H) (p : ℝ) : Prop where
  mem : ∀ Φ h₀, W Φ h₀ ∈ tensSp H (S Φ)
  bound : IsLocallyBounded W fun _ => p

omit [DecidableEq X] in
theorem IsSpanFamily.mono {S : Finset L → Submodule ℂ (X → ℂ)}
    {W : Finset L → H₀ →L[ℂ] StateSp X H} {p p' : ℝ} (hW : IsSpanFamily S W p) (hp : 0 ≤ p)
    (h : p ≤ p') : IsSpanFamily S W p' :=
  ⟨hW.mem, fun T => (hW.bound T).trans (prod_le_prod₀ (fun _ _ => hp) fun _ _ => h)⟩

/-- **A decoder from one computation to another** (Lemma 15.7, eqs. (15.62), (15.63)): it preserves
the inner product and the readout, and maps the amplitude vectors of the fault runs on `Φ` to
combinations, over the junk, of amplitude vectors of fault runs on `bad Φ`. One decoder serves all
fault paths. -/
structure IsSpanDecoder (S : Finset L → Submodule ℂ (X → ℂ)) (S₁ : Finset L₁ → Submodule ℂ (Y → ℂ))
    (bad : Finset L → Finset L₁) (f : X → Rc) (g : Y → Rc) (J : Type) [Fintype J]
    (Dec : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)) : Prop where
  isRec : IsRecDecoder f g Dec
  mem : ∀ Φ, ∀ ξ ∈ S Φ, Dec ξ ∈ slices J (S₁ (bad Φ))

/-- The identity as a decoder, with trivial junk. -/
def idDec (X : Type) : (X → ℂ) →ₗ[ℂ] (X × Unit → ℂ) where
  toFun ξ q := ξ q.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype L] [DecidableEq L] in
/-- **The identity is a decoder.** -/
theorem IsSpanDecoder.refl (S : Finset L → Submodule ℂ (X → ℂ)) (f : X → Rc) :
    IsSpanDecoder S S (fun Φ => Φ) f f Unit (idDec X) where
  isRec := by
    refine ⟨fun ξ ξ' => ?_, fun p q h => ?_⟩
    · rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => Fintype.sum_unique _
    · have h1 : (Pi.single p 1 : X → ℂ) q.1 ≠ 0 := h
      rw [Pi.single_apply] at h1
      exact congrArg f (by_contra fun h2 => h1 (ite_eq_right h2))
  mem _ _ hξ _ := hξ

omit [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] in
/-- **Decoders compose** (Gottesman, eq. (15.94)). -/
theorem IsSpanDecoder.comp {S : Finset L → Submodule ℂ (X → ℂ)}
    {S₁ : Finset L₁ → Submodule ℂ (Y → ℂ)} {S₂ : Finset L₂ → Submodule ℂ (Z → ℂ)}
    {bad : Finset L → Finset L₁} {bad₁ : Finset L₁ → Finset L₂} {f : X → Rc} {g : Y → Rc}
    {h : Z → Rc} {D₁ : (X → ℂ) →ₗ[ℂ] (Y × J₁ → ℂ)} {D₂ : (Y → ℂ) →ₗ[ℂ] (Z × J₂ → ℂ)}
    (h₁ : IsSpanDecoder S S₁ bad f g J₁ D₁) (h₂ : IsSpanDecoder S₁ S₂ bad₁ g h J₂ D₂) :
    IsSpanDecoder S S₂ (fun Φ => bad₁ (bad Φ)) f h (J₂ × J₁) (compDec D₁ D₂) where
  isRec := h₁.isRec.comp id (fun _ => rfl) h₂.isRec
  mem Φ ξ hξ j := h₂.mem (bad Φ) _ (h₁.mem Φ ξ hξ j.2) j.1

variable {S : Finset L → Submodule ℂ (X → ℂ)} {S₁ : Finset L₁ → Submodule ℂ (Y → ℂ)}
  {bad : Finset L → Finset L₁} {f : X → Rc} {g : Y → Rc} {Dec : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)}

/-- **The decoded family** (Gottesman, eq. (15.67)): `W' Ω` is the decoder after the sum of the
operators `W Φ` over the fault paths `Φ` with `bad Φ = Ω`. The junk of the decoder is a part of the
new bath. -/
noncomputable def spanFam (hDec : IsSpanDecoder S S₁ bad f g J Dec)
    (W : Finset L → H₀ →L[ℂ] StateSp X H) (Ω : Finset L₁) : H₀ →L[ℂ] StateSp Y (StateSp J H) :=
  (decI Dec hDec.isRec.1).toContinuousLinearMap ∘L ∑ Φ with bad Φ = Ω, W Φ

omit [DecidableEq Y] [Fintype L₁] [DecidableEq L] in
theorem spanFam_apply (hDec : IsSpanDecoder S S₁ bad f g J Dec)
    (W : Finset L → H₀ →L[ℂ] StateSp X H) (Ω : Finset L₁) (h₀ : H₀) :
    spanFam hDec W Ω h₀ = decI Dec hDec.isRec.1 (∑ Φ with bad Φ = Ω, W Φ h₀) := by
  rw [spanFam, ContinuousLinearMap.comp_apply, _root_.sum_apply]
  rfl

omit [DecidableEq Y] [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁] in
/-- **The decoder on states with a bath** (Lemma 15.7, eq. (15.63)). -/
theorem IsSpanDecoder.decI_mem (hDec : IsSpanDecoder S S₁ bad f g J Dec) {Φ : Finset L}
    {Ψ : StateSp X H} (hΨ : Ψ ∈ tensSp H (S Φ)) :
    decI Dec hDec.isRec.1 Ψ ∈ tensSp (StateSp J H) (S₁ (bad Φ)) := by
  classical
  refine (Submodule.span_le (p := (tensSp (StateSp J H) (S₁ (bad Φ))).comap
    (decI Dec hDec.isRec.1).toLinearMap)).mpr ?_ hΨ
  rintro _ ⟨ξ, hξ, h, rfl⟩
  change decH Dec (tensV ξ h) ∈ tensSp (StateSp J H) (S₁ (bad Φ))
  rw [decH_tensV]
  exact Submodule.sum_mem _ fun j _ => tensV_mem_tensSp (hDec.mem Φ ξ hξ j) _

omit [DecidableEq Y] [Fintype L₁] [DecidableEq L] in
/-- **The decoded operators have values in the fault runs of the decoded computation** (Lemma 15.7,
eq. (15.63)). -/
theorem IsSpanDecoder.spanFam_mem (hDec : IsSpanDecoder S S₁ bad f g J Dec)
    {W : Finset L → H₀ →L[ℂ] StateSp X H} (hW : ∀ Φ h₀, W Φ h₀ ∈ tensSp H (S Φ))
    (Ω : Finset L₁) (h₀ : H₀) : spanFam hDec W Ω h₀ ∈ tensSp (StateSp J H) (S₁ Ω) := by
  rw [spanFam_apply, map_sum]
  refine Submodule.sum_mem _ fun Φ hΦ => ?_
  have h := hDec.decI_mem (hW Φ h₀)
  rwa [(mem_filter.mp hΦ).2] at h

omit [DecidableEq Y] [DecidableEq L] in
/-- **The decoded family is locally bounded** (Lemma 15.7), with the rates `ρ`, which can depend on
the location, of the family of the sums of the `W Φ` over the fault paths with the same image. -/
theorem IsSpanDecoder.isLocallyBounded_spanFam (hDec : IsSpanDecoder S S₁ bad f g J Dec)
    {W : Finset L → H₀ →L[ℂ] StateSp X H} {ρ : L₁ → ℝ}
    (h : IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, W Φ) ρ) :
    IsLocallyBounded (spanFam hDec W) ρ := fun T => by
  have e : ∑ Ω with T ⊆ Ω, spanFam hDec W Ω = (decI Dec hDec.isRec.1).toContinuousLinearMap ∘L
      ∑ Ω with T ⊆ Ω, ∑ Φ with bad Φ = Ω, W Φ := by
    ext h₀ : 1
    rw [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.sum_apply, map_sum]
    rfl
  rw [e, LinearIsometry.norm_toContinuousLinearMap_comp]
  exact h T

omit [DecidableEq Y] [DecidableEq L] in
/-- **The decoded family satisfies the hypotheses of the lemma again** (Lemma 15.7), with the rate
`q` of the family of the sums of the `W Φ` over the fault paths with the same image. -/
theorem IsSpanDecoder.isSpanFamily (hDec : IsSpanDecoder S S₁ bad f g J Dec)
    {W : Finset L → H₀ →L[ℂ] StateSp X H} (hW : ∀ Φ h₀, W Φ h₀ ∈ tensSp H (S Φ)) {q : ℝ}
    (h : IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, W Φ) fun _ => q) :
    IsSpanFamily S₁ (spanFam hDec W) q :=
  ⟨hDec.spanFam_mem hW, hDec.isLocallyBounded_spanFam h⟩

omit [DecidableEq Y] [DecidableEq L] in
/-- **The total operator of the decoded family** is the decoded total operator (Lemma 15.7,
eq. (15.62)). -/
theorem IsSpanDecoder.sum_spanFam (hDec : IsSpanDecoder S S₁ bad f g J Dec)
    (W : Finset L → H₀ →L[ℂ] StateSp X H) (h₀ : H₀) :
    (∑ Ω, spanFam hDec W Ω) h₀ = decI Dec hDec.isRec.1 ((∑ Φ, W Φ) h₀) := by
  rw [_root_.sum_apply, _root_.sum_apply]
  simp only [spanFam_apply]
  rw [← map_sum, sum_fiberwise]

omit [DecidableEq Y] [DecidableEq L] in
/-- **The decoded state has the norm of the state of the simulation.** -/
theorem IsSpanDecoder.norm_sum_spanFam (hDec : IsSpanDecoder S S₁ bad f g J Dec)
    (W : Finset L → H₀ →L[ℂ] StateSp X H) (h₀ : H₀) :
    ‖(∑ Ω, spanFam hDec W Ω) h₀‖ = ‖(∑ Φ, W Φ) h₀‖ := by
  rw [hDec.sum_spanFam, LinearIsometry.norm_map]

omit [DecidableEq Y] [DecidableEq L] in
/-- **The decoder keeps the outcome distribution** (Lemma 15.7, eq. (15.62)). -/
theorem IsSpanDecoder.outDistQ_sum_spanFam [DecidableEq Rc]
    (hDec : IsSpanDecoder S S₁ bad f g J Dec) (W : Finset L → H₀ →L[ℂ] StateSp X H) (h₀ : H₀)
    (o : Rc) : outDistQ g ((∑ Ω, spanFam hDec W Ω) h₀) o = outDistQ f ((∑ Φ, W Φ) h₀) o := by
  rw [hDec.sum_spanFam]
  exact (outDistQ_decH g Dec _ o).trans (outDistQ_liftH hDec.isRec _ o)

omit [DecidableEq X] in
/-- **The bad part is small, the good part is ideal** (Gottesman, eqs. (15.97)-(15.104)): let the
amplitude vectors without faults have, in pairs, a Gram form on the outcomes that is proportional
to the probability distribution `P`. For a locally bounded family with the rate `p` and an initial
state `h₀` of norm at most `1` on which the total operator has a normalized value, the outcome
distribution is within statistical distance `e (2 + 3 e)` of `P`, `e = (1 + p) ^ T - 1`, `T` the
number of locations. -/
theorem IsSpanFamily.statDist_le [Fintype Rc] [DecidableEq Rc] {f : X → Rc} {P : Rc → ℝ}
    (hP : IsProbDist P)
    (hS : ∀ ξ ∈ S ∅, ∀ ξ' ∈ S ∅, ∃ c : ℂ, ∀ o, gramQ f ξ ξ' o = c * P o)
    {W : Finset L → H₀ →L[ℂ] StateSp X H} {p : ℝ} (hW : IsSpanFamily S W p)
    {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1) (hn : ‖(∑ Φ, W Φ) h₀‖ = 1) :
    statDist (outDistQ f ((∑ Φ, W Φ) h₀)) P ≤
      ((1 + p) ^ Fintype.card L - 1) * (2 + 3 * ((1 + p) ^ Fintype.card L - 1)) := by
  obtain ⟨κ, hκ⟩ := factor_of_gram f (S := (S ∅ : Set (X → ℂ))) hS (hW.mem ∅ h₀)
  have hB := NonMarkovianThreshold.norm_sum_nonempty_le hW.bound
  rw [prod_const, card_univ] at hB
  have hB' : ‖(∑ Φ with Φ.Nonempty, W Φ) h₀‖ ≤ (1 + p) ^ Fintype.card L - 1 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hB)
  have hsplit : (∑ Φ, W Φ) h₀ = W ∅ h₀ + (∑ Φ with Φ.Nonempty, W Φ) h₀ := by
    have hempty : (univ.filter fun Φ : Finset L => ¬ Φ.Nonempty) = {∅} := by
      ext Φ
      simp [not_nonempty_iff_eq_empty]
    rw [← sum_filter_add_sum_filter_not univ (fun Φ : Finset L => Φ.Nonempty) W, hempty,
      sum_singleton, _root_.add_apply, add_comm]
  rw [hsplit] at hn ⊢
  exact statDist_outDistQ_le_of_factor _ hn hB' hP hκ

end Family

end QHam
