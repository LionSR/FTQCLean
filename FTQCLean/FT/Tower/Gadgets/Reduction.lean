/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.ZInput
import FTQCLean.FT.Gadget.ExRec

/-!
# Level reduction from Pauli-frame covariance

Let `C₁` simulate `C₀`: both have the same classical output, and the output of `C₁` is the output
of `C₀` applied to a decoded record, `post₁ = post₀ ∘ dec`. Two properties of the decoder
suffice for level reduction.

1. **Noiseless simulation.** The decoder pushes the law of the ideal record of `C₁` forward to
   the law of the ideal record of `C₀`.
2. **Frame covariance.** For faults `F₁` of `C₁` confined to a fault path `Φ` there are faults
   `F₀` of `C₀` confined to the bad locations of `Φ`, and an input error `v` of `Z` type, such
   that, on every ideal record `s` of `C₁` of positive probability, decoding the record flipped
   by `F₁` gives the decoded record flipped by `v` and `F₀`:
   `dec (s + flip F₁) = dec s + flipIn v F₀`.

The input error `v` acts trivially on the input `|0…0⟩` (`Frag.recLaw_add_flipIn`); it carries
the logical errors that a fault-tolerant preparation may leave on its output block and that act
trivially on the prepared state, such as `Z̄` on `|0̄⟩` (Gottesman, Definition 10.14).

The first is a statement about the ideal circuits only; the second is the Pauli-frame content of
the exRec argument: a good exRec decodes to the ideal operation and a bad one to a Pauli fault
at its location (Gottesman, Lemma 14.5). Together they give equal outcome distributions
(`Circ.out_eq_of_frame`), which is the simulation property of a level reduction, and with the
truncated exRecs of `FT.truncBad` the level reduction itself (`levelReduces_of_frame`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3
(Lemma 14.5, Procedure 14.1, Theorem 14.6); Aliferis–Gottesman–Preskill, quant-ph/0504218,
§§4–5.

## Main statements

* `FTQCLean.Tower.Circ.sum_recLaw_flipIn`: an input error of `Z` type does not change the
  outcome distribution.
* `FTQCLean.Tower.Circ.out_eq_of_frame`: noiseless simulation and frame covariance give equal
  outcome distributions.
* `FTQCLean.Tower.levelReduces_of_frame`: level reduction of `pauliModel C₁` to `pauliModel C₀`
  with the rate `A.choose (t + 1) * q ^ (t + 1)`, for exRecs of at most `A` locations.
-/

open Finset

namespace FTQCLean.Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
/-- An input error of `Z` type does not change the outcome distribution: the outcome
distribution with the record shifted by `flipIn v F` is that of the faults `F`. -/
theorem Circ.sum_recLaw_flipIn (C : Circ Out) {v : Symp C.Q F2} (hv : Symp.x v = 0)
    (F : C.Loc → Symp C.Q F2) (x : Out) :
    ∑ s, C.frag.recLaw s * (if C.post (s + C.frag.flipIn v F) = x then (1 : ℝ) else 0) =
      C.out F x := by
  rw [C.out_eq, C.frag.flipIn_eq_add_flip]
  refine Fintype.sum_equiv (Equiv.addRight (C.frag.flipIn v 0)) _ _ fun s => ?_
  simp only [Equiv.coe_addRight, C.frag.recLaw_add_flipIn hv, add_assoc]

omit [Fintype Out] in
/-- **Equal outcome distributions from frame covariance.** If the output of `C₁` is the output of
`C₀` after the decoder `dec`, the decoder pushes the ideal record law of `C₁` to that of `C₀`,
and on the support of the ideal record law of `C₁` the flip caused by `F₁` decodes to the flip
caused by the input error `v` of `Z` type and the faults `F₀`, then `C₁` with faults `F₁` and
`C₀` with faults `F₀` have the same outcome distribution. -/
theorem Circ.out_eq_of_frame {C₁ C₀ : Circ Out} (dec : (C₁.Loc → F2) → (C₀.Loc → F2))
    (hpost : ∀ s, C₁.post s = C₀.post (dec s))
    (hlaw : ∀ s₀, ∑ s₁ with dec s₁ = s₀, C₁.frag.recLaw s₁ = C₀.frag.recLaw s₀)
    {F₁ : C₁.Loc → Symp C₁.Q F2} {F₀ : C₀.Loc → Symp C₀.Q F2} {v : Symp C₀.Q F2}
    (hv : Symp.x v = 0)
    (hcov : ∀ s₁, C₁.frag.recLaw s₁ ≠ 0 →
      dec (s₁ + C₁.frag.flip F₁) = dec s₁ + C₀.frag.flipIn v F₀) :
    C₁.out F₁ = C₀.out F₀ := by
  funext x
  rw [C₁.out_eq, ← C₀.sum_recLaw_flipIn hv]
  calc ∑ s₁, C₁.frag.recLaw s₁ * (if C₁.post (s₁ + C₁.frag.flip F₁) = x then 1 else 0)
      = ∑ s₁, C₁.frag.recLaw s₁ *
          (if C₀.post (dec s₁ + C₀.frag.flipIn v F₀) = x then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun s₁ _ => ?_
        by_cases h : C₁.frag.recLaw s₁ = 0
        · rw [h, zero_mul, zero_mul]
        · rw [hpost, hcov s₁ h]
    _ = ∑ s₀, ∑ s₁ with dec s₁ = s₀, C₁.frag.recLaw s₁ *
          (if C₀.post (dec s₁ + C₀.frag.flipIn v F₀) = x then (1 : ℝ) else 0) :=
        (sum_fiberwise_of_maps_to (g := dec) (fun _ _ => mem_univ _) _).symm
    _ = ∑ s₀, C₀.frag.recLaw s₀ *
          (if C₀.post (s₀ + C₀.frag.flipIn v F₀) = x then 1 else 0) := by
        refine sum_congr rfl fun s₀ _ => ?_
        rw [← hlaw s₀, sum_mul]
        refine sum_congr rfl fun s₁ hs₁ => ?_
        rw [(mem_filter.mp hs₁).2]

/-- **The simulation property of a level reduction from frame covariance**: under noiseless
simulation, if every admissible fault of `C₁` on the fault path `Φ` has a frame-covariant
admissible fault of `C₀` on `bad Φ`, every realization of `pauliModel C₁` on `Φ` has the outcome
distribution of a realization of `pauliModel C₀` on `bad Φ` (Gottesman, Lemma 14.5). -/
theorem sim_of_frame {C₁ C₀ : Circ Out} (dec : (C₁.Loc → F2) → (C₀.Loc → F2))
    (hpost : ∀ s, C₁.post s = C₀.post (dec s))
    (hlaw : ∀ s₀, ∑ s₁ with dec s₁ = s₀, C₁.frag.recLaw s₁ = C₀.frag.recLaw s₀)
    (bad : Finset C₁.Loc → Finset C₀.Loc)
    (hframe : ∀ Φ F₁, C₁.frag.Adm Φ F₁ → ∃ F₀ v, C₀.frag.Adm (bad Φ) F₀ ∧ Symp.x v = 0 ∧
      ∀ s₁, C₁.frag.recLaw s₁ ≠ 0 → dec (s₁ + C₁.frag.flip F₁) = dec s₁ + C₀.frag.flipIn v F₀)
    {Φ : Finset C₁.Loc} (r : (pauliModel C₁).Real Φ) :
    ∃ r' : (pauliModel C₀).Real (bad Φ), (pauliModel C₀).out r' = (pauliModel C₁).out r := by
  obtain ⟨F₀, v, hF₀, hv, hcov⟩ := hframe Φ r.val r.property
  exact ⟨⟨F₀, hF₀⟩, (Circ.out_eq_of_frame dec hpost hlaw hv hcov).symm⟩

/-- **Level reduction from frame covariance** (Gottesman, Theorem 14.6 with eq. (14.49);
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5 for `t = 1` and §9 for general `t`). Let the
exRecs `E L` of the locations of `C₀` have at most `A` locations of `C₁`, and let the bad
locations be those whose truncated exRec contains at least `t + 1` faults (`FT.truncBad`, along
the time order of `C₀`). Under noiseless simulation and frame covariance for these bad
locations, adversarial noise of rate `q` on `pauliModel C₁` is simulated by adversarial noise of
rate `A.choose (t + 1) * q ^ (t + 1)` on `pauliModel C₀`. -/
theorem levelReduces_of_frame (t : ℕ) {I : Type*} [Fintype I] {C₁ C₀ : Circ Out}
    (dec : (C₁.Loc → F2) → (C₀.Loc → F2)) (hpost : ∀ s, C₁.post s = C₀.post (dec s))
    (hlaw : ∀ s₀, ∑ s₁ with dec s₁ = s₀, C₁.frag.recLaw s₁ = C₀.frag.recLaw s₀)
    (E : C₀.Loc → Finset C₁.Loc)
    (hframe : ∀ Φ F₁, C₁.frag.Adm Φ F₁ → ∃ F₀ v,
      C₀.frag.Adm (FT.truncBad E t C₀.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
      ∀ s₁, C₁.frag.recLaw s₁ ≠ 0 → dec (s₁ + C₁.frag.flip F₁) = dec s₁ + C₀.frag.flipIn v F₀)
    {A : ℕ} (hA : ∀ L, #(E L) ≤ A) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (pauliModel C₁) (pauliModel C₀) q (A.choose (t + 1) * q ^ (t + 1)) :=
  FT.levelReduces_ofExRec E t C₀.frag.order C₀.frag.nodup
    (fun r => sim_of_frame dec hpost hlaw _ hframe r) hA hq

end FTQCLean.Tower
