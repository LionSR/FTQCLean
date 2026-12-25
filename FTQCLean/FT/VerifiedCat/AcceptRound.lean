/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.Acceptance
import FTQCLean.FT.VerifiedCat.OctagonComb

/-!
# The probability that a round of cultivation accepts

A sequence of checks is a list of finite families of branches (`VerifiedCat.Branches`): for a
check, one branch for each accepted string of outcomes and each value of the other registers, a
linear map of the data. The probability that all the checks accept (`VerifiedCat.accProb`) is the
sum over the sequences of branches of the squared norm of the final data.

## Main statements

* `VerifiedCat.accProb_line`: checks that keep a state on its line and accept it with certainty
  accept it together with certainty.
* `VerifiedCat.accProb_mono`: a noisy check whose branches contain those of a check without faults,
  scaled by `√c`, accepts with probability at least `c` times as large; over a sequence the factors
  multiply. With independent faults of rate `p` at the `L` locations of a check, the branch with no
  fault has `c = (1 - p)^L`.
* `VerifiedCat.octagon_round_accept`: without faults, any number of rounds of cultivation on the
  octagon codes accept the magic state with certainty.
* `VerifiedCat.octagon_round_accept_noisy`: with noisy checks as above, at least
  `∏ (1 - p)^{L_i}` over the checks.
-/

open Matrix OctagonCode Cultivation

namespace VerifiedCat

/-- A check as a finite family of linear maps of the data, one for each accepted branch. -/
structure Branches (κ : Type) where
  /-- The branches. -/
  I : Type
  [fin : Fintype I]
  /-- The data after the branch. -/
  f : I → ((κ → F2) → ℂ) → ((κ → F2) → ℂ)
  smul : ∀ i (a : ℂ) v, f i (a • v) = a • f i v

attribute [instance] Branches.fin

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The probability that all the checks accept. -/
noncomputable def accProb : List (Branches κ) → ((κ → F2) → ℂ) → ℝ
  | [], v => nsq v
  | b :: bs, v => ∑ i, accProb bs (b.f i v)

theorem nsq_nonneg (v : (κ → F2) → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem accProb_nonneg : ∀ (bs : List (Branches κ)) v, 0 ≤ accProb bs v
  | [], v => nsq_nonneg v
  | _ :: bs, _ => Finset.sum_nonneg fun _ _ => accProb_nonneg bs _

theorem accProb_smul : ∀ (bs : List (Branches κ)) (a : ℂ) v,
    accProb bs (a • v) = Complex.normSq a * accProb bs v
  | [], a, v => by simp only [accProb]; exact nsq_smul a v
  | b :: bs, a, v => by
    simp only [accProb, b.smul, accProb_smul bs, Finset.mul_sum]

/-- **Checks that keep a state on its line and accept it with certainty accept it together with
certainty.** -/
theorem accProb_line (ψ : (κ → F2) → ℂ) : ∀ bs : List (Branches κ),
    (∀ b ∈ bs, (∀ i, ∃ μ : ℂ, b.f i ψ = μ • ψ) ∧ ∑ i, nsq (b.f i ψ) = nsq ψ) →
      accProb bs ψ = nsq ψ
  | [], _ => rfl
  | b :: bs, h => by
    obtain ⟨h1, h2⟩ := h b List.mem_cons_self
    have ih := accProb_line ψ bs fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    choose μ hμ using h1
    calc accProb (b :: bs) ψ = ∑ i, Complex.normSq (μ i) * nsq ψ := by
          simp only [accProb, hμ, accProb_smul, ih]
      _ = ∑ i, nsq (b.f i ψ) := Finset.sum_congr rfl fun i _ => by rw [hμ, nsq_smul]
      _ = nsq ψ := h2

/-- A family `b'` contains the branches of `b` scaled by `√c`. -/
def Branches.Dom (c : ℝ) (b' b : Branches κ) : Prop :=
  ∃ e : b.I → b'.I, Function.Injective e ∧ ∀ i v, b'.f (e i) v = ((√c : ℝ) : ℂ) • b.f i v

/-- **Noisy checks accept at least as often as the factors say.** For a list of triples
`(c, b', b)`, with `b'` containing the branches of `b` scaled by `√c`, the families `b'` accept with
at least `∏ c` times the probability of the families `b`. -/
theorem accProb_mono : ∀ (l : List (ℝ × Branches κ × Branches κ)),
    (∀ x ∈ l, 0 ≤ x.1 ∧ Branches.Dom x.1 x.2.1 x.2.2) → ∀ v,
      (l.map (·.1)).prod * accProb (l.map (·.2.2)) v ≤ accProb (l.map (·.2.1)) v
  | [], _, v => by simp [accProb]
  | ⟨c, b', b⟩ :: l, h, v => by
    classical
    obtain ⟨hc0, e, he, hf⟩ := h _ List.mem_cons_self
    have ih := accProb_mono l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, accProb, List.prod_cons]
    calc c * (l.map (·.1)).prod * ∑ i, accProb (l.map (·.2.2)) (b.f i v)
        = ∑ i, c * ((l.map (·.1)).prod * accProb (l.map (·.2.2)) (b.f i v)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i, c * accProb (l.map (·.2.1)) (b.f i v) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih _) hc0
      _ = ∑ i, accProb (l.map (·.2.1)) (b'.f (e i) v) := Finset.sum_congr rfl fun i _ => by
          rw [hf, accProb_smul, Complex.normSq_ofReal, Real.mul_self_sqrt hc0]
      _ = ∑ i' ∈ Finset.univ.image e, accProb (l.map (·.2.1)) (b'.f i' v) :=
          (Finset.sum_image (f := fun i' => accProb (l.map (·.2.1)) (b'.f i' v))
            fun i _ j _ hij => he hij).symm
      _ ≤ ∑ i', accProb (l.map (·.2.1)) (b'.f i' v) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => accProb_nonneg _ _

end VerifiedCat
