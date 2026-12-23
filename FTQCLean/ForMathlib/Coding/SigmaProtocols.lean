/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Σ-protocols: Schnorr, Chaum–Pedersen and OR-proofs

We work in a group `G` of prime order `q`, written additively as a `ZMod q`-module; the
discrete logarithm of `y` to the base `g` is a witness `x` with `y = x • g`.

**Schnorr's identification protocol.** The prover sends `t = r • g`, receives a challenge `c`,
and answers `s = r + c x`; the verifier checks `s • g = t + c • y`.

* `Schnorr.complete`: honest transcripts are accepting;
* `Schnorr.extract`: **special soundness** — two accepting transcripts with the same commitment
  and different challenges yield the witness `(s - s') / (c - c')`;
* `Schnorr.unique_challenge`: if `y` has no discrete logarithm, a cheating prover can answer at
  most one challenge per commitment (soundness error `1 / q`);
* `Schnorr.hvzk`: **honest-verifier zero knowledge** — the transcript distribution for any fixed
  challenge equals that of the simulator `s ↦ (s • g - c • y, c, s)`.

**Chaum–Pedersen** proofs of equality of discrete logarithms (`ChaumPedersen.*`) and
**Cramer–Damgård–Schoenmakers OR-proofs** (`OrProof.*`) satisfy the same properties.
-/

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

namespace Schnorr

/-- The verifier's check. -/
def Accepts (g y t : G) (c s : ZMod q) : Prop := s • g = t + c • y

theorem complete {g y : G} {x : ZMod q} (hx : y = x • g) (r c : ZMod q) :
    Accepts g y (r • g) c (r + c * x) := by
  rw [Accepts, hx, add_smul, mul_smul]

/-- **Special soundness**: the witness can be extracted from two accepting transcripts. -/
theorem extract [Fact q.Prime] {g y t : G} {c c' s s' : ZMod q} (h : Accepts g y t c s)
    (h' : Accepts g y t c' s') (hc : c ≠ c') : y = ((s - s') / (c - c')) • g := by
  unfold Accepts at h h'
  have hcc : c - c' ≠ 0 := sub_ne_zero.mpr hc
  have e : (s - s') • g = (c - c') • y := by
    rw [sub_smul, sub_smul, h, h']; abel
  rw [div_eq_inv_mul, mul_smul, e, ← mul_smul, inv_mul_cancel₀ hcc, one_smul]

/-- Without a witness, each commitment admits accepting answers to at most one challenge. -/
theorem unique_challenge [Fact q.Prime] {g y t : G} (hy : ∀ x : ZMod q, y ≠ x • g)
    {c c' s s' : ZMod q}
    (h : Accepts g y t c s) (h' : Accepts g y t c' s') : c = c' := by
  by_contra hc
  exact hy _ (extract h h' hc)

/-- The honest transcript with prover randomness `r`. -/
def honest (g : G) (x r c : ZMod q) : G × ZMod q × ZMod q := (r • g, c, r + c * x)

/-- The zero-knowledge simulator. -/
def sim (g y : G) (c s : ZMod q) : G × ZMod q × ZMod q := (s • g - c • y, c, s)

theorem sim_accepts (g y : G) (c s : ZMod q) : Accepts g y (sim g y c s).1 c s := by
  simp only [Accepts, sim, sub_add_cancel]

/-- **Honest-verifier zero knowledge**: averaging any statistic over the honest transcripts
(uniform `r`) equals averaging it over simulated ones (uniform `s`). -/
theorem hvzk [NeZero q] {β : Type*} [AddCommMonoid β] {g y : G} {x : ZMod q} (hx : y = x • g)
    (c : ZMod q) (f : G × ZMod q × ZMod q → β) :
    ∑ r : ZMod q, f (honest g x r c) = ∑ s : ZMod q, f (sim g y c s) := by
  refine Fintype.sum_equiv (Equiv.addRight (c * x)) _ _ fun r => ?_
  simp only [honest, sim, Equiv.coe_addRight, hx, add_smul, ← mul_smul, add_sub_cancel_right]

end Schnorr

namespace ChaumPedersen

/-- The verifier's check for `log_g y = log_h z`. -/
def Accepts (g h y z t₁ t₂ : G) (c s : ZMod q) : Prop :=
  s • g = t₁ + c • y ∧ s • h = t₂ + c • z

theorem complete {g h y z : G} {x : ZMod q} (hy : y = x • g) (hz : z = x • h) (r c : ZMod q) :
    Accepts g h y z (r • g) (r • h) c (r + c * x) :=
  ⟨Schnorr.complete hy r c, Schnorr.complete hz r c⟩

/-- **Special soundness**: a common discrete logarithm can be extracted. -/
theorem extract [Fact q.Prime] {g h y z t₁ t₂ : G} {c c' s s' : ZMod q}
    (H : Accepts g h y z t₁ t₂ c s)
    (H' : Accepts g h y z t₁ t₂ c' s') (hc : c ≠ c') :
    y = ((s - s') / (c - c')) • g ∧ z = ((s - s') / (c - c')) • h :=
  ⟨Schnorr.extract H.1 H'.1 hc, Schnorr.extract H.2 H'.2 hc⟩

/-- If the discrete logarithms differ, each commitment answers at most one challenge. -/
theorem unique_challenge [Fact q.Prime] {g h y z t₁ t₂ : G}
    (hyz : ∀ x : ZMod q, ¬ (y = x • g ∧ z = x • h)) {c c' s s' : ZMod q}
    (H : Accepts g h y z t₁ t₂ c s) (H' : Accepts g h y z t₁ t₂ c' s') : c = c' := by
  by_contra hc
  exact hyz _ (extract H H' hc)

/-- **Honest-verifier zero knowledge** for Chaum–Pedersen proofs. -/
theorem hvzk [NeZero q] {β : Type*} [AddCommMonoid β] {g h y z : G} {x : ZMod q} (hy : y = x • g)
    (hz : z = x • h) (c : ZMod q) (f : G × G × ZMod q × ZMod q → β) :
    ∑ r : ZMod q, f (r • g, r • h, c, r + c * x) =
      ∑ s : ZMod q, f (s • g - c • y, s • h - c • z, c, s) := by
  refine Fintype.sum_equiv (Equiv.addRight (c * x)) _ _ fun r => ?_
  simp only [Equiv.coe_addRight, hy, hz, add_smul, ← mul_smul, add_sub_cancel_right]

end ChaumPedersen

namespace OrProof

/-- A transcript of the OR-proof for "I know `log_g y₀` or `log_g y₁`": commitments `t₀, t₁`,
challenge `c`, split challenges `c₀, c₁` and responses `s₀, s₁`. -/
def Accepts (g y₀ y₁ t₀ t₁ : G) (c c₀ c₁ s₀ s₁ : ZMod q) : Prop :=
  c₀ + c₁ = c ∧ Schnorr.Accepts g y₀ t₀ c₀ s₀ ∧ Schnorr.Accepts g y₁ t₁ c₁ s₁

/-- Completeness when the prover knows `log_g y₀`: branch `1` is simulated with a self-chosen
challenge `e` and response `u`, branch `0` is answered honestly. -/
theorem complete₀ {g y₀ : G} (y₁ : G) {x : ZMod q} (hx : y₀ = x • g) (r e u c : ZMod q) :
    Accepts g y₀ y₁ (r • g) (u • g - e • y₁) c (c - e) e (r + (c - e) * x) u :=
  ⟨sub_add_cancel c e, Schnorr.complete hx r (c - e), Schnorr.sim_accepts g y₁ e u⟩

/-- Completeness when the prover knows `log_g y₁`. -/
theorem complete₁ {g : G} (y₀ : G) {y₁ : G} {x : ZMod q} (hx : y₁ = x • g) (r e u c : ZMod q) :
    Accepts g y₀ y₁ (u • g - e • y₀) (r • g) c e (c - e) u (r + (c - e) * x) :=
  ⟨add_sub_cancel e c, Schnorr.sim_accepts g y₀ e u, Schnorr.complete hx r (c - e)⟩

/-- **Special soundness**: two accepting transcripts with different challenges reveal a
discrete logarithm of `y₀` or of `y₁`. -/
theorem extract [Fact q.Prime] {g y₀ y₁ t₀ t₁ : G}
    {c c₀ c₁ s₀ s₁ c' c₀' c₁' s₀' s₁' : ZMod q}
    (H : Accepts g y₀ y₁ t₀ t₁ c c₀ c₁ s₀ s₁) (H' : Accepts g y₀ y₁ t₀ t₁ c' c₀' c₁' s₀' s₁')
    (hc : c ≠ c') : (∃ x : ZMod q, y₀ = x • g) ∨ ∃ x : ZMod q, y₁ = x • g := by
  by_cases h₀ : c₀ = c₀'
  · have h₁ : c₁ ≠ c₁' := by
      intro h₁
      apply hc
      rw [← H.1, ← H'.1, h₀, h₁]
    exact Or.inr ⟨_, Schnorr.extract H.2.2 H'.2.2 h₁⟩
  · exact Or.inl ⟨_, Schnorr.extract H.2.1 H'.2.1 h₀⟩

end OrProof
