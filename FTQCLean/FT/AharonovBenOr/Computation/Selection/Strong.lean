/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Certified
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Retained
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Stochastic

/-!
# A logical test for the full marked replacement space
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] {u : Net G J A B} {p : J → Bool}

variable [Nonempty Q] {t : Chain m w r (univ : Finset J)} {D : Companion G}

/-- A unital element of the full marked space suffices. This allows
linear comparison maps after restricting a noisy input to one basis word. -/
def Strong (c : Code Q S) (v : Script H S S) (P : Book G S m)
    (u : Net G J A B) (t : Chain m w r (univ : Finset J)) :=
  ∀ F, t.project F = ∅ → ∀ K : Pull Q (region S r A) (region S r B),
    K ∈ (P.compile r u).full (G.intact _) (flatten m r (marks F)) → K 1 = 1 →
      ∀ M : Act Q B B, (repeatedEncode c r A).adjoint.map
        (K ((repeatedRead c v r B).adjoint.map M)) = u.ideal.adjoint.map M

theorem Trimmed.strong {y : Net G J A C} {o : B → C}
    (h : Trimmed c v P y p t) (hr : RecoveryRange c v)
    (hy : y.Simple) (hs : Shadow D id o u y) (ha : P.Aligned D)
    (hu : ∀ i ∈ u.events, p i) : Strong c v P u t := by
  intro F hF K hm ht M
  have hh := hs.compile ha r
  rw [regionMap_id] at hh
  rw [← full_restrict _ (enclosed_scope P hu r)] at hm
  obtain ⟨N, hn, he⟩ := hh.full (Classical.arbitrary Q) _ hm
  obtain ⟨z, hz⟩ := h.pure hy hF (Net.full_le _ _ hn)
  have h1 := he 1
  rw [expose_id] at h1
  rw [expose_one, ht] at h1
  have hi := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    pull_one _ (repeatedEncode_tp _ _ _), LinearMap.smul_apply, pull_one _ y.ideal_tp] at hi
  let x : Wire A Q := fun _ => Classical.arbitrary Q
  have hu : z = 1 := by
    have hdiag := congrArg (fun Z : Act Q A A => Z x x) hi
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, expose_id, hm, expose_id] at hv

theorem strong_recursion [Nonempty B] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ ≤ q) (hp : Holds P c ℓ) (hw : Bounded G w)
    (hs : P.Schedule d b) (ha : P.Aligned D) (r : ℕ)
    (hu : Completed D u) {o : B ↪ J} (hn : (Terminal.root G o).Paid u) :
    ∃ t : Chain m w r univ, Strong c v P u t := by
  let i := Classical.arbitrary B
  let p := fun j => decide (j ≠ o i)
  have hc' (j) (hj : j ∈ u.events) : p j := by
    change decide (j ≠ o i) = true
    exact decide_eq_true fun he => hn.fresh i (he ▸ hj)
  obtain ⟨_, _, y, hy, hx⟩ := hu
  obtain ⟨z, hz, hz', hm⟩ := hide_spares hx hy (o i) (by simp [p] : p (o i) = false)
  rw [List.filter_eq_self.mpr hc'] at hm
  obtain ⟨t, ht⟩ := trimmed_recursion hc hl hk (Classical.arbitrary Q) hp hs hw r z
    (p := p) (by rw [hm]; exact hn.once)
  exact ⟨t, ht.strong hr hz' hz ha hc'⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
