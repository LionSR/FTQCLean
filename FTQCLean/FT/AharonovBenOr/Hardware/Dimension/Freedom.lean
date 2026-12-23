/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Injection

/-!
# Transporting stability of a classical report

This works even for surjective embeddings and all output masks.
It does not rely on reserving a distinguished invalid digit string.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

namespace Adapter

variable (a : Adapter Q T)

theorem inject_path (u : Net G J A B) (h : J → Bool) :
    u.path h ≤ ((u.guard a).path h).comap a.inject := by
  induction u with
  | gate j g =>
    change (if h j then ⊤ else alphabetSpace G g) ≤
      (if h j then ⊤ else alphabetSpace (G.guard a) g).comap a.inject
    cases h j
    · exact fun _ hm => a.inject_gate (G := G) g hm
    intro M _
    exact (show a.inject M ∈ (⊤ : Space T (G.output g) (G.input g)) from Submodule.mem_top)
  | thenDo u v hu hv =>
    rw [Net.path, Net.guard, Net.path]
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, inject_mul]
    exact serial_mem (hv hm) (hu hn)
  | both u v hu hv =>
    rw [Net.path, Net.guard, Net.path]
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, inject_beside]
    exact parallel_mem (hu hm) (hv hn)
  | wires u i o hu =>
    rintro _ ⟨M, hm, rfl⟩
    change a.inject (rename o i M) ∈ route o i ((u.guard a).path h)
    rw [inject_rename]
    exact route_mem _ _ (hu hm)

theorem extend_change (β : B → Bool) {R : B → Mat Q Q} (hr : Allows Scalar β R) :
    ∃ W : B → Mat T T, Allows Scalar β W ∧ bank W * a.put B = a.put B * bank R := by
  let E := Matrix.basisInclusion a.embed
  have he : Eᴴ * E = 1 := Matrix.basisInclusion_isIsometry _
  have split (j : B) : ∃ W : Mat T T, (β j = false → Scalar W) ∧ W * E = E * R j := by
    cases hj : β j
    · obtain ⟨z, hz⟩ := hr _ hj
      exact ⟨z • 1, fun _ => ⟨z, rfl⟩, by
        rw [hz, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]⟩
    exact ⟨E * R j * Eᴴ, fun h => by contradiction,
      by rw [Matrix.mul_assoc, he, Matrix.mul_one]⟩
  choose W hw heq using split
  exact ⟨W, hw, by rw [put, bank_mul, bank_mul]; exact congrArg bank (funext heq)⟩

theorem left {u : Net G J A B} {h : J → Bool} {β : B → Bool}
    (hl : LeftClosed ((u.guard a).path h) β) : LeftClosed (u.path h) β := by
  intro M hm R hr
  obtain ⟨W, hw, he⟩ := a.extend_change β hr
  have hv : a.inject M ∈ (u.guard a).path h := a.inject_path u h hm
  have he' : a.take B * (bank W * a.inject M) * a.put A ∈ u.path h :=
    (a.fit u h).remove (fun _ => ⟨Sum.inl (), rfl⟩) (fun _ => rfl) (hl hv hw)
  change a.take B * (bank W * (a.put B * M * a.take A)) * a.put A ∈ u.path h at he'
  simp only [Matrix.mul_assoc] at he'
  rw [a.retract, Matrix.mul_one, ← Matrix.mul_assoc (bank W), he,
    Matrix.mul_assoc, ← Matrix.mul_assoc (a.take B), a.retract, Matrix.one_mul] at he'
  exact he'

theorem stable {u : Net G J A B} {h : J → Bool} {f : Wire B Q → O}
    (hf : Stable (u.path h) f) : Stable ((u.guard a).path h) (f ∘ a.output) :=
  fun β hl _ _ hx hy =>
    hf β (a.left hl) _ _ (Adapter.population (a.fit u h) hx)
      (fun i hi => congrArg a.report (hy i hi))

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
