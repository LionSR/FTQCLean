/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ExchangeLayer
import FTQCLean.FT.AharonovBenOr.Network.Response.Evaluate

/-!
# Linearity at one named hardware occurrence

The rule is stable under bilinear composition on disjoint ledgers.
All comparisons concern channel maps so equivalent Kraus choices
produce the same result.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

theorem map_of_pull {M N : Device Q A B} (h : M.adjoint.map = N.adjoint.map) :
    M.map = N.map := by
  apply LinearMap.ext
  intro X
  exact Matrix.ext_iff_trace_mul_right.mpr fun _ => by rw [M.trace_map_mul, N.trace_map_mul, h]

structure SiteLinear (s : List J) (f : Hardware G J → Pull Q A B) : Prop where
  congr : ∀ {d e : Hardware G J},
    (∀ j ∈ s, ∀ g, (d.replace j g).map = (e.replace j g).map) → f d = f e
  blend : ∀ {i : J}, i ∈ s → ∀ {d e k : Hardware G J} {a b : ℂ},
    (∀ g, (d.replace i g).map = a • (e.replace i g).map + b • (k.replace i g).map) →
    (∀ j, j ≠ i → ∀ g, (d.replace j g).map = (e.replace j g).map) →
    (∀ j, j ≠ i → ∀ g, (d.replace j g).map = (k.replace j g).map) →
    f d = a • f e + b • f k

namespace SiteLinear

variable {s t : List J} {f : Hardware G J → Pull Q A B} {g : Hardware G J → Pull Q C D}

theorem post (hf : SiteLinear s f) (U : Pull Q A B →ₗ[ℂ] Pull Q C D) :
    SiteLinear s (fun d => U (f d)) where
  congr h := congrArg U (hf.congr h)
  blend := by
    intro i hi d e k a b he he' hk
    rw [hf.blend hi he he' hk, map_add, map_smul, map_smul]

theorem pair (hf : SiteLinear s f) (hg : SiteLinear t g) (hd : ∀ i ∈ s, ∀ j ∈ t, i ≠ j)
    (U : Pull Q A B →ₗ[ℂ] Pull Q C D →ₗ[ℂ] Pull Q E F) :
    SiteLinear (s ++ t) (fun d => U (f d) (g d)) where
  congr := by
    intro d e h
    rw [hf.congr (fun j hj => h j (List.mem_append_left _ hj)),
      hg.congr (fun j hj => h j (List.mem_append_right _ hj))]
  blend := by
    intro i hi d e k a b hm he hk
    rcases List.mem_append.mp hi with h | h
    · have ht (j) (hj : j ∈ t) : j ≠ i := fun e => hd _ h _ hj e.symm
      rw [hf.blend h hm he hk, map_add, map_smul, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply,
        ← hg.congr (fun j hj => he j (ht j hj)), ← hg.congr (fun j hj => hk j (ht j hj))]
    have hs (j) (hj : j ∈ s) : j ≠ i := fun e => hd _ hj _ h e
    rw [hg.blend h hm he hk, map_add, map_smul, map_smul,
      ← hf.congr (fun j hj => he j (hs j hj)), ← hf.congr (fun j hj => hk j (hs j hj))]

end SiteLinear

theorem Net.powered_linear {u : Net G J A B} (hu : u.events.Nodup) :
    SiteLinear u.events (fun d : Hardware G J => (u.powered d).map) := by
  induction u with
  | gate j g =>
    constructor
    · intro d e h
      exact h j (by simp [events]) g
    intro i hi d e k a b hm _ _
    have hj : i = j := by simpa [events] using hi
    subst i
    exact hm g
  | thenDo u v ih jh =>
    obtain ⟨h, k, p⟩ := List.nodup_append.mp hu
    have eq (d : Hardware G J) : ((u.thenDo v).powered d).map =
        (v.powered d).map.comp (u.powered d).map :=
      LinearMap.ext (KrausFamily.map_comp _ _)
    simp only [eq]
    exact (ih h).pair (jh k) p cascade.flip
  | both u v ih jh =>
    obtain ⟨h, k, p⟩ := List.nodup_append.mp hu
    have eq (d : Hardware G J) : ((u.both v).powered d).map =
        pullPair (u.powered d).map (v.powered d).map :=
      (forward_product (u.powered d) (v.powered d)).symm
    simp only [eq]
    exact (ih h).pair (jh k) p weaving
  | wires u i o ih =>
    have eq (d : Hardware G J) : ((u.wires i o).powered d).map =
        realign o i (u.powered d).map := (forward_route (u.powered d) i o).symm
    simp only [eq]
    exact (ih hu).post (realign o i)

end

end FTQCLean.AharonovBenOr.LevelReduction
