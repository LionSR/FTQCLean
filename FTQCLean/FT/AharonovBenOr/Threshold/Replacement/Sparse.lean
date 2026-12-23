/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Lift
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Boundary
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Masked

/-!
# Sparse joint replacements with arbitrary leakage

The computation and its physical readout meet at a trace preserving
cut. Every struck transition can suffer a general replacement. The
comparison uses precisely the flags supplied at the physical ports.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open SupportedChannel

variable [Finite O] [DecidableEq O]

theorem Terminal.full_before {v : Terminal G J B} {u w : Net G J A B}
    {f g : Wire B Q → O} {h : J → Bool}
    (hv : v.Records u h f g) (hu : w.path h ≤ serial (u.path h) ⊤)
    {M : Device Q A B} (hm : (v.finish w).Accounts (G.intact J) h M) (X : Act Q A A) :
    ∃ K, w.Supports (G.intact J) h K ∧ born g (M.map X) = born f (K.map X) := by
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    have he := hv.output_before (K := M) (D := D) hu (w.full_le _ hm.mem)
      (cross_pull D fun _ => Submodule.subset_span (Set.mem_singleton _))
      (Coding.identity_tp _ _) X
    rw [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
    exact ⟨M, hm.toSupports, he⟩
  obtain ⟨K, D, hk, hd, rfl⟩ := hm.stages
  exact ⟨K, hk, hv.output_before (K := K) (D := D) hu (w.full_le _ hk.mem)
    (t.full_le _ hd.mem) hd.tp X⟩

namespace Entrance

variable (a : Adapter Q T) [Nonempty S] [Nonempty A] [Nonempty B]

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}

theorem sparse_full (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {p : J → Labels m r} (ha : ∀ j, Labels.Sparse k (p j))
    {M : Device T (region S r A) (region S r B)} :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ((v.finish b).guard a).Accounts ((G.guard a).intact _) (flatten m r p) M →
      born (f ∘ R.ballot r B ∘ a.output) (M.map (density (a.input (repetition S r x)))) =
        expected u x f := by
  intro v b hm
  obtain ⟨_, _, _, hw, hs⟩ := hu
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := guard_prefix (P := P) (L := L) a r e u (flatten m r p)
  rw [Terminal.guard_finish] at hm
  obtain ⟨K, hk, eq⟩ :=
    Terminal.full_before (hv.guard a) hb hm (density (a.input (repetition S r x)))
  have he := (lifted_full (L := L) (e := e) (p := p) (M := K) a hs hp hk.mem).output
    l hl hw ha (a.compress_tp hk.tp) hs x f
  rw [a.compress_born] at he
  exact eq.trans he

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
