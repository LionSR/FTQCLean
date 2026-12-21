/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ComputationSeamStitch

/-!
# Physical substitutions propagate their own boundary radii through an arbitrary network
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

variable [DecidableEq J] {P : Book G S m}

def trace (x : Q) (hl : 1 < ℓ) (hp : Holds P c ℓ) (hw : Bounded G w)
    (u : Net G J A B) (hd : u.events.Nodup) (f : A → Rule J m 1) :
    Trace P c ℓ w u f := by
  induction u with
  | gate j g => exact atom x hl hp hw j g f
  | thenDo u v hu hv =>
    rw [Net.events] at hd
    let l := hu (List.nodup_append.mp hd).1 f
    let r := hv (List.nodup_append.mp hd).2.1 l.out
    refine ⟨r.out, stitch u.events l.marks r.marks, ?_, ?_⟩
    · intro a
      rw [Net.events, paid_stitch hd, strikes_append hd]
      have := l.charge a
      have := r.charge a
      omega
    intro a z hz
    rw [Net.events] at hz
    rw [Book.grow, Net.path, Net.path]
    obtain ⟨x, _⟩ := l.fits a z (stitch_left hz)
    obtain ⟨y, hy⟩ := r.fits a z (stitch_right hd hz)
    exact ⟨(y.compose x).restrict (grouping_serial _), hy⟩
  | both u v hu hv =>
    rw [Net.events] at hd
    let l := hu (List.nodup_append.mp hd).1 (f ∘ Sum.inl)
    let r := hv (List.nodup_append.mp hd).2.1 (f ∘ Sum.inr)
    refine ⟨Sum.elim l.out r.out, stitch u.events l.marks r.marks, ?_, ?_⟩
    · intro a
      have he : heat f a = heat (f ∘ Sum.inl) a + heat (f ∘ Sum.inr) a :=
        Fintype.sum_sum_type (fun i => ((f i).run a).toNat)
      rw [Net.events, paid_stitch hd, heat_side, strikes_append hd, he]
      have := l.charge a
      have := r.charge a
      omega
    intro a z hz
    rw [Net.events] at hz
    have he : level ℓ f a =
        Sum.elim (level ℓ (f ∘ Sum.inl) a) (level ℓ (f ∘ Sum.inr) a) := by
      funext i
      cases i <;> rfl
    rw [Book.grow, Net.path, Net.path, Net.path, level_side, he]
    obtain ⟨x, hx⟩ := l.fits a z (stitch_left hz)
    obtain ⟨y, hy⟩ := r.fits a z (stitch_right hd hz)
    refine ⟨(x.tensor y).restrict (grouping_parallel _), ?_⟩
    rintro h (i | j)
    · exact hx h i
    exact hy h j
  | wires u i o hu =>
    let l := hu hd (f ∘ i.symm)
    refine ⟨l.out ∘ o, l.marks, ?_, ?_⟩
    · intro a
      rw [Net.events, heat_comp]
      exact (l.charge a).trans_eq (congrArg (_ + ·) (heat_comp _ _ _))
    intro a z hz
    rw [Book.grow, Net.path, Net.path]
    have he : level ℓ (f ∘ i.symm) a ∘ i = level ℓ f a := by
      funext j
      simp [level]
    rw [← he]
    obtain ⟨x, hx⟩ := l.fits a z hz
    exact ⟨(x.reroute o i).restrict (grouping_route o i), fun h j => hx h (o j)⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
