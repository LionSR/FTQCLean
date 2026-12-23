/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Ideal

/-!
# Labels of proof-only hardware can repeat and cannot introduce faults
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {c : Code Q S} {P : Book G S m} {p : J → Bool}

def watch [DecidableEq J] (x : Q) (hl : 1 < ℓ) (hp : Holds P c ℓ) (hw : Bounded G w)
    (u : Net G J A B) (p : J → Bool)
    (hd : (u.events.filter p).Nodup) (f : A → Rule J m 1) :
    Watch P c ℓ w u p f := by
  induction u with
  | gate j g =>
    by_cases hj : p j
    · exact seen j g f hj (atom x hl hp hw j g f)
    exact unseen hl.le hp j g f (Bool.eq_false_iff.mpr hj)
  | thenDo u v hu hv =>
    rw [Net.events, List.filter_append] at hd
    let l := hu (List.nodup_append.mp hd).1 f
    let r := hv (List.nodup_append.mp hd).2.1 l.out
    refine ⟨r.out, stitch (u.events.filter p) l.marks r.marks, ?_, ?_⟩
    · intro a
      rw [Net.events, List.filter_append, paid_stitch hd, strikes_append hd]
      have := l.charge a
      have := r.charge a
      omega
    intro a z hz
    rw [Net.events, List.filter_append] at hz
    rw [Book.grow, Net.path, Net.path]
    obtain ⟨x, _⟩ := l.fits a z (stitch_left hz)
    obtain ⟨y, hy⟩ := r.fits a z (stitch_right hd hz)
    exact ⟨(y.compose x).restrict (grouping_serial _), hy⟩
  | both u v hu hv =>
    rw [Net.events, List.filter_append] at hd
    let l := hu (List.nodup_append.mp hd).1 (f ∘ Sum.inl)
    let r := hv (List.nodup_append.mp hd).2.1 (f ∘ Sum.inr)
    refine ⟨Sum.elim l.out r.out, stitch (u.events.filter p) l.marks r.marks, ?_, ?_⟩
    · intro a
      have he : heat f a = heat (f ∘ Sum.inl) a + heat (f ∘ Sum.inr) a :=
        Fintype.sum_sum_type (fun i => ((f i).run a).toNat)
      rw [Net.events, List.filter_append, paid_stitch hd, heat_side, strikes_append hd, he]
      have := l.charge a
      have := r.charge a
      omega
    intro a z hz
    rw [Net.events, List.filter_append] at hz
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
