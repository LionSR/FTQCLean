/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GF4
import FTQCLean.Stabilizer.CheckSelection
import FTQCLean.Binary.PowerSelection

/-!
# Reducing commutation constraints using quaternary coordinates

For `2m` binary checks in `m` pairs, assume the two columns at
each site are related by one common scalar in `GF4`, independently
at each site. Then the cross terms, one from the first half and
one from the second, determine the full alternating Gram matrix.
Thus shortening a quaternary matrix requires only `m²` bits of
constraints. The local identity below is the binary coordinate
version of the Hermitian symmetry in Gottesman, §5.2.4.
-/

namespace Symp.Checks

variable {ι κ ρ : Type*} {g : κ ⊕ κ → Symp ι F2} {n d : ℕ}

/-- The second binary column is a quaternary multiple of the first
when the rows are paired. -/
def Paired (g : κ ⊕ κ → Symp ι F2) : Prop :=
  ∀ i : ι, ∃ u : GF4, ∀ j : κ,
    (⟨g (.inl j) (.inr i), g (.inr j) (.inr i)⟩ : GF4) =
      u * ⟨g (.inl j) (.inl i), g (.inr j) (.inl i)⟩

def localForm {τ : Type*} (g : τ → Symp ι F2) (i : ι) (a b : τ) : F2 :=
  g a (.inl i) * g b (.inr i) + g b (.inl i) * g a (.inr i)

/-- The rectangular cross part, viewed as `m²` bits. -/
def cross (g : κ ⊕ κ → Symp ι F2) (i : ι) (p : κ × κ) : F2 :=
  localForm g i (.inl p.1) (.inr p.2)

private theorem rectangle : ∀ u a b : GF4,
    a.re * (u * b).re + b.re * (u * a).re =
      (a.re * (u * b).im + b.im * (u * a).re) +
      (b.re * (u * a).im + a.im * (u * b).re) ∧
    a.im * (u * b).im + b.im * (u * a).im =
      a.re * (u * b).re + b.re * (u * a).re := by decide +kernel

theorem Paired.identities (hp : Paired g) (i : ι) (j k : κ) :
    localForm g i (.inl j) (.inl k) = cross g i (j, k) + cross g i (k, j) ∧
    localForm g i (.inr j) (.inr k) = localForm g i (.inl j) (.inl k) := by
  obtain ⟨u, hu⟩ := hp i
  have hh := rectangle u ⟨g (.inl j) (.inl i), g (.inr j) (.inl i)⟩
    ⟨g (.inl k) (.inl i), g (.inr k) (.inl i)⟩
  rw [← hu, ← hu] at hh
  exact hh

theorem form_pick [Fintype ρ] {τ : Type*} (g : τ → Symp ι F2) (e : ρ ↪ ι) (a b : τ) :
    form (pick g e a) (pick g e b) = ∑ i, localForm g (e i) a b := by
  rw [form_eq_add, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  rfl

theorem Paired.commute [Fintype ρ] {e : ρ ↪ ι} (hp : Paired g)
    (hz : ∀ p, ∑ i, cross g (e i) p = 0) :
    ∀ a b, form (pick g e a) (pick g e b) = 0 := by
  have hh (j k : κ) : ∑ i, localForm g (e i) (.inl j) (.inl k) = 0 := by
    simp_rw [fun i => (hp.identities (e i) j k).1, Finset.sum_add_distrib, hz, add_zero]
  rintro (j | j) (k | k)
  · rw [form_pick, hh]
  · rw [form_pick]
    exact hz (j, k)
  · rw [form_comm, form_pick]
    exact hz (k, j)
  rw [form_pick]
  simp_rw [fun i => (hp.identities (e i) j k).2, hh]

theorem Paired.shorten [Fintype ι] [Fintype κ] (hp : Paired g)
    (hu : PairUnique g) (hs : Separate g) (h : F2.Selects (cross g) n d)
    (hn : n + d ≤ Fintype.card ι) :
    ∃ S : StabCode (Fin n), S.rank ≤ 2 * Fintype.card κ ∧ S.DistGE 5 := by
  obtain ⟨e, he⟩ := h.embedding hn
  simpa only [Fintype.card_sum, two_mul] using (hu.pick e).code (hs.pick e) (hp.commute he)

end Symp.Checks
