/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Greedy

/-!
# The greedy matching decoder fails on `O(d ^ log_3 2)` errors, for every code of distance `d`

Let `d` be the least weight of a relative cycle outside the stabilizer space `S`. We put a Cantor
set of errors on a shortest nontrivial cycle, or path between two boundary vertices, and show that
**every** run of the greedy decoder closes all the gaps, so that it completes the nontrivial cycle.

* `Sparse d G`: a set `G` of gaps in `[0, d]`, each shorter than its distance from `0`, from `d`
  (unless it ends there), and, for two gaps, the shorter one shorter than their distance.
* `not_mem_of_decodes`: every run fails on the errors in the complement of a sparse set of gaps.
* `exists_error_forall_fail`: there is an error of weight at most `3 (d/2) ^ log_3 2` on which
  every run fails; `exists_error_forall_fail_three_pow`: of weight at most
  `2 ^ (k + 1) = d ^ log_3 2` if `d = 3 ^ (k + 1)`.
* `greedyRadius_bounds`: so the least weight of an error on which greedy can fail lies between
  `(d/2) ^ log_3 2` and `3 (d/2) ^ log_3 2` without boundary, and between `(d/4) ^ log_3 2` and
  `3 (d/2) ^ log_3 2` if all closed walks are trivial: the exponent `log_3 2` is exact.

No geometry of the code is used: that walks off the cycle cannot help the decoder follows from the
minimality of `d`.

Sources: the pattern goes back to Reingold and Tarjan, SIAM J. Comput. 10, 676 (1981). For the
planar code Wootton, arXiv:1310.2393, uses it with gaps one less than the clusters, as here, for
about `(L/2) ^ log_3 2` errors at suitable sizes; Yoshida, Lake and Yamasaki, arXiv:2602.20238,
Methods, "Effective distance of the greedy decoder", have weight at most
`3.803 (d - 3/4) ^ log_3 2` for every `d`. New here are the proof for every code, and for every `d`
the smaller constant. A code with boundary whose shortest nontrivial cycle is a closed walk is not
covered.
-/

open Finset Peeling

namespace GreedyMatching

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]
variable {S : Submodule F2 (E → F2)} {d : ℕ}

/-! ### A shortest nontrivial cycle -/

section Cycle

/-- The vector of the edges `ε a, …, ε (b - 1)`. -/
def seg (ε : ℕ → E) (a b : ℕ) : E → F2 := ∑ i ∈ Ico a b, Pi.single (ε i) 1

variable (ends O S d) in
/-- A shortest nontrivial cycle `γ 0, γ 1, …, γ d` along the edges `ε 0, …, ε (d - 1)`: closed, in a
graph without open vertices, or between two open vertices. -/
structure ShortCycle (γ : ℕ → V) (ε : ℕ → E) : Prop where
  joins : ∀ i < d, Joins ends (ε i) (γ i) (γ (i + 1))
  ends_eq : (γ 0 = γ d ∧ ∀ x, ¬ O x) ∨ (O (γ 0) ∧ O (γ d))
  notMem : seg ε 0 d ∉ S
  minimal : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S

omit [Fintype E] in
theorem seg_add_seg (ε : ℕ → E) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    seg ε a b + seg ε b c = seg ε a c := sum_Ico_consecutive _ hab hbc

variable {γ : ℕ → V} {ε : ℕ → E}

/-- The part of the cycle from `γ a` to `γ b`, as a walk. -/
theorem ShortCycle.walk (h : ShortCycle ends O S d γ ε) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ d) :
    ∃ l, Walk ends (γ a) (γ b) l ∧ l.length = b - a ∧ vec l = seg ε a b := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨[], .nil _, by simp, by simp [seg]⟩
  | succ b hab ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih (by omega)
    refine ⟨l ++ [ε b], h1.append (.cons (h.joins b (by omega)) (.nil _)), ?_, ?_⟩
    · simp [h2]; omega
    · rw [vec_append, h3, seg, seg, sum_Ico_succ_top hab]
      simp

/-- A walk between two vertices of the cycle is homologous to the part between them, or to the
rest, and it is long if the corresponding cycle is nontrivial. -/
theorem ShortCycle.chord (h : ShortCycle ends O S d γ ε) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ d)
    {j : List E} (hj : Walk ends (γ a) (γ b) j) (h1 : j.length < b - a) :
    d ≤ j.length + (b - a) := by
  by_contra hlt
  obtain ⟨l₁, w₁, e₁, v₁⟩ := h.walk hab hb
  obtain ⟨l₀, w₀, e₀, v₀⟩ := h.walk (Nat.zero_le a) (hab.trans hb)
  obtain ⟨l₂, w₂, e₂, v₂⟩ := h.walk hb le_rfl
  have m1 := (vec_mem_or_le h.minimal (hj.append w₁.reverse) (Or.inl rfl)).resolve_right
    (by simp; omega)
  have m2 := (vec_mem_or_le h.minimal (w₀.append (hj.append w₂))
    (h.ends_eq.imp (fun h => h.1) id)).resolve_right (by simp; omega)
  refine h.notMem ?_
  have := S.add_mem m1 m2
  rw [← seg_add_seg ε (Nat.zero_le a) (hab.trans hb), ← seg_add_seg ε hab hb]
  have e : vec (j ++ l₁.reverse) + vec (l₀ ++ (j ++ l₂)) =
      seg ε 0 a + (seg ε a b + seg ε b d) := by
    simp only [vec_append, vec_reverse, v₀, v₁, v₂]
    have := F2.vec_add_self (vec j)
    linear_combination (exp := 1) this
  rwa [e] at this

theorem ShortCycle.injective (h : ShortCycle ends O S d γ ε) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ d) : γ a ≠ γ b := by
  intro he
  have := h.chord hab.le hb (j := []) (he ▸ .nil _) (by simp; omega)
  simp at this
  omega

theorem ShortCycle.not_open (h : ShortCycle ends O S d γ ε) {a : ℕ} (ha : 1 ≤ a) (had : a < d) :
    ¬ O (γ a) := by
  intro ho
  rcases h.ends_eq with ⟨-, h'⟩ | ⟨h0, hd⟩
  · exact h' _ ho
  obtain ⟨l₀, w₀, e₀, v₀⟩ := h.walk (Nat.zero_le a) had.le
  obtain ⟨l₂, w₂, e₂, v₂⟩ := h.walk had.le le_rfl
  have m1 := (vec_mem_or_le h.minimal w₀ (Or.inr ⟨h0, ho⟩)).resolve_right (by omega)
  have m2 := (vec_mem_or_le h.minimal w₂ (Or.inr ⟨ho, hd⟩)).resolve_right (by omega)
  refine h.notMem ?_
  rw [← seg_add_seg ε (Nat.zero_le a) had.le, ← v₀, ← v₂]
  exact S.add_mem m1 m2

/-- A walk from the cycle to the boundary, shorter than the distance along the cycle to `γ 0`,
can only be as long as the distance along the cycle to `γ d`. -/
theorem ShortCycle.exit (h : ShortCycle ends O S d γ ε) {a : ℕ} (had : a ≤ d) {o : V} (ho : O o)
    {j : List E} (hj : Walk ends (γ a) o j) (h1 : j.length < a) : d ≤ j.length + a := by
  by_contra hlt
  rcases h.ends_eq with ⟨-, h'⟩ | ⟨h0, hd⟩
  · exact h' _ ho
  obtain ⟨l₀, w₀, e₀, v₀⟩ := h.walk (Nat.zero_le a) had
  obtain ⟨l₂, w₂, e₂, v₂⟩ := h.walk had le_rfl
  have m1 := (vec_mem_or_le h.minimal (w₀.append hj) (Or.inr ⟨h0, ho⟩)).resolve_right
    (by simp; omega)
  have m2 := (vec_mem_or_le h.minimal (hj.reverse.append w₂) (Or.inr ⟨ho, hd⟩)).resolve_right
    (by simp; omega)
  refine h.notMem ?_
  have := S.add_mem m1 m2
  rw [← seg_add_seg ε (Nat.zero_le a) had]
  have e : vec (l₀ ++ j) + vec (j.reverse ++ l₂) = seg ε 0 a + seg ε a d := by
    simp only [vec_append, vec_reverse, v₀, v₂]
    have := F2.vec_add_self (vec j)
    linear_combination (exp := 1) this
  rwa [e] at this

end Cycle

/-! ### Sparse sets of gaps -/

section Gaps

/-- A **sparse** set of gaps `[p, q]` in `[0, d]`. -/
structure Sparse (d : ℕ) (G : Finset (ℕ × ℕ)) : Prop where
  lt : ∀ g ∈ G, g.1 < g.2
  le : ∀ g ∈ G, g.2 ≤ d
  left : ∀ g ∈ G, g.2 - g.1 < g.1
  right : ∀ g ∈ G, g.2 = d ∨ g.2 - g.1 < d - g.2
  apart : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' →
    g.2 + min (g.2 - g.1) (g'.2 - g'.1) < g'.1 ∨ g'.2 + min (g.2 - g.1) (g'.2 - g'.1) < g.1

theorem Sparse.subset {G H : Finset (ℕ × ℕ)} (h : Sparse d G) (hH : H ⊆ G) : Sparse d H where
  lt g hg := h.lt g (hH hg)
  le g hg := h.le g (hH hg)
  left g hg := h.left g (hH hg)
  right g hg := h.right g (hH hg)
  apart g hg g' hg' := h.apart g (hH hg) g' (hH hg')

variable (O) in
/-- The ends of the gaps, without the open ones. -/
def gapEnds (γ : ℕ → V) (H : Finset (ℕ × ℕ)) : Finset V :=
  (H.image (fun g => γ g.1) ∪ H.image (fun g => γ g.2)).filter (¬ O ·)

theorem mem_gapEnds {γ : ℕ → V} {H : Finset (ℕ × ℕ)} {v : V} :
    v ∈ gapEnds O γ H ↔ (∃ g ∈ H, ∃ a, (a = g.1 ∨ a = g.2) ∧ γ a = v) ∧ ¬ O v := by
  simp only [gapEnds, mem_filter, mem_union, mem_image]
  constructor
  · rintro ⟨⟨g, hg, h⟩ | ⟨g, hg, h⟩, hv⟩
    · exact ⟨⟨g, hg, _, Or.inl rfl, h⟩, hv⟩
    · exact ⟨⟨g, hg, _, Or.inr rfl, h⟩, hv⟩
  · rintro ⟨⟨g, hg, a, rfl | rfl, h⟩, hv⟩
    · exact ⟨Or.inl ⟨g, hg, h⟩, hv⟩
    · exact ⟨Or.inr ⟨g, hg, h⟩, hv⟩

variable {γ : ℕ → V} {ε : ℕ → E} {G H : Finset (ℕ × ℕ)}

/-- Different ends of gaps are different vertices. -/
theorem Sparse.eq_of_eq (hc : ShortCycle ends O S d γ ε) (h : Sparse d G) {g g' : ℕ × ℕ}
    (hg : g ∈ G) (hg' : g' ∈ G) {a b : ℕ} (ha : a = g.1 ∨ a = g.2) (hb : b = g'.1 ∨ b = g'.2)
    (hab : γ a = γ b) : g = g' ∧ a = b := by
  have h1 := h.lt g hg
  have h2 := h.lt g' hg'
  have h3 := h.le g hg
  have h4 := h.le g' hg'
  have h5 := h.left g hg
  have h6 := h.left g' hg'
  have hab' : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hc.injective (by omega) h (by omega))
    · exact h
    · exact absurd hab.symm (hc.injective (by omega) h (by omega))
  refine ⟨?_, hab'⟩
  by_contra hne
  have := h.apart g hg g' hg' hne
  omega

/-- Closing a gap removes its ends. -/
theorem Sparse.gapEnds_erase (hc : ShortCycle ends O S d γ ε) (h : Sparse d H) {g : ℕ × ℕ}
    (hg : g ∈ H) {x y : V} (hx : x = γ g.1) (hy : y = γ g.2 ∨ (O y ∧ O (γ g.2))) :
    ((gapEnds O γ H).erase x).erase y = gapEnds O γ (H.erase g) := by
  subst hx
  ext v
  simp only [mem_erase, mem_gapEnds]
  constructor
  · rintro ⟨hvy, hvx, ⟨g', hg', a, ha, rfl⟩, hv⟩
    refine ⟨⟨g', ⟨?_, hg'⟩, a, ha, rfl⟩, hv⟩
    rintro rfl
    rcases ha with rfl | rfl
    · exact hvx rfl
    · rcases hy with rfl | hy
      · exact hvy rfl
      · exact hv hy.2
  · rintro ⟨⟨g', ⟨hne, hg'⟩, a, ha, rfl⟩, hv⟩
    refine ⟨?_, ?_, ⟨g', hg', a, ha, rfl⟩, hv⟩
    · rcases hy with rfl | hy
      · exact fun he => hne (h.eq_of_eq hc hg' hg ha (Or.inr rfl) he).1
      · exact fun he => hv (he ▸ hy.1)
    · exact fun he => hne (h.eq_of_eq hc hg' hg ha (Or.inl rfl) he).1

theorem Sparse.relBd_sum (hc : ShortCycle ends O S d γ ε) (h : Sparse d H) (v : V) :
    relBd ends O (∑ g ∈ H, seg ε g.1 g.2) v = if v ∈ gapEnds O γ H then 1 else 0 := by
  induction H using Finset.induction_on with
  | empty => simp [gapEnds]
  | @insert g H hg ih =>
    have hgm := mem_insert_self g H
    obtain ⟨l, hw, -, hl⟩ := hc.walk (h.lt g hgm).le (h.le g hgm)
    rw [sum_insert hg, map_add, Pi.add_apply, ih (h.subset (subset_insert _ _)), ← hl,
      relBd_vec hw]
    by_cases hv : O v
    · have h1 : ∀ H : Finset (ℕ × ℕ), v ∉ gapEnds O γ H := fun H h => (mem_gapEnds.1 h).2 hv
      simp [hv, h1]
    have hne : γ g.1 ≠ γ g.2 := fun he => by
      have := (h.eq_of_eq hc hgm hgm (Or.inl rfl) (Or.inr rfl) he).2
      exact absurd (h.lt g hgm) (by omega)
    have hmem : v ∈ gapEnds O γ (insert g H) ↔ (v = γ g.1 ∨ v = γ g.2) ∨ v ∈ gapEnds O γ H := by
      simp only [mem_gapEnds, hv, not_false_eq_true, and_true, mem_insert]
      constructor
      · rintro ⟨g', rfl | hg', a, ha, rfl⟩
        · exact Or.inl (ha.imp (congrArg γ) (congrArg γ))
        · exact Or.inr ⟨g', hg', a, ha, rfl⟩
      · rintro ((rfl | rfl) | ⟨g', hg', a, ha, rfl⟩)
        · exact ⟨g, Or.inl rfl, _, Or.inl rfl, rfl⟩
        · exact ⟨g, Or.inl rfl, _, Or.inr rfl, rfl⟩
        · exact ⟨g', Or.inr hg', a, ha, rfl⟩
    have hdis : (v = γ g.1 ∨ v = γ g.2) → v ∉ gapEnds O γ H := by
      intro h1 h2
      obtain ⟨⟨g', hg', a, ha, hav⟩, -⟩ := mem_gapEnds.1 h2
      have : g = g' := by
        rcases h1 with h1 | h1
        · exact (h.eq_of_eq hc hgm (mem_insert_of_mem hg') (Or.inl rfl) ha
            (h1.symm.trans hav.symm)).1
        · exact (h.eq_of_eq hc hgm (mem_insert_of_mem hg') (Or.inr rfl) ha
            (h1.symm.trans hav.symm)).1
      exact hg (this ▸ hg')
    simp only [hmem, hv, ite_false, EndpointPairing.mark, Pi.add_apply, Pi.single_apply]
    by_cases h1 : v = γ g.1
    · have h2 : v ≠ γ g.2 := h1 ▸ hne
      simp [h2, hdis (Or.inl h1), ← h1]
    · by_cases h2 : v = γ g.2
      · simp [h1, hdis (Or.inr h2), ← h2]
      · simp [h1, h2]

end Gaps

/-! ### The decoder closes the gaps -/

section Failure

variable {γ : ℕ → V} {ε : ℕ → E} {G : Finset (ℕ × ℕ)}

/-- The errors on the cycle outside the gaps. -/
def cantorError (ε : ℕ → E) (d : ℕ) (G : Finset (ℕ × ℕ)) : E → F2 :=
  seg ε 0 d + ∑ g ∈ G, seg ε g.1 g.2

variable (O S) in
/-- The state of the decoder when the gaps `H` are open. -/
def Closing (γ : ℕ → V) (ε : ℕ → E) (G : Finset (ℕ × ℕ)) (s : Finset V × (E → F2)) : Prop :=
  ∃ H ⊆ G, s.1 = gapEnds O γ H ∧ s.2 + ∑ g ∈ G, seg ε g.1 g.2 + ∑ g ∈ H, seg ε g.1 g.2 ∈ S

/-- A shortest walk between ends of gaps, or from an end of a gap to the boundary, closes a gap. -/
theorem Closing.step (hc : ShortCycle ends O S d γ ε) (hG : Sparse d G)
    {s s' : Finset V × (E → F2)} (h : Closing O S γ ε G s) (hs : Step ends O s s') :
    Closing O S γ ε G s' := by
  obtain ⟨H, hH, hA, hS⟩ := h
  obtain @⟨A, C, x, y, l, ⟨hx, hw, hy⟩, hmin⟩ := hs
  dsimp only at hA hS
  subst hA
  have hsp := hG.subset hH
  -- every open gap is a candidate
  have hle : ∀ g ∈ H, l.length ≤ g.2 - g.1 := by
    intro g hg
    have h1 := hsp.lt g hg
    have h2 := hsp.le g hg
    have h3 := hsp.left g hg
    obtain ⟨l', hw', he, -⟩ := hc.walk h1.le h2
    rw [← he]
    refine hmin _ _ _ ⟨mem_gapEnds.2 ⟨⟨g, hg, _, Or.inl rfl, rfl⟩,
      hc.not_open (by omega) (by omega)⟩, hw', ?_⟩
    by_cases ho : O (γ g.2)
    · exact Or.inl ho
    · exact Or.inr ⟨mem_gapEnds.2 ⟨⟨g, hg, _, Or.inr rfl, rfl⟩, ho⟩,
        (hc.injective (by omega) h1 h2).symm⟩
  -- it suffices that the walk closes some gap
  have fin : ∀ g ∈ H, ((gapEnds O γ H).erase x).erase y = gapEnds O γ (H.erase g) →
      vec l + seg ε g.1 g.2 ∈ S →
      Closing O S γ ε G (((gapEnds O γ H).erase x).erase y, C + vec l) := by
    intro g hg he hm
    refine ⟨H.erase g, (erase_subset _ _).trans hH, he, ?_⟩
    have := S.add_mem hS hm
    rw [← add_sum_erase H _ hg] at this
    have e : C + ∑ g ∈ G, seg ε g.1 g.2 + (seg ε g.1 g.2 + ∑ g ∈ H.erase g, seg ε g.1 g.2) +
        (vec l + seg ε g.1 g.2) =
        C + vec l + ∑ g ∈ G, seg ε g.1 g.2 + ∑ g ∈ H.erase g, seg ε g.1 g.2 := by
      have := F2.vec_add_self (seg ε g.1 g.2)
      linear_combination (exp := 1) this
    rwa [e] at this
  -- a walk between two ends, in the order of the cycle
  have pair : ∀ g ∈ H, ∀ g' ∈ H, ∀ a b, (a = g.1 ∨ a = g.2) → (b = g'.1 ∨ b = g'.2) → a < b →
      ∀ j, Walk ends (γ a) (γ b) j → j.length = l.length → vec j = vec l →
      g = g' ∧ a = g.1 ∧ b = g.2 ∧ vec l + seg ε g.1 g.2 ∈ S := by
    intro g hg g' hg' a b ha hb hab j hj hjl hjv
    have h1 := hsp.lt g hg
    have h2 := hsp.le g hg
    have h3 := hsp.left g hg
    have h1' := hsp.lt g' hg'
    have h2' := hsp.le g' hg'
    have h4 := hle g hg
    have h4' := hle g' hg'
    have h5 := hc.chord hab.le (by omega) hj
    have hgg : g = g' := by
      by_contra hne
      have := hsp.apart g hg g' hg' hne
      omega
    subst hgg
    have ha' : a = g.1 := by omega
    have hb' : b = g.2 := by omega
    subst ha' hb'
    refine ⟨rfl, rfl, rfl, ?_⟩
    obtain ⟨l', hw', he, hv⟩ := hc.walk h1.le h2
    have := (vec_mem_or_le hc.minimal (hj.append hw'.reverse) (Or.inl rfl)).resolve_right
      (by simp; omega)
    rwa [vec_append, vec_reverse, hv, hjv] at this
  obtain ⟨⟨g, hg, a, ha, rfl⟩, hxo⟩ := mem_gapEnds.1 hx
  rcases hy with hy | ⟨hy, hyx⟩
  · -- to the boundary
    have h1 := hsp.lt g hg
    have h2 := hsp.le g hg
    have h3 := hsp.left g hg
    have h4 := hle g hg
    have h5 := hc.exit (by omega) hy hw (by omega)
    have h6 := hsp.right g hg
    have hod : O (γ d) := by
      rcases hc.ends_eq with ⟨-, h⟩ | h
      · exact absurd hy (h _)
      · exact h.2
    have had : a ≠ d := fun h => hxo (h ▸ hod)
    have ha' : a = g.1 := by omega
    have hgd : g.2 = d := by omega
    subst ha'
    refine fin g hg (hsp.gapEnds_erase hc hg rfl (Or.inr ⟨hy, hgd ▸ hod⟩)) ?_
    obtain ⟨l', hw', he, hv⟩ := hc.walk h1.le h2
    have := (vec_mem_or_le hc.minimal (hw.reverse.append hw')
      (Or.inr ⟨hy, hgd ▸ hod⟩)).resolve_right (by simp; omega)
    rwa [vec_append, vec_reverse, hv] at this
  · obtain ⟨⟨g', hg', b, hb, rfl⟩, hyo⟩ := mem_gapEnds.1 hy
    rcases lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨rfl, rfl, rfl, hm⟩ := pair g hg g' hg' a b ha hb hab l hw rfl rfl
      exact fin g hg (hsp.gapEnds_erase hc hg rfl (Or.inl rfl)) hm
    · exact absurd rfl hyx
    · obtain ⟨rfl, rfl, rfl, hm⟩ := pair g' hg' g hg b a hb ha hab l.reverse hw.reverse
        (by simp) (by simp)
      refine fin g' hg ?_ hm
      rw [erase_right_comm]
      exact hsp.gapEnds_erase hc hg rfl (Or.inl rfl)

/-- **Every run of the greedy decoder fails** on the errors outside a sparse set of gaps on a
shortest nontrivial cycle. -/
theorem not_mem_of_decodes [Fintype V] (hc : ShortCycle ends O S d γ ε) (hG : Sparse d G)
    {C : E → F2} (h : Decodes ends O (cantorError ε d G) C) : cantorError ε d G + C ∉ S := by
  have hinit : Closing O S γ ε G (defects ends O (cantorError ε d G), 0) := by
    refine ⟨G, Subset.rfl, ?_, ?_⟩
    · obtain ⟨l, hw, -, hl⟩ := hc.walk (Nat.zero_le d) le_rfl
      ext v
      rw [defects, mem_filter, cantorError, map_add, Pi.add_apply, ← hl,
        relBd_vec_eq_zero hw (hc.ends_eq.imp (fun h => h.1) id), hG.relBd_sum hc]
      simp
    · rw [zero_add, F2.vec_add_self]
      exact S.zero_mem
  have hinv : ∀ s, Run ends O (defects ends O (cantorError ε d G), 0) s →
      Closing O S γ ε G s := by
    intro s hs
    induction hs with
    | refl => exact hinit
    | tail _ h1 ih => exact ih.step hc hG h1
  obtain ⟨H, hH, hA, hS⟩ := hinv _ h
  have hH0 : H = ∅ := by
    by_contra hne
    obtain ⟨g, hg⟩ := ne_empty_iff_nonempty.1 hne
    have h1 := hG.lt g (hH hg)
    have h2 := hG.le g (hH hg)
    have h3 := hG.left g (hH hg)
    have : γ g.1 ∈ gapEnds O γ H := mem_gapEnds.2 ⟨⟨g, hg, _, Or.inl rfl, rfl⟩,
      hc.not_open (by omega) (by omega)⟩
    rw [← hA] at this
    exact notMem_empty _ this
  subst hH0
  intro hmem
  refine hc.notMem ?_
  dsimp only at hS
  rw [sum_empty, add_zero] at hS
  have := S.add_mem hmem hS
  have e : cantorError ε d G + C + (C + ∑ g ∈ G, seg ε g.1 g.2) = seg ε 0 d := by
    rw [cantorError]
    have := F2.vec_add_self (C + ∑ g ∈ G, seg ε g.1 g.2)
    linear_combination (exp := 1) this
  rwa [e] at this

/-- The weight of the error is at most the length outside the gaps. -/
theorem card_cantorError_le (hG : Sparse d G) :
    #(univ.filter (cantorError ε d G · ≠ 0)) + ∑ g ∈ G, (g.2 - g.1) ≤ d := by
  have hdis : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → Disjoint (Ico g.1 g.2) (Ico g'.1 g'.2) := by
    intro g hg g' hg' hne
    refine disjoint_left.2 fun i hi hi' => ?_
    have h1 := mem_Ico.1 hi
    have h2 := mem_Ico.1 hi'
    have := hG.apart g hg g' hg' hne
    omega
  set U := G.biUnion fun g => Ico g.1 g.2 with hU
  have hUd : U ⊆ Ico 0 d := by
    intro i hi
    obtain ⟨g, hg, hi⟩ := mem_biUnion.1 hi
    have h1 := mem_Ico.1 hi
    have h2 := hG.le g hg
    exact mem_Ico.2 (by omega)
  have hsumU : ∑ g ∈ G, seg ε g.1 g.2 = ∑ i ∈ U, Pi.single (ε i) (1 : F2) := by
    rw [hU, sum_biUnion fun g hg g' hg' hne => hdis g hg g' hg' hne]
    rfl
  have hz : cantorError ε d G = ∑ i ∈ Ico 0 d \ U, Pi.single (ε i) (1 : F2) := by
    rw [cantorError, hsumU, seg, ← sum_sdiff hUd, add_assoc, F2.vec_add_self, add_zero]
  have hcardU : #U = ∑ g ∈ G, (g.2 - g.1) := by
    rw [hU, card_biUnion hdis]
    simp
  have h1 : #(univ.filter (cantorError ε d G · ≠ 0)) ≤ #(Ico 0 d \ U) := by
    refine (card_le_card (t := (Ico 0 d \ U).image ε) fun e he => ?_).trans card_image_le
    by_contra hno
    refine (mem_filter.1 he).2 ?_
    rw [hz, Finset.sum_apply]
    refine sum_eq_zero fun i hi => ?_
    have : e ≠ ε i := fun h => hno (h ▸ mem_image_of_mem ε hi)
    simp [this]
  have h2 := card_sdiff_add_card_eq_card hUd
  rw [Nat.card_Ico] at h2
  omega

end Failure

/-! ### Cantor sets of gaps -/

section Cantor

/-- A set of gaps inside a strand `[0, L]` of errors, which can be joined to other strands: `c` is
the number of errors. -/
def CantorGaps (L c : ℕ) (G : Finset (ℕ × ℕ)) : Prop :=
  (∀ g ∈ G, g.1 < g.2 ∧ g.2 - g.1 < g.1 ∧ g.2 - g.1 < L - g.2) ∧
  (∀ g ∈ G, ∀ g' ∈ G, g ≠ g' →
    g.2 + min (g.2 - g.1) (g'.2 - g'.1) < g'.1 ∨ g'.2 + min (g.2 - g.1) (g'.2 - g'.1) < g.1) ∧
  c + ∑ g ∈ G, (g.2 - g.1) = L

theorem cantorGaps_empty (L : ℕ) : CantorGaps L L ∅ := by simp [CantorGaps]

/-- Two copies of a strand of length `M`, separated by a gap shorter than `M`. -/
theorem CantorGaps.double {M c g : ℕ} {G : Finset (ℕ × ℕ)} (h : CantorGaps M c G) (hg : 1 ≤ g)
    (hgM : g < M) : ∃ G', CantorGaps (2 * M + g) (2 * c) G' := by
  obtain ⟨h1, h2, h3⟩ := h
  set s : ℕ × ℕ → ℕ × ℕ := fun x => (x.1 + (M + g), x.2 + (M + g)) with hs
  have hsinj : Function.Injective s := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [hs, Prod.mk.injEq] at h
    ext <;> dsimp only <;> omega
  have hmem : ∀ x ∈ insert (M, M + g) (G ∪ G.image s),
      x = (M, M + g) ∨ x ∈ G ∨ ∃ y ∈ G, x = (y.1 + (M + g), y.2 + (M + g)) := by
    intro x hx
    rcases mem_insert.1 hx with h | h
    · exact Or.inl h
    · rcases mem_union.1 h with h | h
      · exact Or.inr (Or.inl h)
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  refine ⟨insert (M, M + g) (G ∪ G.image s), ?_, ?_, ?_⟩
  · intro x hx
    rcases hmem x hx with rfl | hx | ⟨y, hy, rfl⟩
    · dsimp only; omega
    · have := h1 x hx; omega
    · have := h1 y hy; dsimp only; omega
  · intro x hx x' hx' hne
    rcases hmem x hx with rfl | hx | ⟨y, hy, rfl⟩ <;>
      rcases hmem x' hx' with rfl | hx' | ⟨y', hy', rfl⟩
    · exact absurd rfl hne
    · have := h1 x' hx'; dsimp only; omega
    · have := h1 y' hy'; dsimp only; omega
    · have := h1 x hx; dsimp only; omega
    · exact h2 x hx x' hx' hne
    · have := h1 x hx; have := h1 y' hy'; dsimp only; omega
    · have := h1 y hy; dsimp only; omega
    · have := h1 x' hx'; have := h1 y hy; dsimp only; omega
    · have := h2 y hy y' hy' (fun h => hne (h ▸ rfl))
      dsimp only; omega
  · have d1 : Disjoint G (G.image s) := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
      have := h1 _ hx
      simp only [hs] at this
      omega
    have d2 : (M, M + g) ∉ G ∪ G.image s := by
      intro h
      rcases mem_union.1 h with h | h
      · have := h1 _ h; dsimp only at this; omega
      · obtain ⟨y, hy, he⟩ := mem_image.1 h
        have := h1 y hy
        simp only [hs, Prod.mk.injEq] at he
        omega
    rw [sum_insert d2, sum_union d1, sum_image fun _ _ _ _ h => hsinj h]
    have : ∑ x ∈ G, ((s x).2 - (s x).1) = ∑ x ∈ G, (x.2 - x.1) :=
      sum_congr rfl fun x _ => by simp only [hs]; omega
    rw [this]
    dsimp only
    omega

/-- A strand of length `L` and a last gap shorter than `L`. -/
theorem CantorGaps.sparse {L c d : ℕ} {G : Finset (ℕ × ℕ)} (h : CantorGaps L c G) (hd : L < d)
    (hdL : d < 2 * L) : ∃ G', Sparse d G' ∧ c + ∑ g ∈ G', (g.2 - g.1) = d := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨insert (L, d) G, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hd
    · exact (h1 x hx).1
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact le_rfl
    · have := h1 x hx; omega
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · dsimp only; omega
    · exact (h1 x hx).2.1
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact Or.inl rfl
    · have := h1 x hx; omega
  · intro x hx x' hx' hne
    rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hx' with rfl | hx'
    · exact absurd rfl hne
    · have := h1 x' hx'; dsimp only; omega
    · have := h1 x hx; dsimp only; omega
    · exact h2 x hx x' hx' hne
  · have : (L, d) ∉ G := fun h => by
      have := h1 _ h; dsimp only at this; omega
    rw [sum_insert this]
    dsimp only
    omega

theorem sparse_empty (d : ℕ) : Sparse d ∅ := by constructor <;> simp

/-- Strands of length `(3 ^ (k + 1) + 1) / 2` with `2 ^ (k + 1)` errors. -/
theorem exists_cantorGaps_three_pow (k : ℕ) :
    ∃ L G, 2 * L = 3 ^ (k + 1) + 1 ∧ CantorGaps L (2 ^ (k + 1)) G := by
  induction k with
  | zero => exact ⟨2, ∅, by norm_num, by simpa using cantorGaps_empty 2⟩
  | succ k ih =>
    obtain ⟨L, G, hL, hG⟩ := ih
    have h3 : 3 ≤ 3 ^ (k + 1) := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨G', hG'⟩ := hG.double (g := L - 1) (by omega) (by omega)
    refine ⟨2 * L + (L - 1), G', ?_, ?_⟩
    · rw [pow_succ 3 (k + 1)]; omega
    · rwa [pow_succ 2 (k + 1), mul_comm (2 ^ (k + 1))]

theorem logb_three_two_nonneg : 0 ≤ Real.logb 3 2 :=
  (Real.logb_pos (by norm_num) (by norm_num)).le

theorem two_le_rpow {x : ℝ} (hx : 3 ≤ x) : 2 ≤ x ^ Real.logb 3 2 := by
  calc (2 : ℝ) = 3 ^ Real.logb 3 2 :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hx logb_three_two_nonneg

/-- For every length `L ≥ 3` a strand with at most `3 (L - 3/2) ^ log_3 2` errors. -/
theorem exists_cantorGaps (L : ℕ) (hL : 3 ≤ L) :
    ∃ c G, CantorGaps L c G ∧ (c : ℝ) ≤ 3 * ((L : ℝ) - 3 / 2) ^ Real.logb 3 2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    have h1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ x ^ Real.logb 3 2 := fun x hx =>
      Real.one_le_rpow hx logb_three_two_nonneg
    rcases (by omega : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ 7 ≤ L) with rfl | rfl | rfl | rfl | h7
    · refine ⟨3, ∅, cantorGaps_empty 3, ?_⟩
      have := h1 ((3 : ℕ) - 3 / 2) (by norm_num)
      push_cast at this ⊢
      linarith
    · refine ⟨4, ∅, cantorGaps_empty 4, ?_⟩
      have h2 : (4 / 3 : ℝ) ≤ (((4 : ℕ) : ℝ) - 3 / 2) ^ Real.logb 3 2 := by
        have h3 : (2 : ℝ) ≤ ((((4 : ℕ) : ℝ) - 3 / 2) ^ Real.logb 3 2) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul
            (by norm_num)]
          exact two_le_rpow (by norm_num)
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ) - 3 / 2 by norm_num)
          (Real.logb 3 2)]
      push_cast at h2 ⊢
      linarith
    · obtain ⟨G, hG⟩ := (cantorGaps_empty 2).double (g := 1) le_rfl (by norm_num)
      refine ⟨2 * 2, G, hG, ?_⟩
      have := two_le_rpow (x := ((5 : ℕ) : ℝ) - 3 / 2) (by norm_num)
      push_cast at this ⊢
      linarith
    · refine ⟨6, ∅, cantorGaps_empty 6, ?_⟩
      have := two_le_rpow (x := ((6 : ℕ) : ℝ) - 3 / 2) (by norm_num)
      push_cast at this ⊢
      linarith
    · obtain ⟨M, hM1, hM2⟩ : ∃ M, L + 1 ≤ 3 * M ∧ 3 * M ≤ L + 3 := ⟨(L + 3) / 3, by omega, by omega⟩
      obtain ⟨c, G, hG, hc⟩ := ih M (by omega) (by omega)
      obtain ⟨G', hG'⟩ := hG.double (g := L - 2 * M) (by omega) (by omega)
      rw [show 2 * M + (L - 2 * M) = L by omega] at hG'
      refine ⟨2 * c, G', hG', ?_⟩
      have hM : (0 : ℝ) ≤ (M : ℝ) - 3 / 2 := by
        have : (3 : ℝ) ≤ M := by exact_mod_cast (by omega : 3 ≤ M)
        linarith
      have h3 : 3 * ((M : ℝ) - 3 / 2) ≤ (L : ℝ) - 3 / 2 := by
        have : (3 * M : ℝ) ≤ L + 3 := by exact_mod_cast hM2
        linarith
      have h4 := Real.rpow_le_rpow (by positivity) h3 logb_three_two_nonneg
      rw [Real.mul_rpow (by norm_num) hM,
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at h4
      push_cast
      linarith

/-- For every `d ≥ 1` a sparse set of gaps leaving at most `3 (d/2) ^ log_3 2` errors. -/
theorem exists_sparse (d : ℕ) (hd : 1 ≤ d) : ∃ c G, Sparse d G ∧
    c + ∑ g ∈ G, (g.2 - g.1) = d ∧ (c : ℝ) ≤ 3 * ((d : ℝ) / 2) ^ Real.logb 3 2 := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d) with rfl | rfl | rfl | h4
  · refine ⟨1, ∅, sparse_empty 1, by simp, ?_⟩
    have h1 : Real.logb 3 2 ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
    have h2 := Real.rpow_le_rpow_of_exponent_ge (x := (1 : ℝ) / 2) (by norm_num) (by norm_num) h1
    rw [Real.rpow_one] at h2
    push_cast
    linarith
  · exact ⟨2, ∅, sparse_empty 2, by simp, by norm_num⟩
  · obtain ⟨G, hG, hc⟩ := (cantorGaps_empty 2).sparse (d := 3) (by norm_num) (by norm_num)
    refine ⟨2, G, hG, hc, ?_⟩
    have := Real.one_le_rpow (x := ((3 : ℕ) : ℝ) / 2) (by norm_num) logb_three_two_nonneg
    push_cast at this ⊢
    linarith
  · obtain ⟨L, hL1, hL2⟩ : ∃ L, d + 1 ≤ 2 * L ∧ 2 * L ≤ d + 2 := ⟨(d + 2) / 2, by omega, by omega⟩
    obtain ⟨c, G, hG, hc⟩ := exists_cantorGaps L (by omega)
    obtain ⟨G', hG', hc'⟩ := hG.sparse (d := d) (by omega) (by omega)
    refine ⟨c, G', hG', hc', hc.trans ?_⟩
    have h5 : (3 : ℝ) ≤ L := by exact_mod_cast (by omega : 3 ≤ L)
    have h6 : (2 * L : ℝ) ≤ d + 2 := by exact_mod_cast hL2
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) logb_three_two_nonneg) (by norm_num)

end Cantor

/-! ### Extracting a shortest cycle -/

section Extract

omit [Fintype E] in
theorem vec_apply_of_notMem {l : List E} {e : E} (h : e ∉ l) : vec l e = 0 := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [h.1, ih h.2]

omit [Fintype E] in
theorem vec_apply_of_mem {l : List E} (hl : l.Nodup) {e : E} (h : e ∈ l) : vec l e = 1 := by
  induction l with
  | nil => simp at h
  | cons f l ih =>
    obtain ⟨hf, hl⟩ := List.nodup_cons.1 hl
    rcases List.mem_cons.1 h with rfl | h
    · simp [vec_apply_of_notMem hf]
    · have : e ≠ f := fun he => hf (he ▸ h)
      simp [this, ih hl h]

omit [DecidableEq E] in
/-- A trail inside a relative cycle that ends at a vertex that is not open, different from its
start, can be continued. -/
theorem exists_next {z : E → F2} (hz : relBd ends O z = 0) {u v : V} {l : List E}
    (hw : Walk ends u v l) (hl : l.Nodup) (hlz : ∀ e ∈ l, z e ≠ 0) (hv : ¬ O v) (huv : u ≠ v) :
    ∃ e x, z e ≠ 0 ∧ e ∉ l ∧ Joins ends e v x := by
  classical
  have h1 : relBd ends O (z + vec l) v = 1 := by
    rw [map_add, hz, zero_add, relBd_vec hw]
    simp [hv, EndpointPairing.mark, huv.symm]
  rw [relBd_apply, ite_eq_right hv] at h1
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have h2 := left_ne_zero_of_mul he
  have h3 := right_ne_zero_of_mul he
  have hel : e ∉ l := by
    intro hel
    refine h2 ?_
    rw [Pi.add_apply, vec_apply_of_mem hl hel, F2.eq_one_of_ne_zero (hlz e hel)]
    exact F2.add_self 1
  rw [Pi.add_apply, vec_apply_of_notMem hel, add_zero] at h2
  by_cases ha : (ends e).1 = v
  · exact ⟨e, (ends e).2, h2, hel, Or.inl (by rw [← ha])⟩
  · by_cases hb : (ends e).2 = v
    · exact ⟨e, (ends e).1, h2, hel, Or.inr (by rw [← hb])⟩
    · exact absurd (by simp [EndpointPairing.mark, Ne.symm ha, Ne.symm hb]) h3

omit [DecidableEq E] in
/-- A nonempty trail inside a relative cycle extends to one that is closed or joins two open
vertices. -/
theorem exists_closed_trail {z : E → F2} (hz : relBd ends O z = 0) :
    ∀ (n : ℕ) (u v : V) (l : List E), Walk ends u v l → l.Nodup → (∀ e ∈ l, z e ≠ 0) → l ≠ [] →
      Fintype.card E - l.length = n →
      ∃ u v l, Walk ends u v l ∧ l.Nodup ∧ (∀ e ∈ l, z e ≠ 0) ∧ l ≠ [] ∧
        (u = v ∨ (O u ∧ O v)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ext : ∀ (u v : V) (l : List E), Walk ends u v l → l.Nodup → (∀ e ∈ l, z e ≠ 0) →
        Fintype.card E - l.length = n → u ≠ v → ¬ O v →
        ∃ u v l, Walk ends u v l ∧ l.Nodup ∧ (∀ e ∈ l, z e ≠ 0) ∧ l ≠ [] ∧
          (u = v ∨ (O u ∧ O v)) := by
      intro u v l hw hl hlz hn huv hv
      obtain ⟨e, x, he, hel, hj⟩ := exists_next hz hw hl hlz hv huv
      have hw' : Walk ends x u (e :: l.reverse) := .cons hj.symm hw.reverse
      have hnd : (e :: l.reverse).Nodup :=
        List.nodup_cons.2 ⟨by simpa using hel, List.nodup_reverse.2 hl⟩
      have hlen := List.Nodup.length_le_card hnd
      simp only [List.length_cons, List.length_reverse] at hlen
      refine ih (Fintype.card E - (l.length + 1)) (by omega) x u (e :: l.reverse) hw' hnd ?_
        (by simp) (by simp)
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact he
      · exact hlz f (List.mem_reverse.1 hf)
    intro u v l hw hl hlz hne hn
    by_cases huv : u = v
    · exact ⟨u, v, l, hw, hl, hlz, hne, Or.inl huv⟩
    by_cases hv : O v
    · by_cases hu : O u
      · exact ⟨u, v, l, hw, hl, hlz, hne, Or.inr ⟨hu, hv⟩⟩
      · exact ext v u l.reverse hw.reverse (List.nodup_reverse.2 hl)
          (fun e he => hlz e (List.mem_reverse.1 he)) (by simpa using hn) (Ne.symm huv) hu
    · exact ext u v l hw hl hlz hn huv hv

/-- A relative cycle outside `S` contains a trail outside `S` that is closed or joins two open
vertices. -/
theorem exists_trail_notMem {z : E → F2} (hz : relBd ends O z = 0) (hzS : z ∉ S) :
    ∃ u v l, Walk ends u v l ∧ l.length ≤ #(univ.filter (z · ≠ 0)) ∧ vec l ∉ S ∧
      (u = v ∨ (O u ∧ O v)) := by
  induction hn : #(univ.filter (z · ≠ 0)) using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra h
      push Not at h
      exact hzS ((funext h : z = 0) ▸ S.zero_mem)
    obtain ⟨u, v, l, hw, hl, hlz, hne, huv⟩ := exists_closed_trail hz _ _ _ [e]
      (.cons (Or.inl rfl) (.nil _)) (by simp) (by simpa using he) (by simp) rfl
    have hsub : l.toFinset ⊆ univ.filter (z · ≠ 0) := fun f hf =>
      mem_filter.2 ⟨mem_univ _, hlz f (List.mem_toFinset.1 hf)⟩
    by_cases hS : vec l ∈ S
    · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil l hne
      have hlt : #(univ.filter ((z + vec l) · ≠ 0)) < n := by
        rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset fun g hg => ?_).2
          ⟨f, mem_filter.2 ⟨mem_univ _, hlz f hf⟩, fun h => (mem_filter.1 h).2 ?_⟩)
        · by_contra hgz
          have hgz' : z g = 0 := by simpa using hgz
          have : g ∉ l := fun h => hlz g h hgz'
          exact (mem_filter.1 hg).2 (by simp [hgz', vec_apply_of_notMem this])
        · rw [Pi.add_apply, vec_apply_of_mem hl hf, F2.eq_one_of_ne_zero (hlz f hf)]
          exact F2.add_self 1
      obtain ⟨u', v', l', h1, h2, h3, h4⟩ := ih _ hlt (z := z + vec l)
        (by rw [map_add, hz, relBd_vec_eq_zero hw huv, add_zero])
        (fun h => hzS ((S.add_mem_iff_left hS).1 h)) rfl
      exact ⟨u', v', l', h1, h2.trans hlt.le, h3, h4⟩
    · refine ⟨u, v, l, hw, ?_, hS, huv⟩
      rw [← hn, ← List.toFinset_card_of_nodup hl]
      exact card_le_card hsub

omit [DecidableEq V] [Fintype E] in
theorem Walk.exists_fun (e₀ : E) {u v : V} {l : List E} (h : Walk ends u v l) :
    ∃ (γ : ℕ → V) (ε : ℕ → E), γ 0 = u ∧ γ l.length = v ∧
      (∀ i < l.length, Joins ends (ε i) (γ i) (γ (i + 1))) ∧ seg ε 0 l.length = vec l := by
  induction h with
  | nil u => exact ⟨fun _ => u, fun _ => e₀, rfl, rfl, by simp, by simp [seg]⟩
  | @cons e u w v l he _ ih =>
    obtain ⟨γ, ε, h0, h1, h2, h3⟩ := ih
    refine ⟨fun i => Nat.casesOn i u γ, fun i => Nat.casesOn i e ε, rfl, h1, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa [h0] using he
      | succ i => exact h2 i (by simpa using hi)
    · rw [vec_cons, ← h3, seg, seg, List.length_cons, Nat.Ico_zero_eq_range,
        Nat.Ico_zero_eq_range, sum_range_succ', add_comm]
      rfl

/-- A relative cycle of least weight `d` outside `S` gives a shortest nontrivial cycle, if there
is no open vertex or all closed walks are trivial. -/
theorem exists_shortCycle
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {w : E → F2} (hw : relBd ends O w = 0) (hwd : #(univ.filter (w · ≠ 0)) = d) (hwS : w ∉ S)
    (hcl : (∀ x, ¬ O x) ∨ ∀ u l, ¬ O u → Walk ends u u l → vec l ∈ S) :
    ∃ γ ε, ShortCycle ends O S d γ ε := by
  obtain ⟨u, v, l, h1, h2, h3, h4⟩ := exists_trail_notMem hw hwS
  have hl : l.length = d :=
    le_antisymm (hwd ▸ h2) ((vec_mem_or_le hd h1 h4).resolve_left h3)
  obtain ⟨e₀, -⟩ : ∃ e, w e ≠ 0 := by
    by_contra h
    push Not at h
    exact hwS ((funext h : w = 0) ▸ S.zero_mem)
  obtain ⟨γ, ε, g0, g1, g2, g3⟩ := h1.exists_fun e₀
  rw [hl] at g1 g2 g3
  refine ⟨γ, ε, g2, ?_, g3 ▸ h3, hd⟩
  rw [g0, g1]
  rcases h4 with rfl | h4
  · by_cases ho : O u
    · exact Or.inr ⟨ho, ho⟩
    · rcases hcl with hcl | hcl
      · exact Or.inl ⟨rfl, hcl⟩
      · exact absurd (hcl u l ho h1) h3
  · exact Or.inr h4

end Extract

/-! ### The exponent is exact -/

section Exact

variable [Fintype V]

omit [Fintype V] in
theorem ShortCycle.pos {γ : ℕ → V} {ε : ℕ → E} (h : ShortCycle ends O S d γ ε) : 1 ≤ d := by
  rw [Nat.one_le_iff_ne_zero]
  rintro rfl
  exact h.notMem (by simp [seg])

/-- **Every code of distance `d` has an error of weight at most `3 (d/2) ^ log_3 2` on which every
run of the greedy decoder fails.** Here `d` is the least weight of a relative cycle outside `S`, and
there is no open vertex or all closed walks are trivial.

Yoshida, Lake and Yamasaki, arXiv:2602.20238, Methods, have such errors for the surface code, with
the constant `3.803` in place of `3 / 2 ^ log_3 2 < 2`. -/
theorem exists_error_forall_fail
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {w : E → F2} (hw : relBd ends O w = 0) (hwd : #(univ.filter (w · ≠ 0)) = d) (hwS : w ∉ S)
    (hcl : (∀ x, ¬ O x) ∨ ∀ u l, ¬ O u → Walk ends u u l → vec l ∈ S) :
    ∃ z : E → F2, (#(univ.filter (z · ≠ 0)) : ℝ) ≤ 3 * ((d : ℝ) / 2) ^ Real.logb 3 2 ∧
      ∀ C, Decodes ends O z C → z + C ∉ S := by
  obtain ⟨γ, ε, hc⟩ := exists_shortCycle hd hw hwd hwS hcl
  obtain ⟨c, G, hG, hcG, hle⟩ := exists_sparse d hc.pos
  refine ⟨cantorError ε d G, le_trans ?_ hle, fun C h => not_mem_of_decodes hc hG h⟩
  have := card_cantorError_le (ε := ε) hG
  exact_mod_cast (by omega : #(univ.filter (cantorError ε d G · ≠ 0)) ≤ c)

/-- If the distance is `d = 3 ^ (k + 1)`, every run of the greedy decoder fails on some error of
weight at most `2 ^ (k + 1) = d ^ log_3 2`. -/
theorem exists_error_forall_fail_three_pow {k : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < 3 ^ (k + 1) → w ∈ S)
    {w : E → F2} (hw : relBd ends O w = 0) (hwd : #(univ.filter (w · ≠ 0)) = 3 ^ (k + 1))
    (hwS : w ∉ S) (hcl : (∀ x, ¬ O x) ∨ ∀ u l, ¬ O u → Walk ends u u l → vec l ∈ S) :
    ∃ z : E → F2, #(univ.filter (z · ≠ 0)) ≤ 2 ^ (k + 1) ∧
      ∀ C, Decodes ends O z C → z + C ∉ S := by
  obtain ⟨γ, ε, hc⟩ := exists_shortCycle hd hw hwd hwS hcl
  obtain ⟨L, G₀, hL, hG₀⟩ := exists_cantorGaps_three_pow k
  have h3 : 3 ≤ 3 ^ (k + 1) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨G, hG, hcG⟩ := hG₀.sparse (d := 3 ^ (k + 1)) (by omega) (by omega)
  refine ⟨cantorError ε (3 ^ (k + 1)) G, ?_, fun C h => not_mem_of_decodes hc hG h⟩
  have := card_cantorError_le (ε := ε) hG
  omega

variable (ends O S) in
/-- The least weight of an error on which some run of the greedy decoder fails. -/
noncomputable def greedyRadius : ℕ :=
  sInf {n | ∃ z C, #(univ.filter (z · ≠ 0)) = n ∧ Decodes ends O z C ∧ z + C ∉ S}

/-- **The greedy decoder has effective distance `Θ(d ^ log_3 2)`.** For every detector graph and
every space `S` of stabilizers, if `d` is the least weight of a relative cycle outside `S`, and
there is no open vertex or all closed walks are trivial, the least weight of an error on which
greedy can fail lies between `(d/4) ^ log_3 2` and `3 (d/2) ^ log_3 2`; without open vertices it is
at least `(d/2) ^ log_3 2`. -/
theorem greedyRadius_bounds
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {w : E → F2} (hw : relBd ends O w = 0) (hwd : #(univ.filter (w · ≠ 0)) = d) (hwS : w ∉ S)
    (hcl : (∀ x, ¬ O x) ∨ ∀ u l, ¬ O u → Walk ends u u l → vec l ∈ S) :
    ((d : ℝ) / 4) ^ Real.logb 3 2 ≤ greedyRadius ends O S ∧
      ((∀ x, ¬ O x) → ((d : ℝ) / 2) ^ Real.logb 3 2 ≤ greedyRadius ends O S) ∧
      (greedyRadius ends O S : ℝ) ≤ 3 * ((d : ℝ) / 2) ^ Real.logb 3 2 := by
  obtain ⟨z, hz, hfail⟩ := exists_error_forall_fail hd hw hwd hwS hcl
  obtain ⟨C, hC⟩ := exists_decodes (ends := ends) (O := O) z
  have hmem : #(univ.filter (z · ≠ 0)) ∈
      {n | ∃ z C, #(univ.filter (z · ≠ 0)) = n ∧ Decodes ends O z C ∧ z + C ∉ S} :=
    ⟨z, C, rfl, hC, hfail C hC⟩
  obtain ⟨z', C', h1, h2, h3⟩ := Nat.sInf_mem ⟨_, hmem⟩
  refine ⟨?_, fun hO => ?_, ?_⟩
  · rw [greedyRadius, ← h1]
    exact rpow_le_card_of_fail hd h2 h3
  · rw [greedyRadius, ← h1]
    exact rpow_le_card_of_fail_closed hO hd h2 h3
  · exact le_trans (Nat.cast_le.2 (Nat.sInf_le hmem)) hz

end Exact

end GreedyMatching
