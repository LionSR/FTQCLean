/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Linarith

/-!
# Online learning and the Littlestone dimension

A deterministic online learner sees examples `(x₁, y₁), (x₂, y₂), …` one at a time. Before
`yₜ` is revealed it predicts a label from the history and `xₜ`. A sequence is *realizable* by a
class `H` of `Bool`-valued functions if one `f ∈ H` labels it correctly.

A class `H` *Littlestone-shatters* a complete binary mistake tree of depth `d` (`LShat d H`)
when some `x` splits `H` into two subclasses that each shatter a tree of depth `d - 1`. The
Littlestone dimension `ldim H` is the largest such `d`.

**Theorem** (Littlestone 1988). The Littlestone dimension is the optimal mistake bound:
* *Lower bound* (`Littlestone.exists_mistakes_ge`): for every learner there is a sequence
  realizable by `H` on which it makes at least `ldim H` mistakes.
* *Upper bound* (`Littlestone.mistakes_soa_le`): the Standard Optimal Algorithm makes at most
  `ldim H` mistakes on every realizable sequence.

We also prove `2^{ldim H} ≤ |H|` (`Littlestone.two_pow_ldim_le`) and the halving bound
`2^{mistakes} ≤ |H|` (`Littlestone.two_pow_mistakes_halving_le`).

**Proof.** For the lower bound the adversary follows the shattered tree and always reveals the
label opposite to the prediction. The Standard Optimal Algorithm keeps the version space `V`.
It predicts the label whose half `V_{x,b}` shatters every depth that the other half shatters.
After a mistake the remaining half `V_{x,y}` has strictly smaller Littlestone dimension:
otherwise both halves would shatter depth `ldim V`, so `V` would shatter depth `ldim V + 1`.

## References

* N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*, Machine Learning 2 (1988).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, §21.1.
-/

open Finset

namespace Littlestone

variable {X : Type*}

/-- The subclass of `H` that labels `x` with `b`. -/
def split (H : Finset (X → Bool)) (x : X) (b : Bool) : Finset (X → Bool) :=
  H.filter fun f => f x = b

/-- `H` shatters a complete binary mistake tree of depth `d`. -/
def LShat : ℕ → Finset (X → Bool) → Prop
  | 0, H => H.Nonempty
  | d + 1, H => ∃ x, LShat d (split H x false) ∧ LShat d (split H x true)

theorem split_subset (H : Finset (X → Bool)) (x : X) (b : Bool) : split H x b ⊆ H :=
  filter_subset _ _

theorem split_mono {H H' : Finset (X → Bool)} (h : H ⊆ H') (x : X) (b : Bool) :
    split H x b ⊆ split H' x b :=
  filter_subset_filter _ h

theorem LShat.mono : ∀ {d : ℕ} {H H' : Finset (X → Bool)}, H ⊆ H' → LShat d H → LShat d H'
  | 0, _, _, h, hH => Finset.Nonempty.mono h hH
  | _ + 1, _, _, h, ⟨x, h0, h1⟩ => ⟨x, h0.mono (split_mono h x false),
      h1.mono (split_mono h x true)⟩

theorem LShat.nonempty : ∀ {d : ℕ} {H : Finset (X → Bool)}, LShat d H → H.Nonempty
  | 0, _, hH => hH
  | _ + 1, H, ⟨x, h0, _⟩ => h0.nonempty.mono (split_subset H x false)

theorem LShat.of_succ : ∀ {d : ℕ} {H : Finset (X → Bool)}, LShat (d + 1) H → LShat d H
  | 0, _, h => h.nonempty
  | _ + 1, _, ⟨x, h0, h1⟩ => ⟨x, h0.of_succ, h1.of_succ⟩

theorem LShat.of_le {d e : ℕ} {H : Finset (X → Bool)} (h : LShat e H) (hde : d ≤ e) :
    LShat d H := by
  induction e, hde using Nat.le_induction with
  | base => exact h
  | succ e _ ih => exact ih h.of_succ

theorem card_split_add (H : Finset (X → Bool)) (x : X) :
    #(split H x false) + #(split H x true) = #H := by
  rw [split, split, ← card_filter_add_card_filter_not (s := H) (fun f : X → Bool => f x = false)]
  congr 2
  exact filter_congr fun f _ => by simp

/-- A shattered tree of depth `d` needs `2^d` functions. -/
theorem two_pow_le_card : ∀ {d : ℕ} {H : Finset (X → Bool)}, LShat d H → 2 ^ d ≤ #H
  | 0, _, hH => by simpa using hH.card_pos
  | d + 1, H, ⟨x, h0, h1⟩ => by
    have := two_pow_le_card h0
    have := two_pow_le_card h1
    rw [pow_succ, ← card_split_add H x]
    omega

theorem le_card {d : ℕ} {H : Finset (X → Bool)} (h : LShat d H) : d ≤ #H :=
  (Nat.lt_two_pow_self).le.trans (two_pow_le_card h)

open Classical in
/-- The Littlestone dimension. -/
noncomputable def ldim (H : Finset (X → Bool)) : ℕ := Nat.findGreatest (fun d => LShat d H) #H

theorem le_ldim {d : ℕ} {H : Finset (X → Bool)} (h : LShat d H) : d ≤ ldim H := by
  classical
  exact Nat.le_findGreatest (le_card h) h

theorem lshat_ldim {H : Finset (X → Bool)} (hH : H.Nonempty) : LShat (ldim H) H := by
  classical
  exact Nat.findGreatest_spec (P := fun d => LShat d H) (Nat.zero_le _) hH

theorem lshat_iff_le_ldim {d : ℕ} {H : Finset (X → Bool)} (hH : H.Nonempty) :
    LShat d H ↔ d ≤ ldim H :=
  ⟨le_ldim, fun h => (lshat_ldim hH).of_le h⟩

theorem ldim_mono {H H' : Finset (X → Bool)} (h : H ⊆ H') : ldim H ≤ ldim H' := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp [ldim]
  · exact le_ldim ((lshat_ldim hH).mono h)

/-- `2^{ldim H} ≤ |H|`, so `ldim H ≤ log₂ |H|`. -/
theorem two_pow_ldim_le {H : Finset (X → Bool)} (hH : H.Nonempty) : 2 ^ ldim H ≤ #H :=
  two_pow_le_card (lshat_ldim hH)

/-! ### Online learners -/

/-- A deterministic online learner predicts from the history and the current point. -/
abbrev Learner (X : Type*) := List (X × Bool) → X → Bool

/-- The number of mistakes of `L` on the sequence `s`, after the history `hist`. -/
def mistakes (L : Learner X) : List (X × Bool) → List (X × Bool) → ℕ
  | _, [] => 0
  | hist, e :: s => (if L hist e.1 = e.2 then 0 else 1) + mistakes L (hist ++ [e]) s

/-- `f` labels every example of `s` correctly. -/
def Consistent (f : X → Bool) (s : List (X × Bool)) : Prop := ∀ e ∈ s, f e.1 = e.2

/-- **Adversary lower bound**: if `H` shatters a tree of depth `d`, then for every learner and
history there is a sequence, realizable by `H`, on which the learner makes at least `d`
mistakes. -/
theorem exists_mistakes_ge (L : Learner X) :
    ∀ {d : ℕ} {H : Finset (X → Bool)}, LShat d H → ∀ hist : List (X × Bool),
      ∃ s, (∃ f ∈ H, Consistent f s) ∧ d ≤ mistakes L hist s
  | 0, _, hH, _ => by
    obtain ⟨f, hf⟩ := hH
    exact ⟨[], ⟨f, hf, by simp [Consistent]⟩, le_rfl⟩
  | d + 1, H, ⟨x, h0, h1⟩, hist => by
    set y := !L hist x
    have hy : LShat d (split H x y) := by
      cases hb : L hist x
      · simpa [y, hb] using h1
      · simpa [y, hb] using h0
    obtain ⟨s, ⟨f, hf, hfs⟩, hs⟩ := exists_mistakes_ge L hy (hist ++ [(x, y)])
    have hfx : f x = y := (mem_filter.1 hf).2
    refine ⟨(x, y) :: s, ⟨f, split_subset H x y hf, ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hfx
      · exact hfs e he
    · have : L hist x ≠ y := by simp [y]
      simp only [mistakes, this, ↓reduceIte]
      omega

/-- **The Littlestone dimension lower bound**: every learner makes at least `ldim H` mistakes
on some sequence realizable by a nonempty class `H`. -/
theorem exists_mistakes_ge_ldim (L : Learner X) {H : Finset (X → Bool)} (hH : H.Nonempty) :
    ∃ s, (∃ f ∈ H, Consistent f s) ∧ ldim H ≤ mistakes L [] s :=
  exists_mistakes_ge L (lshat_ldim hH) []

/-- The version space: the functions of `H` consistent with the history. -/
def version (H : Finset (X → Bool)) (hist : List (X × Bool)) : Finset (X → Bool) :=
  H.filter fun f => ∀ e ∈ hist, f e.1 = e.2

theorem version_append (H : Finset (X → Bool)) (hist : List (X × Bool)) (e : X × Bool) :
    version H (hist ++ [e]) = split (version H hist) e.1 e.2 := by
  ext f
  simp only [version, split, mem_filter, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨⟨hf, fun e' he' => h e' (Or.inl he')⟩, h e (Or.inr rfl)⟩
  · rintro ⟨⟨hf, h⟩, he⟩
    refine ⟨hf, fun e' he' => ?_⟩
    rcases he' with he' | rfl
    · exact h e' he'
    · exact he

open Classical in
/-- **The Standard Optimal Algorithm**: predict `true` exactly when the `true`-half of the
version space shatters every depth that the `false`-half shatters. -/
noncomputable def soa (H : Finset (X → Bool)) : Learner X := fun hist x =>
  decide (∀ d, LShat d (split (version H hist) x false) → LShat d (split (version H hist) x true))

/-- After a mistake of the Standard Optimal Algorithm, the Littlestone dimension of the version
space drops. -/
theorem ldim_split_lt {H : Finset (X → Bool)} {hist : List (X × Bool)} {x : X} {y : Bool}
    (hne : (split (version H hist) x y).Nonempty) (hm : soa H hist x ≠ y) :
    ldim (split (version H hist) x y) < ldim (version H hist) := by
  classical
  set V := version H hist
  cases y with
  | false =>
    have hp : ∀ d, LShat d (split V x false) → LShat d (split V x true) := by
      simpa [soa, V] using hm
    have h0 := lshat_ldim hne
    exact le_ldim (d := ldim (split V x false) + 1) ⟨x, h0, hp _ h0⟩
  | true =>
    have hp : ∃ d, LShat d (split V x false) ∧ ¬LShat d (split V x true) := by
      simpa [soa, V] using hm
    obtain ⟨d, hd, hnd⟩ := hp
    have h1 := lshat_ldim hne
    have hlt : ldim (split V x true) < d := by
      by_contra hc
      exact hnd (h1.of_le (not_lt.1 hc))
    exact le_ldim (d := ldim (split V x true) + 1) ⟨x, hd.of_le hlt.le, h1⟩

/-- The Standard Optimal Algorithm makes at most `ldim (version H hist)` mistakes on every
continuation realizable by the version space. -/
theorem mistakes_soa_le_aux (H : Finset (X → Bool)) :
    ∀ (s hist : List (X × Bool)), (∃ f ∈ version H hist, Consistent f s) →
      mistakes (soa H) hist s ≤ ldim (version H hist)
  | [], _, _ => Nat.zero_le _
  | e :: s, hist, ⟨f, hf, hfs⟩ => by
    have hfe : f e.1 = e.2 := hfs e (List.mem_cons_self ..)
    have hf' : f ∈ version H (hist ++ [e]) := by
      rw [version_append]
      exact mem_filter.2 ⟨hf, hfe⟩
    have ih := mistakes_soa_le_aux H s (hist ++ [e])
      ⟨f, hf', fun e' he' => hfs e' (List.mem_cons_of_mem _ he')⟩
    rw [version_append] at ih
    simp only [mistakes]
    split_ifs with hc
    · have := ldim_mono (split_subset (version H hist) e.1 e.2)
      omega
    · have := ldim_split_lt ⟨f, mem_filter.2 ⟨hf, hfe⟩⟩ hc
      omega

/-- **The Littlestone dimension upper bound**: the Standard Optimal Algorithm makes at most
`ldim H` mistakes on every sequence realizable by `H`. -/
theorem mistakes_soa_le (H : Finset (X → Bool)) (s : List (X × Bool))
    (hs : ∃ f ∈ H, Consistent f s) : mistakes (soa H) [] s ≤ ldim H := by
  have hv : version H [] = H := by simp [version]
  have := mistakes_soa_le_aux H s []
  rw [hv] at this
  exact this hs

/-! ### The halving algorithm -/

open Classical in
/-- **The halving algorithm**: predict the majority label of the version space. -/
noncomputable def halving (H : Finset (X → Bool)) : Learner X := fun hist x =>
  decide (#(split (version H hist) x false) ≤ #(split (version H hist) x true))

theorem two_pow_mistakes_halving_aux (H : Finset (X → Bool)) :
    ∀ (s hist : List (X × Bool)), (∃ f ∈ version H hist, Consistent f s) →
      2 ^ mistakes (halving H) hist s ≤ #(version H hist)
  | [], _, ⟨f, hf, _⟩ => by
    simp only [mistakes, pow_zero]
    exact card_pos.2 ⟨f, hf⟩
  | e :: s, hist, ⟨f, hf, hfs⟩ => by
    have hfe : f e.1 = e.2 := hfs e (List.mem_cons_self ..)
    have hf' : f ∈ version H (hist ++ [e]) := by
      rw [version_append]
      exact mem_filter.2 ⟨hf, hfe⟩
    have ih := two_pow_mistakes_halving_aux H s (hist ++ [e])
      ⟨f, hf', fun e' he' => hfs e' (List.mem_cons_of_mem _ he')⟩
    rw [version_append] at ih
    have hsum := card_split_add (version H hist) e.1
    simp only [mistakes]
    split_ifs with hc
    · rw [zero_add]
      exact ih.trans (card_le_card (split_subset _ _ _))
    · rw [add_comm, pow_succ]
      have hle : 2 * #(split (version H hist) e.1 e.2) ≤ #(version H hist) := by
        obtain ⟨x, y⟩ := e
        cases y with
        | false =>
          have : #(split (version H hist) x false) ≤ #(split (version H hist) x true) := by
            simpa [halving] using hc
          simp only at hsum this ⊢
          omega
        | true =>
          have : #(split (version H hist) x true) < #(split (version H hist) x false) := by
            simpa [halving] using hc
          simp only at hsum this ⊢
          omega
      omega

/-- **The halving bound**: on every sequence realizable by `H`, the halving algorithm makes `M`
mistakes with `2^M ≤ |H|`. -/
theorem two_pow_mistakes_halving_le (H : Finset (X → Bool)) (s : List (X × Bool))
    (hs : ∃ f ∈ H, Consistent f s) : 2 ^ mistakes (halving H) [] s ≤ #H := by
  have hv : version H [] = H := by simp [version]
  have := two_pow_mistakes_halving_aux H s []
  rw [hv] at this
  exact this hs

end Littlestone
