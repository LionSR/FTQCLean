/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls
import FTQCLean.FT.Counting.Peierls.WitnessTrees

/-!
# The pieces of a fault through the levels of a concatenated code

A level reduction maps the faults of a circuit to the faults of the circuit it simulates. Here
the locations of all levels form one finite type `X`, the faults are functions `G : X → M`, and
the reduction of one level is a map `R : (X → M) → (X → M)`, accepted or not (`Acc`). Iterating
`R` from the top level, `R^[k] F` is the fault of the circuit simulated by `k` levels of
concatenation. Each reduction is assumed to have the properties of the level reduction of a
postselected scheme:

* `hsupp`: an accepted fault reduces to faults at its bad locations `bad G` only;
* `hhalf`: there are at most half as many bad locations as faults;
* `hpar`: a bad location is the parent (`par`) of a fault;
* `hnear`: two locations with the same parent are near each other (`near`);
* `hsep`: two faults no location of which is near a location of the other reduce separately,
  and each of them is accepted when their sum is.

The graph on `X` joins near locations and a location to its parents (`LevelPieces.graph`). If
the fault `F` of the top level, confined to the fault path `Φ`, is accepted at every level and
its reduction `R^[k] F` is not zero, then there is a *piece* `U` of the faults of all levels
(`LevelPieces.exists_piece`): a connected set containing a location where `R^[k] F` is not zero,
with no location of `Φ` outside `U` next to it, such that the faults of `Φ` outside `U` are
still accepted at every level, and with at least `2 ^ k` and at least half of its locations in
`Φ`. This is the combinatorial core of the level reduction of a postselected scheme
(P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0703264, §§6–8): a wrong output that
is accepted comes from a connected cluster of faults of the top level that is accepted alone,
and the rest of the faults are accepted without it.

## Main definitions

* `LevelPieces.supp`, `LevelPieces.restr`: the support and the restriction of a fault.
* `LevelPieces.graph`: the graph of nearness and parenthood.

## Main statements

* `LevelPieces.restr_iterate`: the reduction of a fault restricted to a union of components is
  the restriction of the reduction.
* `LevelPieces.exists_piece`: the piece of an accepted fault with a nonzero reduction.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§6–8 and Lemmas 1–5; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Procedure 14.1.
-/

open Finset

namespace LevelPieces

variable {X M : Type*} [Fintype X] [DecidableEq X] [AddCommGroup M] [DecidableEq M]

/-- The locations where the fault `G` is not zero. -/
def supp (G : X → M) : Finset X :=
  univ.filter fun x => G x ≠ 0

omit [DecidableEq X] in
theorem mem_supp {G : X → M} {x : X} : x ∈ supp G ↔ G x ≠ 0 := by
  simp [supp]

/-- The fault `G` on the locations of `U`, and no fault elsewhere. -/
def restr (U : Finset X) (G : X → M) : X → M :=
  fun x => if x ∈ U then G x else 0

omit [Fintype X] [DecidableEq M] in
theorem restr_apply (U : Finset X) (G : X → M) (x : X) :
    restr U G x = if x ∈ U then G x else 0 := rfl

theorem supp_restr_subset (U : Finset X) (G : X → M) : supp (restr U G) ⊆ U := fun x hx => by
  by_contra h
  exact mem_supp.mp hx (by simp [restr, h])

theorem supp_restr_subset_supp (U : Finset X) (G : X → M) : supp (restr U G) ⊆ supp G :=
  fun x hx => by
    rw [mem_supp, restr_apply] at *
    split_ifs at hx
    exacts [hx, absurd rfl hx]

theorem restr_add_restr_sdiff {U W : Finset X} {G : X → M} (hG : supp G ⊆ W) :
    restr U G + restr (W \ U) G = G := by
  funext x
  simp only [Pi.add_apply, restr_apply, mem_sdiff]
  by_cases hU : x ∈ U
  · simp [hU]
  · by_cases hW : x ∈ W
    · simp [hU, hW]
    · have : G x = 0 := by
        by_contra h
        exact hW (hG (mem_supp.mpr h))
      simp [hU, hW, this]

/-- **The graph of the levels**: near locations are joined, and so is a location to each of its
parents. -/
def graph (near par : X → X → Prop) : SimpleGraph X :=
  SimpleGraph.fromRel fun a b => near a b ∨ par a b

variable {R : (X → M) → (X → M)} {Acc : (X → M) → Prop} {bad : (X → M) → Finset X}
  {near par : X → X → Prop}

/-- **One level of a union of components.** Let `U` be a union of components of `W` in the graph
of the levels, and let the fault `G` and its reduction lie in `W`. If `G` is accepted, so
are its parts in `U` and outside `U`, and they reduce to the parts of the reduction of `G`. -/
theorem restr_step
    (hsupp : ∀ G, Acc G → ∀ x, R G x ≠ 0 → x ∈ bad G)
    (hpar : ∀ G x, x ∈ bad G → ∃ s, G s ≠ 0 ∧ par x s)
    (hnear : ∀ x s s', par x s → par x s' → s ≠ s' → near s s')
    (hsep : ∀ G₁ G₂, (∀ a b, G₁ a ≠ 0 → G₂ b ≠ 0 → a ≠ b ∧ ¬near a b ∧ ¬near b a) →
      Acc (G₁ + G₂) → Acc G₁ ∧ R (G₁ + G₂) = R G₁ + R G₂)
    {U W : Finset X} (hU : ∀ a ∈ U, ∀ b ∈ W \ U, ¬(graph near par).Adj a b)
    {G : X → M} (hG : supp G ⊆ W) (hRG : supp (R G) ⊆ W) (hacc : Acc G) :
    (Acc (restr U G) ∧ R (restr U G) = restr U (R G)) ∧
      Acc (restr (W \ U) G) ∧ R (restr (W \ U) G) = restr (W \ U) (R G) := by
  have hadj : ∀ a ∈ U, ∀ b ∈ W \ U, ¬near a b ∧ ¬near b a ∧ ¬par a b ∧ ¬par b a :=
    fun a ha b hb => by
      have hne : a ≠ b := fun h => (mem_sdiff.mp hb).2 (h ▸ ha)
      have h := hU a ha b hb
      simp only [graph, SimpleGraph.fromRel_adj, ne_eq, hne, not_false_eq_true, true_and,
        not_or] at h
      exact ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩
  have hsum := restr_add_restr_sdiff (U := U) hG
  have hs1 : ∀ a b, restr U G a ≠ 0 → restr (W \ U) G b ≠ 0 → a ≠ b ∧ ¬near a b ∧ ¬near b a :=
    fun a b ha hb => by
      have ha' := supp_restr_subset U G (mem_supp.mpr ha)
      have hb' := supp_restr_subset (W \ U) G (mem_supp.mpr hb)
      exact ⟨fun h => (mem_sdiff.mp hb').2 (h ▸ ha'), (hadj a ha' b hb').1, (hadj a ha' b hb').2.1⟩
  have hs2 : ∀ a b, restr (W \ U) G a ≠ 0 → restr U G b ≠ 0 →
      a ≠ b ∧ ¬near a b ∧ ¬near b a := fun a b ha hb => by
    obtain ⟨h1, h2, h3⟩ := hs1 b a hb ha
    exact ⟨Ne.symm h1, h3, h2⟩
  obtain ⟨hA1, hR⟩ := hsep _ _ hs1 (by rw [hsum]; exact hacc)
  obtain ⟨hA2, -⟩ := hsep _ _ hs2 (by rw [add_comm, hsum]; exact hacc)
  rw [hsum] at hR
  -- where the two reductions live
  have hin : ∀ x, R (restr U G) x ≠ 0 → x ∈ U := fun x hx => by
    obtain ⟨s, hs, hps⟩ := hpar _ x (hsupp _ hA1 x hx)
    have hsU := supp_restr_subset U G (mem_supp.mpr hs)
    by_contra hxU
    have hx2 : R (restr (W \ U) G) x = 0 := by
      by_contra h2
      obtain ⟨s', hs', hps'⟩ := hpar _ x (hsupp _ hA2 x h2)
      have hs'U := supp_restr_subset (W \ U) G (mem_supp.mpr hs')
      have hne : s ≠ s' := fun h => (mem_sdiff.mp hs'U).2 (h ▸ hsU)
      exact (hadj s hsU s' hs'U).1 (hnear x s s' hps hps' hne)
    have hxW : x ∈ W := hRG (mem_supp.mpr (by rw [hR, Pi.add_apply, hx2, add_zero]; exact hx))
    exact (hadj s hsU x (mem_sdiff.mpr ⟨hxW, hxU⟩)).2.2.2 hps
  have hout : ∀ x, R (restr (W \ U) G) x ≠ 0 → x ∈ W \ U := fun x hx => by
    obtain ⟨s, hs, hps⟩ := hpar _ x (hsupp _ hA2 x hx)
    have hsU := supp_restr_subset (W \ U) G (mem_supp.mpr hs)
    have hx1 : R (restr U G) x = 0 := by
      by_contra h1
      obtain ⟨s', hs', hps'⟩ := hpar _ x (hsupp _ hA1 x h1)
      have hs'U := supp_restr_subset U G (mem_supp.mpr hs')
      have hne : s' ≠ s := fun h => (mem_sdiff.mp hsU).2 (h ▸ hs'U)
      exact (hadj s' hs'U s hsU).1 (hnear x s' s hps' hps hne)
    have hxW : x ∈ W := hRG (mem_supp.mpr (by rw [hR, Pi.add_apply, hx1, zero_add]; exact hx))
    refine mem_sdiff.mpr ⟨hxW, fun hxU => ?_⟩
    exact (hadj x hxU s hsU).2.2.1 hps
  refine ⟨⟨hA1, funext fun x => ?_⟩, hA2, funext fun x => ?_⟩
  · rw [restr_apply, hR, Pi.add_apply]
    split_ifs with hxU
    · by_cases h2 : R (restr (W \ U) G) x = 0
      · rw [h2, add_zero]
      · exact absurd hxU (mem_sdiff.mp (hout x h2)).2
    · by_contra h1
      exact hxU (hin x h1)
  · rw [restr_apply, hR, Pi.add_apply]
    split_ifs with hxU
    · by_cases h1 : R (restr U G) x = 0
      · rw [h1, zero_add]
      · exact absurd (hin x h1) (mem_sdiff.mp hxU).2
    · by_contra h2
      exact hxU (hout x h2)

/-- **Through all the levels.** Let `U` be a union of components of `W` in the graph of the
levels, where `W` contains the faults of every level `n ≤ k` of the reduction of `F`. If `F` is
accepted at every level, so are its parts in `U` and outside `U`, and they reduce, at every
level, to the parts of the reduction of `F`. -/
theorem restr_iterate
    (hsupp : ∀ G, Acc G → ∀ x, R G x ≠ 0 → x ∈ bad G)
    (hpar : ∀ G x, x ∈ bad G → ∃ s, G s ≠ 0 ∧ par x s)
    (hnear : ∀ x s s', par x s → par x s' → s ≠ s' → near s s')
    (hsep : ∀ G₁ G₂, (∀ a b, G₁ a ≠ 0 → G₂ b ≠ 0 → a ≠ b ∧ ¬near a b ∧ ¬near b a) →
      Acc (G₁ + G₂) → Acc G₁ ∧ R (G₁ + G₂) = R G₁ + R G₂)
    {U W : Finset X} (hU : ∀ a ∈ U, ∀ b ∈ W \ U, ¬(graph near par).Adj a b)
    {k : ℕ} {F : X → M} (hW : ∀ n ≤ k, supp (R^[n] F) ⊆ W) (hacc : ∀ n < k, Acc (R^[n] F)) :
    ∀ n ≤ k, (n < k → Acc (R^[n] (restr U F)) ∧ Acc (R^[n] (restr (W \ U) F))) ∧
      R^[n] (restr U F) = restr U (R^[n] F) ∧
        R^[n] (restr (W \ U) F) = restr (W \ U) (R^[n] F) := by
  intro n hn
  induction n with
  | zero => exact ⟨fun _ => ⟨by simpa using (restr_step hsupp hpar hnear hsep hU (hW 0 hn)
      (by simpa using hW 1 (by omega)) (by simpa using hacc 0 (by omega))).1.1,
      by simpa using (restr_step hsupp hpar hnear hsep hU (hW 0 hn)
      (by simpa using hW 1 (by omega)) (by simpa using hacc 0 (by omega))).2.1⟩, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨-, h1, h2⟩ := ih (by omega)
    have hs := restr_step hsupp hpar hnear hsep hU (hW n (by omega))
      (by rw [← Function.iterate_succ_apply' R n F]; exact hW (n + 1) hn) (hacc n (by omega))
    have e1 : R^[n + 1] (restr U F) = restr U (R^[n + 1] F) := by
      rw [Function.iterate_succ_apply', h1, hs.1.2, ← Function.iterate_succ_apply' R n F]
    have e2 : R^[n + 1] (restr (W \ U) F) = restr (W \ U) (R^[n + 1] F) := by
      rw [Function.iterate_succ_apply', h2, hs.2.2, ← Function.iterate_succ_apply' R n F]
    refine ⟨fun hlt => ?_, e1, e2⟩
    have hs' := restr_step hsupp hpar hnear hsep hU (hW (n + 1) hn)
      (by rw [← Function.iterate_succ_apply' R (n + 1) F]; exact hW (n + 2) (by omega))
      (hacc (n + 1) hlt)
    rw [e1, e2]
    exact ⟨hs'.1.1, hs'.2.1⟩

omit [DecidableEq X] in
/-- **Halving along the levels**: an accepted fault reduces to at most half as many faults, so
the faults of the levels below `H` add up to at most the faults of `H`, and there are at most
`|H| / 2 ^ k` faults `k` levels below. -/
theorem card_supp_iterate_le
    (hsupp : ∀ G, Acc G → ∀ x, R G x ≠ 0 → x ∈ bad G)
    (hhalf : ∀ G, 2 * (bad G).card ≤ (supp G).card) :
    ∀ (k : ℕ) (H : X → M), (∀ n < k, Acc (R^[n] H)) →
      ∑ n ∈ range k, (supp (R^[n + 1] H)).card ≤ (supp H).card ∧
        2 ^ k * (supp (R^[k] H)).card ≤ (supp H).card := by
  have hstep : ∀ G, Acc G → 2 * (supp (R G)).card ≤ (supp G).card := fun G hG =>
    (Nat.mul_le_mul_left 2 (card_le_card fun x hx => hsupp G hG x (mem_supp.mp hx))).trans
      (hhalf G)
  intro k
  induction k with
  | zero => intro H _; simp
  | succ k ih =>
    intro H hacc
    have hR := hstep H (by simpa using hacc 0 (by omega))
    obtain ⟨h1, h2⟩ := ih (R H) fun n hn => by
      have h := hacc (n + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h
    have h1' : ∑ n ∈ range k, (supp (R^[n + 1 + 1] H)).card ≤ (supp (R H)).card :=
      (Finset.sum_congr rfl fun n _ => by rw [Function.iterate_succ_apply]).trans_le h1
    refine ⟨?_, ?_⟩
    · rw [sum_range_succ', zero_add, Function.iterate_one]
      omega
    · rw [Function.iterate_succ_apply, pow_succ]
      nlinarith

/-- **The piece of an accepted fault with a nonzero reduction.** Let the fault `F` of the top
level, confined to the fault path `Φ`, be accepted at each of the `k` levels, with a nonzero
reduction `R^[k] F`. Then there is a connected set `U` in the graph of the levels, containing a
location where `R^[k] F` is not zero, with no location of `Φ` outside `U` joined to `U`, such that
the faults of `F` outside `U` are accepted at every level, and with
`|U| ≤ 2 |U ∩ Φ|` and `2 ^ k ≤ |U ∩ Φ|`. Every location of `U` lies in `Φ` or carries a fault of
one of the reductions `R^[n + 1] F`, `n < k`, and the faults of `F` in `U` are accepted at every
level, with the reductions of `F` in `U` as their reductions. -/
theorem exists_piece
    (hsupp : ∀ G, Acc G → ∀ x, R G x ≠ 0 → x ∈ bad G)
    (hhalf : ∀ G, 2 * (bad G).card ≤ (supp G).card)
    (hpar : ∀ G x, x ∈ bad G → ∃ s, G s ≠ 0 ∧ par x s)
    (hnear : ∀ x s s', par x s → par x s' → s ≠ s' → near s s')
    (hsep : ∀ G₁ G₂, (∀ a b, G₁ a ≠ 0 → G₂ b ≠ 0 → a ≠ b ∧ ¬near a b ∧ ¬near b a) →
      Acc (G₁ + G₂) → Acc G₁ ∧ R (G₁ + G₂) = R G₁ + R G₂)
    {k : ℕ} {F : X → M} {Φ : Finset X} (hF : supp F ⊆ Φ) (hacc : ∀ n < k, Acc (R^[n] F))
    (hne : R^[k] F ≠ 0) :
    ∃ U : Finset X, (graph near par).IsConnectedFinset U ∧ (∃ x ∈ U, R^[k] F x ≠ 0) ∧
      (∀ a ∈ U, ∀ b ∈ Φ, b ∉ U → ¬(graph near par).Adj a b) ∧
      (∀ n < k, Acc (R^[n] (restr (Φ \ U) F))) ∧
      U.card ≤ 2 * (U ∩ Φ).card ∧ 2 ^ k ≤ (U ∩ Φ).card ∧
      U ⊆ Φ ∪ ((range k).biUnion fun n => supp (R^[n + 1] F)) ∧
      (∀ n < k, Acc (R^[n] (restr U F))) ∧ ∀ n ≤ k, R^[n] (restr U F) = restr U (R^[n] F) := by
  set W : Finset X := Φ ∪ (range k).biUnion fun n => supp (R^[n + 1] F) with hWdef
  have hW : ∀ n ≤ k, supp (R^[n] F) ⊆ W := fun n hn => by
    rcases n with _ | n
    · exact hF.trans subset_union_left
    · exact (subset_biUnion_of_mem (fun n => supp (R^[n + 1] F))
        (mem_range.mpr (by omega))).trans subset_union_right
  have hsum : ∑ v ∈ W, Pi.single v (R^[k] F v) ≠ 0 := by
    intro h
    refine hne (funext fun x => ?_)
    have hx := congrFun h x
    rw [Finset.sum_apply, Pi.zero_apply] at hx
    by_cases hxW : x ∈ W
    · rw [Finset.sum_eq_single x (fun b _ hb => Pi.single_eq_of_ne' hb _)
        (fun h => absurd hxW h), Pi.single_eq_same] at hx
      exact hx
    · by_contra h'
      exact hxW (hW k le_rfl (mem_supp.mpr h'))
  obtain ⟨U, hUW, hconn, hiso, hU⟩ :=
    (graph near par).exists_isolated_connected_sum_ne_zero W _ hsum
  have hroot : ∃ x ∈ U, R^[k] F x ≠ 0 := by
    by_contra h
    push Not at h
    refine hU (Finset.sum_eq_zero fun v hv => ?_)
    rw [h v hv, Pi.single_zero]
  have hall := restr_iterate hsupp hpar hnear hsep hiso hW hacc
  have hΦU : restr (W \ U) F = restr (Φ \ U) F := funext fun x => by
    simp only [restr_apply, mem_sdiff]
    by_cases hxΦ : x ∈ Φ
    · simp [hxΦ, hWdef]
    · have : F x = 0 := by
        by_contra h
        exact hxΦ (hF (mem_supp.mpr h))
      simp [hxΦ, this]
  -- the faults of the piece
  have haccU : ∀ n < k, Acc (R^[n] (restr U F)) := fun n hn => ((hall n hn.le).1 hn).1
  obtain ⟨hcard1, hcard2⟩ := card_supp_iterate_le hsupp hhalf k (restr U F) haccU
  have hsuppU : (supp (restr U F)).card ≤ (U ∩ Φ).card :=
    card_le_card fun x hx => mem_inter.mpr ⟨supp_restr_subset U F hx,
      hF (supp_restr_subset_supp U F hx)⟩
  have hlev : ∀ n < k, (U ∩ supp (R^[n + 1] F)).card ≤ (supp (R^[n + 1] (restr U F))).card :=
    fun n hn => card_le_card fun x hx => by
      rw [(hall (n + 1) hn).2.1, mem_supp, restr_apply]
      simp only [(mem_inter.mp hx).1, ↓reduceIte]
      exact mem_supp.mp (mem_inter.mp hx).2
  refine ⟨U, hconn, hroot, fun a ha b hb hbU => hiso a ha b (mem_sdiff.mpr
    ⟨mem_union_left _ hb, hbU⟩), fun n hn => hΦU ▸ ((hall n hn.le).1 hn).2, ?_, ?_, hUW, haccU,
    fun n hn => (hall n hn).2.1⟩
  · have hUsub : U ⊆ (U ∩ Φ) ∪ (range k).biUnion fun n => U ∩ supp (R^[n + 1] F) := by
      intro x hx
      rcases mem_union.mp (hUW hx) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)
      · obtain ⟨n, hn, hxn⟩ := mem_biUnion.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨n, hn, mem_inter.mpr ⟨hx, hxn⟩⟩)
    calc U.card ≤ (U ∩ Φ).card + ∑ n ∈ range k, (U ∩ supp (R^[n + 1] F)).card :=
          (card_le_card hUsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left card_biUnion_le _))
      _ ≤ (U ∩ Φ).card + ∑ n ∈ range k, (supp (R^[n + 1] (restr U F))).card :=
          Nat.add_le_add_left (sum_le_sum fun n hn => hlev n (mem_range.mp hn)) _
      _ ≤ 2 * (U ∩ Φ).card := by omega
  · obtain ⟨x, hxU, hx⟩ := hroot
    have hpos : 1 ≤ (supp (R^[k] (restr U F))).card := by
      refine card_pos.mpr ⟨x, mem_supp.mpr ?_⟩
      rw [(hall k le_rfl).2.1, restr_apply]
      simp only [hxU, ↓reduceIte]
      exact hx
    nlinarith

/-- **The witness trees of a piece.** Let the locations carry levels `lev`, one up from a fault to
its parent, with the faults of the top level `F` at the level zero, and let every bad location
`x` of a fault have an admissible set `ω x ∈ fam x` of faulty children of its own
(Procedure 14.1: the witness sets of distinct bad locations are disjoint). Let `U` hold only
faults of `F` and of its reductions, with the faults of `F` in `U` accepted at the levels below
`k` and reducing to the faults of the reductions in `U`. Then every location of `U` above the
level zero has an admissible set of its own in `U`: `U` is witnessed
(`WitnessTrees.IsWitnessed`). -/
theorem exists_isWitnessed [DecidableRel par] {lev : X → ℕ} {fam : X → Finset (Finset X)}
    (hfam : WitnessTrees.IsFamily par fam)
    (hsupp : ∀ G, Acc G → ∀ x, R G x ≠ 0 → x ∈ bad G)
    (hpar : ∀ G x, x ∈ bad G → ∃ s, G s ≠ 0 ∧ par x s)
    (hlev : ∀ x s, par x s → lev x = lev s + 1)
    (hwit : ∀ G, ∃ ω : X → Finset X, (∀ x ∈ bad G, ω x ⊆ supp G ∧ ω x ∈ fam x) ∧
      ∀ x ∈ bad G, ∀ y ∈ bad G, x ≠ y → Disjoint (ω x) (ω y))
    {k : ℕ} {F : X → M} {Φ U : Finset X} (hF : supp F ⊆ Φ) (hΦ : ∀ x ∈ Φ, lev x = 0)
    (hacc : ∀ n < k, Acc (R^[n] F))
    (hUsub : U ⊆ Φ ∪ ((range k).biUnion fun n => supp (R^[n + 1] F)))
    (haccU : ∀ n < k, Acc (R^[n] (restr U F)))
    (hres : ∀ n ≤ k, R^[n] (restr U F) = restr U (R^[n] F)) :
    ∃ ω, WitnessTrees.IsWitnessed fam lev U ω := by
  classical
  have hlevel : ∀ n ≤ k, ∀ x ∈ supp (R^[n] F), lev x = n := by
    intro n hn
    induction n with
    | zero => exact fun x hx => hΦ x (hF (by simpa using hx))
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      obtain ⟨s, hs, hxs⟩ := hpar _ x (hsupp _ (hacc n (by omega)) x (mem_supp.mp hx))
      rw [hlev x s hxs, ih (by omega) s (mem_supp.mpr hs)]
  choose ω hω using fun n => hwit (R^[n] (restr U F))
  let ω' : X → Finset X := fun v => if 0 < lev v then ω (lev v - 1) v else ∅
  have hbad : ∀ v ∈ U, 0 < lev v → v ∈ bad (R^[lev v - 1] (restr U F)) ∧ lev v ≤ k := by
    intro v hv hpos
    rcases mem_union.mp (hUsub hv) with hΦv | hv'
    · exact absurd (hΦ v hΦv) (by omega)
    obtain ⟨n, hn, hvn⟩ := mem_biUnion.mp hv'
    have hn := mem_range.mp hn
    have hl := hlevel (n + 1) (by omega) v hvn
    rw [show lev v - 1 = n by omega]
    refine ⟨hsupp _ (haccU n hn) v ?_, by omega⟩
    rw [← Function.iterate_succ_apply' R n, hres (n + 1) (by omega), restr_apply]
    simp only [hv, ↓reduceIte]
    exact mem_supp.mp hvn
  have hsub : ∀ n ≤ k, supp (R^[n] (restr U F)) ⊆ U := fun n hn => by
    rw [hres n hn]
    exact supp_restr_subset U _
  have hlev' : ∀ v ∈ U, 0 < lev v → ∀ a ∈ ω' v, lev v = lev a + 1 := fun v hv hpos a ha => by
    simp only [ω', hpos, ↓reduceIte] at ha
    exact hlev v a ((WitnessTrees.mem_children par).mp
      ((hfam v _ ((hω _).1 v (hbad v hv hpos).1).2).1 ha))
  refine ⟨ω', fun v hv hpos => ?_, fun v _ h0 => by simp [ω', h0], fun v hv v' hv' hne => ?_⟩
  · obtain ⟨hb, hk⟩ := hbad v hv hpos
    have h := (hω (lev v - 1)).1 v hb
    simp only [ω', hpos, ↓reduceIte]
    exact ⟨h.2, h.1.trans (hsub _ (by omega))⟩
  · rcases Nat.eq_zero_or_pos (lev v) with h1 | h1
    · simp [ω', h1]
    rcases Nat.eq_zero_or_pos (lev v') with h2 | h2
    · simp [ω', h2]
    by_cases he : lev v = lev v'
    · have hb' := (hbad v' hv' h2).1
      rw [← he] at hb'
      simp only [ω', h1, h2, ↓reduceIte]
      rw [← he]
      exact (hω _).2 v (hbad v hv h1).1 v' hb' hne
    · refine disjoint_left.mpr fun a ha ha' => he ?_
      rw [hlev' v hv h1 a ha, hlev' v' hv' h2 a ha']

end LevelPieces
