/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# The Gallai–Milgram theorem

Let `E` be a directed graph on `V`. A *path cover* of a finite set `s` is a successor function
`nxt : V → Option V` that is injective, follows edges of `E` inside `s`, and has no cycles
(`GallaiMilgram.IsPathCover`). Its components are vertex-disjoint directed paths covering `s`,
and each path has exactly one *terminal* vertex, with no successor (`GallaiMilgram.ter`); so the
number of paths is the number of terminals.

**Theorem** (`GallaiMilgram.exists_cover`; Gallai and Milgram 1960). If every independent subset
of `s` has at most `a` elements, then `s` has a path cover with at most `a` paths.

**Corollary** (`GallaiMilgram.exists_hamiltonian_path`; Rédei 1934). Every tournament has a
Hamiltonian path: its independent sets have at most one element.

**Proof** (Diestel, *Graph Theory*, Theorem 2.5.1). It suffices to show that a path cover with
terminal set `T`, `|T| > a`, can be replaced by one with `|T| - 1` terminals, all in `T`
(`GallaiMilgram.exists_smaller`); we induct on `s`. As `|T| > a`, two terminals `x ≠ y` are joined
by an edge `x → y`. If `y` has no predecessor, attach `y` after `x`. Otherwise let `u` precede `y`;
delete `y`, so that `u` becomes a terminal, and improve the cover of `s - y` by induction, to one
with terminal set `T'' ⊆ T - y + u` of size `|T| - 1`. Re-insert `y` after `u` if `u ∈ T''`, after
`x` if `x ∈ T''`; one of the two holds, as `T''` cannot miss both `u` and `x`.

## References

* T. Gallai and A. N. Milgram, *Verallgemeinerung eines graphentheoretischen Satzes von Rédei*,
  Acta Sci. Math. (Szeged) 21 (1960).
* L. Rédei, *Ein kombinatorischer Satz*, Acta Litt. Szeged 7 (1934).
* R. Diestel, *Graph Theory*, Theorem 2.5.1.
-/

open Finset Relation

namespace GallaiMilgram

variable {V : Type*} {E : V → V → Prop}

/-- The successor relation of `nxt` inside `s`. -/
def Step (s : Finset V) (nxt : V → Option V) (a b : V) : Prop := a ∈ s ∧ nxt a = some b

variable (E) in
/-- `nxt` is a path cover of `s`: injective successors along edges of `E`, inside `s`, and no
cycles. -/
structure IsPathCover (s : Finset V) (nxt : V → Option V) : Prop where
  edge : ∀ v ∈ s, ∀ w, nxt v = some w → w ∈ s ∧ E v w
  inj : ∀ u ∈ s, ∀ v ∈ s, ∀ w, nxt u = some w → nxt v = some w → u = v
  acyc : ∀ v, ¬ TransGen (Step s nxt) v v

/-- The terminal vertices: one per path. -/
def ter (s : Finset V) (nxt : V → Option V) : Finset V := {v ∈ s | nxt v = none}

theorem mem_ter {s : Finset V} {nxt : V → Option V} {v : V} :
    v ∈ ter s nxt ↔ v ∈ s ∧ nxt v = none := mem_filter

variable (E) in
/-- `I` is independent: no edge in either direction. -/
def Indep (I : Finset V) : Prop := ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ E u v

/-- The trivial cover by one-vertex paths. -/
theorem isPathCover_none (s : Finset V) : IsPathCover E s fun _ => none :=
  ⟨by simp, by simp, fun v h => by
    obtain ⟨b, ⟨-, hb⟩, -⟩ := TransGen.head'_iff.1 h
    simp at hb⟩

/-- **Re-inserting** `y` as a one-vertex path. -/
theorem extend [DecidableEq V] {s : Finset V} {y : V} {nxt : V → Option V} (hy : y ∈ s)
    (P : IsPathCover E (s.erase y) nxt) :
    IsPathCover E s (Function.update nxt y none) ∧
      ter s (Function.update nxt y none) = insert y (ter (s.erase y) nxt) ∧
      ∀ v ∈ s, Function.update nxt y none v ≠ some y := by
  have hne : ∀ v w, Function.update nxt y none v = some w → v ≠ y ∧ nxt v = some w :=
    fun v w h => by
      by_cases hv : v = y
      · subst hv; simp at h
      · rw [Function.update_of_ne hv] at h; exact ⟨hv, h⟩
  refine ⟨⟨fun v hv w h => ?_, fun u hu v hv w hu' hv' => ?_, fun v h => ?_⟩, ?_, ?_⟩
  · obtain ⟨hvy, h⟩ := hne v w h
    exact ⟨mem_of_mem_erase (P.edge v (mem_erase.2 ⟨hvy, hv⟩) w h).1,
      (P.edge v (mem_erase.2 ⟨hvy, hv⟩) w h).2⟩
  · obtain ⟨huy, hu'⟩ := hne u w hu'
    obtain ⟨hvy, hv'⟩ := hne v w hv'
    exact P.inj u (mem_erase.2 ⟨huy, hu⟩) v (mem_erase.2 ⟨hvy, hv⟩) w hu' hv'
  · refine P.acyc v (TransGen.mono (fun a b hab => ?_) v v h)
    obtain ⟨ha, hab⟩ := hab
    obtain ⟨hay, hab⟩ := hne a b hab
    exact ⟨mem_erase.2 ⟨hay, ha⟩, hab⟩
  · ext v
    simp only [mem_ter, mem_insert, mem_erase]
    by_cases hv : v = y
    · subst hv; simp [hy]
    · rw [Function.update_of_ne hv]; tauto
  · intro v hv h
    obtain ⟨hvy, h⟩ := hne v y h
    exact (mem_erase.1 (P.edge v (mem_erase.2 ⟨hvy, hv⟩) y h).1).1 rfl

/-- **Attaching** a terminal `y` without predecessor after the terminal `x`. -/
theorem append [DecidableEq V] {s : Finset V} {x y : V} {nxt : V → Option V}
    (P : IsPathCover E s nxt)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hxt : nxt x = none) (hyt : nxt y = none)
    (hnp : ∀ v ∈ s, nxt v ≠ some y) (he : E x y) :
    IsPathCover E s (Function.update nxt x (some y)) ∧
      ter s (Function.update nxt x (some y)) = (ter s nxt).erase x := by
  have hcase : ∀ v w, (Function.update nxt x (some y)) v = some w →
      (v = x ∧ w = y) ∨ (v ≠ x ∧ nxt v = some w) :=
    fun v w h => by
      by_cases hv : v = x
      · subst hv; simp at h; exact Or.inl ⟨rfl, h.symm⟩
      · rw [Function.update_of_ne hv] at h; exact Or.inr ⟨hv, h⟩
  have hy' : (Function.update nxt x (some y)) y = none := by
    rw [Function.update_of_ne hxy.symm]; exact hyt
  -- steps not ending at `y` are old steps
  have hold : ∀ a b, TransGen (Step s (Function.update nxt x (some y))) a b → b ≠ y →
      TransGen (Step s nxt) a b := by
    intro a b h
    induction h with
    | single hab =>
      intro hb
      obtain ⟨ha, hab⟩ := hab
      rcases hcase _ _ hab with ⟨-, rfl⟩ | ⟨-, hab⟩
      · exact absurd rfl hb
      · exact TransGen.single ⟨ha, hab⟩
    | tail hac hcb ih =>
      intro hb
      obtain ⟨hc, hcb⟩ := hcb
      rcases hcase _ _ hcb with ⟨-, rfl⟩ | ⟨-, hcb'⟩
      · exact absurd rfl hb
      · refine TransGen.tail (ih ?_) ⟨hc, hcb'⟩
        rintro rfl
        rw [hy'] at hcb
        simp at hcb
  refine ⟨⟨fun v hv w h => ?_, fun u hu v hv w hu' hv' => ?_, fun v h => ?_⟩, ?_⟩
  · rcases hcase v w h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact ⟨hy, he⟩
    · exact P.edge v hv w h
  · rcases hcase u w hu' with ⟨rfl, rfl⟩ | ⟨hux, hu2⟩ <;>
      rcases hcase v w hv' with ⟨rfl, hw⟩ | ⟨hvx, hv2⟩
    · rfl
    · exact absurd hv2 (hnp v hv)
    · subst hw; exact absurd hu2 (hnp u hu)
    · exact P.inj u hu v hv w hu2 hv2
  · by_cases hvy : v = y
    · subst hvy
      obtain ⟨b, ⟨-, hb⟩, -⟩ := TransGen.head'_iff.1 h
      rw [hy'] at hb
      simp at hb
    · exact P.acyc v (hold v v h hvy)
  · ext v
    simp only [mem_ter, mem_erase]
    by_cases hv : v = x
    · subst hv; simp
    · rw [Function.update_of_ne hv]; tauto

/-- **Deleting** a terminal `y` with predecessor `u`, which becomes a terminal. -/
theorem restrict [DecidableEq V] {s : Finset V} {u y : V} {nxt : V → Option V}
    (P : IsPathCover E s nxt)
    (hy : y ∈ s) (hyt : nxt y = none) (hu : u ∈ s) (huy : nxt u = some y) :
    IsPathCover E (s.erase y) (Function.update nxt u none) ∧
      ter (s.erase y) (Function.update nxt u none) = insert u ((ter s nxt).erase y) := by
  have hne : ∀ v w, Function.update nxt u none v = some w → v ≠ u ∧ nxt v = some w :=
    fun v w h => by
      by_cases hv : v = u
      · subst hv; simp at h
      · rw [Function.update_of_ne hv] at h; exact ⟨hv, h⟩
  have hu_ne : u ≠ y := by rintro rfl; rw [hyt] at huy; simp at huy
  refine ⟨⟨fun v hv w h => ?_, fun a ha b hb w ha' hb' => ?_, fun v h => ?_⟩, ?_⟩
  · obtain ⟨hvu, h⟩ := hne v w h
    have := P.edge v (mem_of_mem_erase hv) w h
    refine ⟨mem_erase.2 ⟨?_, this.1⟩, this.2⟩
    rintro rfl
    exact hvu (P.inj v (mem_of_mem_erase hv) u hu _ h huy)
  · obtain ⟨-, ha'⟩ := hne a w ha'
    obtain ⟨-, hb'⟩ := hne b w hb'
    exact P.inj a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) w ha' hb'
  · refine P.acyc v (TransGen.mono (fun a b hab => ?_) v v h)
    obtain ⟨ha, hab⟩ := hab
    exact ⟨mem_of_mem_erase ha, (hne a b hab).2⟩
  · ext v
    simp only [mem_ter, mem_insert, mem_erase]
    by_cases hv : v = u
    · subst hv; simp [hu, hu_ne]
    · rw [Function.update_of_ne hv]
      constructor
      · rintro ⟨⟨hvy, hv⟩, h⟩; exact Or.inr ⟨hvy, hv, h⟩
      · rintro (rfl | ⟨hvy, hv, h⟩)
        · exact absurd rfl hv
        · exact ⟨⟨hvy, hv⟩, h⟩

/-- **The key step.** A path cover with more than `a` terminals improves to one with one terminal
fewer, all of them old terminals. -/
theorem exists_smaller {a : ℕ} (s : Finset V) (h : ∀ I ⊆ s, Indep E I → #I ≤ a)
    (nxt : V → Option V) (P : IsPathCover E s nxt) (hT : a < #(ter s nxt)) :
    ∃ nxt', IsPathCover E s nxt' ∧ ter s nxt' ⊆ ter s nxt ∧
      #(ter s nxt') + 1 = #(ter s nxt) := by
  classical
  induction s using Finset.strongInduction generalizing nxt with
  | H s ih =>
  set T := ter s nxt
  -- two terminals are joined by an edge
  obtain ⟨x, hxT, y, hyT, hxy, he⟩ : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ E x y := by
    by_contra hno
    push Not at hno
    have := h T (filter_subset _ _) fun u hu v hv huv => hno u hu v hv huv
    omega
  obtain ⟨hx, hxt⟩ := mem_ter.1 hxT
  obtain ⟨hy, hyt⟩ := mem_ter.1 hyT
  by_cases hpred : ∃ u ∈ s, nxt u = some y
  · obtain ⟨u, hu, huy⟩ := hpred
    obtain ⟨P', hT'⟩ := restrict P hy hyt hu huy
    have huT : u ∉ T := fun h' => by rw [(mem_ter.1 h').2] at huy; simp at huy
    have hu_ne : u ≠ y := fun h' => huT (h' ▸ hyT)
    have hcardT' : #(ter (s.erase y) (Function.update nxt u none)) = #T := by
      rw [hT', card_insert_of_notMem (fun h' => huT (mem_of_mem_erase h')),
        card_erase_of_mem hyT]
      have : 0 < #T := card_pos.2 ⟨y, hyT⟩
      omega
    obtain ⟨nxt'', P'', hsub, hcard⟩ := ih (s.erase y) (erase_ssubset hy)
      (fun I hI hInd => h I (hI.trans (erase_subset _ _)) hInd) _ P' (hcardT' ▸ hT)
    rw [hT'] at hsub
    rw [hcardT'] at hcard
    obtain ⟨Q, hQT, hQy⟩ := extend hy P''
    have hy_notin : y ∉ ter (s.erase y) nxt'' := fun h' => by simp [mem_ter] at h'
    have hQyt : Function.update nxt'' y none y = none := by simp
    by_cases huT'' : u ∈ ter (s.erase y) nxt''
    · -- attach `y` after `u`
      have hut := (mem_ter.1 huT'').2
      obtain ⟨R, hRT⟩ := append Q hu hy hu_ne (by rw [Function.update_of_ne hu_ne]; exact hut)
        hQyt hQy (P.edge u hu y huy).2
      refine ⟨_, R, ?_, ?_⟩
      · rw [hRT, hQT]
        intro v hv
        rcases mem_insert.1 (mem_of_mem_erase hv) with rfl | hv'
        · exact hyT
        · rcases mem_insert.1 (hsub hv') with rfl | hv''
          · exact absurd rfl (ne_of_mem_erase hv)
          · exact mem_of_mem_erase hv''
      · rw [hRT, hQT, card_erase_of_mem (mem_insert_of_mem huT''),
          card_insert_of_notMem hy_notin]
        omega
    · by_cases hxT'' : x ∈ ter (s.erase y) nxt''
      · -- attach `y` after `x`
        have hxt'' := (mem_ter.1 hxT'').2
        obtain ⟨R, hRT⟩ := append Q hx hy hxy
          (by rw [Function.update_of_ne hxy]; exact hxt'') hQyt hQy he
        refine ⟨_, R, ?_, ?_⟩
        · rw [hRT, hQT]
          intro v hv
          rcases mem_insert.1 (mem_of_mem_erase hv) with rfl | hv'
          · exact hyT
          · rcases mem_insert.1 (hsub hv') with rfl | hv''
            · exact absurd hv' huT''
            · exact mem_of_mem_erase hv''
        · rw [hRT, hQT, card_erase_of_mem (mem_insert_of_mem hxT''),
            card_insert_of_notMem hy_notin]
          omega
      · -- impossible: `T''` misses both `u` and `x`
        exfalso
        have hsub' : ter (s.erase y) nxt'' ⊆ ((insert u (T.erase y)).erase u).erase x :=
          fun v hv => mem_erase.2 ⟨fun h' => hxT'' (h' ▸ hv),
            mem_erase.2 ⟨fun h' => huT'' (h' ▸ hv), hsub hv⟩⟩
        have := card_le_card hsub'
        have hxu : x ≠ u := fun h' => huT (h' ▸ hxT)
        rw [card_erase_of_mem (mem_erase.2 ⟨hxu, mem_insert_of_mem (mem_erase.2 ⟨hxy, hxT⟩)⟩),
          card_erase_of_mem (mem_insert_self _ _),
          card_insert_of_notMem (fun h' => huT (mem_of_mem_erase h')),
          card_erase_of_mem hyT] at this
        have : 1 < #T := one_lt_card.2 ⟨x, hxT, y, hyT, hxy⟩
        omega
  · -- `y` has no predecessor: attach it after `x`
    push Not at hpred
    obtain ⟨R, hRT⟩ := append P hx hy hxy hxt hyt hpred he
    refine ⟨_, R, by rw [hRT]; exact erase_subset _ _, ?_⟩
    rw [hRT, card_erase_of_mem hxT]
    have : 0 < #T := card_pos.2 ⟨y, hyT⟩
    omega

/-- **Gallai–Milgram.** If every independent subset of `s` has at most `a` elements, then `s` is
covered by at most `a` vertex-disjoint directed paths. -/
theorem exists_cover {a : ℕ} (s : Finset V) (h : ∀ I ⊆ s, Indep E I → #I ≤ a) :
    ∃ nxt, IsPathCover E s nxt ∧ #(ter s nxt) ≤ a := by
  suffices ∀ n, ∀ nxt, IsPathCover E s nxt → #(ter s nxt) ≤ n →
      ∃ nxt', IsPathCover E s nxt' ∧ #(ter s nxt') ≤ a from
    this #s _ (isPathCover_none s) (card_le_card (filter_subset _ _))
  intro n
  induction n with
  | zero => intro nxt P hn; exact ⟨nxt, P, hn.trans (Nat.zero_le a)⟩
  | succ n ih =>
    intro nxt P hn
    by_cases ha : #(ter s nxt) ≤ a
    · exact ⟨nxt, P, ha⟩
    · obtain ⟨nxt', P', -, hcard⟩ := exists_smaller s h nxt P (by omega)
      exact ih nxt' P' (by omega)

/-- **Rédei.** In a tournament every finite set of players has a Hamiltonian path: a path cover
with at most one terminal. -/
theorem exists_hamiltonian_path (s : Finset V) (htour : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → E u v ∨ E v u) :
    ∃ nxt, IsPathCover E s nxt ∧ #(ter s nxt) ≤ 1 := by
  refine exists_cover s fun I hI hInd => ?_
  rw [card_le_one]
  intro u hu v hv
  by_contra huv
  rcases htour u (hI hu) v (hI hv) huv with h | h
  · exact hInd u hu v hv huv h
  · exact hInd v hv u hu (Ne.symm huv) h

end GallaiMilgram
