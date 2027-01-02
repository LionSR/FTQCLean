/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Blossom.Algorithm

/-!
# Termination and correctness of Algorithm 17.6 with blossoms

This file completes the analysis of Edmonds' algorithm on general graphs set up in
`FTQCLean.Binary.Matching.Blossom.Algorithm`: every run is finite, and a state in which no step
applies carries a maximum-weight matching, certified by the vertex and blossom weights. The book
omits this proof ("I omit the proof, but at this point, the matching ℳ produced by expanding all
blossoms is a maximum-weight matching").

## Main results

* `Blossom.measure_lt`, `Blossom.step_wellFounded`: **termination.** Every step decreases the
  lexicographic measure (number of unmatched vertices of positive weight, whether the root is
  admissible, number of vertices outside outer nodes, number of blossoms not inside outer nodes,
  whether the tree has a pending event). Augmenting removes an unmatched vertex of positive
  weight, growing and collapsing enlarge the outer part of the tree, expanding an inner blossom
  removes a blossom without shrinking the outer part, and a weight adjustment either brings the
  root to weight `0` or creates one of the events `Δ₁`–`Δ₄` (Subroutine 17.4, step 7).
* `Blossom.exists_lift`, `Blossom.lift_spec`: **augmenting through blossoms.** An alternating
  path of distinct surface nodes from the root, ending at an unmatched node or at a vertex of
  weight `0`, gives a matching of tight edges that fits every blossom, covers the root and
  uncovers only that vertex (Subroutine 17.1 in the collapsed graph, completed inside each
  blossom by `Blossom.exists_cover`, as in steps 5 and 6 of Subroutine 17.3); `lift_spec` states
  this for the explicit matching `Blossom.liftM` built from any covers of the path nodes.
* `Blossom.step_of_ev3`: **blossom detection** (Subroutine 17.5, case 3). A tight edge
  between two outer nodes closes, with the walks from the root, an odd cycle of tree nodes with
  a stem from the root: the data of the `shrink` step. The proof takes the first repeated node
  of the closed walk; it does not need the tree to be stored. `Blossom.shrink_of_walks` gives
  the step for the explicit cycle `Blossom.cycOf` cut out of any two simple walks.
* `Blossom.cycPath_spec`, `Blossom.step_of_ev4`: the even path `Blossom.cycPathIdx` through an
  inner blossom from its entry to its base (step 7 of Subroutine 17.3), hence the `expand`
  step.
* `Blossom.step_of_ev1`, `Blossom.step_of_ev2`: the events `Δ₁` and `Δ₂` lead to an
  augmentation or to growing the tree.
* `Blossom.unmatched_zero_of_terminal`, `Blossom.isMaxWeight_of_terminal`: **correctness.**
  When no step applies, every unmatched vertex has weight `0`; the matching is tight, fits every
  blossom, hence is full in every blossom (`Blossom.card_inside`), and the optimality
  certificate `Edmonds.isMaxWeight_of_slack` applies.
* `Blossom.algorithm_correct`: **Algorithm 17.6 on a general graph.** From `M = ∅`, no
  blossom, and the weights of step 1, every run is finite, a terminal state is reachable, and
  every reachable terminal state carries a maximum-weight matching, certified by feasible dual
  variables in complementary slackness whose blossoms are odd and laminar.
* `Blossom.Inv.laminar`, `Blossom.exists_laminar_certificate`: the collapsed blossoms form a
  laminar family; hence strong duality holds with a laminar family of odd sets, which
  `FTQCLean.Binary.Matching.Blossom.Duality` leaves out.

## Modelling choices

The tree is not stored; outer and inner nodes carry alternating walks from the root
(`Blossom.Walk`). The `augment` step accepts any tight matching fitting every blossom that covers
the root and uncovers only vertices of weight `0`; `Blossom.exists_lift` shows that the book's
augmentation is such a matching. Blossoms are not expanded at the end (step 7): the matching is
always a matching of the original graph, and the blossom weights are part of the certificate.
The initial weights are taken over `ℚ`, without the ceiling of step 1.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (Subroutines 17.1–17.5, Algorithm 17.6).
-/

namespace Edmonds

namespace Blossom

open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ}

/-! ### The measure -/

section Measure

variable [Fintype V] {σ : State V}

/-- The unmatched vertices of positive weight. -/
def unmatchedPos (σ : State V) : Finset V := univ.filter fun v => v ∉ cover σ.M ∧ 0 < σ.x v

variable (E w) in
/-- `0` if the root is admissible, `1` otherwise. -/
noncomputable def rootFlag (σ : State V) : ℕ := by
  classical exact if Valid σ then 0 else 1

/-- The number of vertices outside outer nodes. -/
def outN (σ : State V) : ℕ := (univ \ σ.Overt).card

/-- The number of blossoms not inside the outer part of the tree. -/
noncomputable def blN (σ : State V) : ℕ := by
  classical exact (σ.Ω.filter fun B => ¬ B ⊆ σ.Overt).card

variable (E w) in
/-- `0` if one of the events `Δ₁`–`Δ₄` is pending, `1` otherwise. -/
noncomputable def evFlag (σ : State V) : ℕ := by
  classical exact if Ev1 σ ∨ Ev2 E w σ ∨ Ev3 E w σ ∨ Ev4 σ then 0 else 1

variable (E w) in
/-- The termination measure, compared lexicographically. -/
noncomputable def measure (σ : State V) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((unmatchedPos σ).card, rootFlag σ, outN σ, blN σ, evFlag E w σ)

/-- The lexicographic order on five natural numbers. -/
def Lex5 : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))

theorem lex5_wellFounded : WellFounded Lex5 :=
  wellFounded_lt.prod_lex (wellFounded_lt.prod_lex (wellFounded_lt.prod_lex
    (wellFounded_lt.prod_lex wellFounded_lt)))

theorem mem_unmatchedPos {σ : State V} {v : V} :
    v ∈ unmatchedPos σ ↔ v ∉ cover σ.M ∧ 0 < σ.x v := by
  simp [unmatchedPos]

omit [Fintype V] in
theorem rootFlag_of_valid {σ : State V} (h : Valid σ) : rootFlag σ = 0 := by
  simp [rootFlag, h]

omit [Fintype V] in
theorem rootFlag_of_not_valid {σ : State V} (h : ¬ Valid σ) : rootFlag σ = 1 := by
  simp [rootFlag, h]

theorem outN_lt {σ τ : State V} (hsub : σ.Overt ⊆ τ.Overt) {v : V} (hv : v ∈ τ.Overt)
    (hv' : v ∉ σ.Overt) : outN τ < outN σ :=
  card_lt_card ⟨sdiff_subset_sdiff subset_rfl hsub, fun h => by
    have := h (mem_sdiff.mpr ⟨mem_univ v, hv'⟩)
    exact (mem_sdiff.mp this).2 hv⟩

theorem outN_le {σ τ : State V} (hsub : σ.Overt ⊆ τ.Overt) : outN τ ≤ outN σ :=
  card_le_card (sdiff_subset_sdiff subset_rfl hsub)

omit [Fintype V] in
theorem Overt_mono {σ τ : State V} (h : σ.O ⊆ τ.O) : σ.Overt ⊆ τ.Overt := fun v hv => by
  obtain ⟨X, hX, hvX⟩ := State.mem_Overt.mp hv
  exact State.mem_Overt.mpr ⟨X, h hX, hvX⟩

omit [Fintype V] in
/-- After an adjustment that keeps the root admissible, one of the events is pending. -/
theorem event_adjusted (hinv : Inv E w σ) (hv : Valid σ)
    (hr : 0 < (adjusted E w σ).x σ.r) :
    Ev1 (adjusted E w σ) ∨ Ev2 E w (adjusted E w σ) ∨ Ev3 E w (adjusted E w σ) ∨
      Ev4 (adjusted E w σ) := by
  classical
  have hmem := delta_mem (E := E) (w := w) hv
  simp only [cands, mem_union, mem_image, mem_filter] at hmem
  rcases hmem with ((⟨v, hvO, hvx⟩ | ⟨e, ⟨he, h2⟩, hs⟩) | ⟨e, ⟨he, h3⟩, hs⟩) | ⟨B, ⟨hBI, hB⟩, hz⟩
  · left
    have hx0 : (adjusted E w σ).x v = 0 := by
      change σ.x v + dx E w σ v = 0
      simp only [dx, hvO, ↓reduceIte]; linarith
    have hr' : (adjusted E w σ).r = σ.r := rfl
    exact ⟨v, hvO, fun h => by rw [h, hr'] at hx0; linarith, hx0⟩
  · right; left
    obtain ⟨a, b, rfl, ha, hbO, hbI⟩ := h2
    obtain ⟨X, hX, haX⟩ := hinv.S_cover a
    obtain ⟨Y, hY, hbY⟩ := hinv.S_cover b
    have hXY : X ≠ Y := fun h => hbO ((hinv.mem_Overt_iff hY hbY).mpr
      (h ▸ (hinv.mem_Overt_iff hX haX).mp ha))
    refine ⟨a, b, he, ha, hbO, hbI, ?_⟩
    unfold Tight
    rw [load_adjusted_diff hinv hX hY hXY haX hbY]
    simp only [dx, ha, hbO, hbI, ↓reduceIte]
    unfold slack at hs; linarith
  · right; right; left
    obtain ⟨a, b, rfl, ha, hb, hab⟩ := h3
    obtain ⟨X, hX, haX⟩ := hinv.S_cover a
    obtain ⟨Y, hY, hbY⟩ := hinv.S_cover b
    have hXY : X ≠ Y := fun h => hab X hX haX (h ▸ hbY)
    refine ⟨a, b, he, ha, hb, hab, ?_⟩
    unfold Tight
    rw [load_adjusted_diff hinv hX hY hXY haX hbY]
    simp only [dx, ha, hb, ↓reduceIte]
    unfold slack at hs; linarith
  · right; right; right
    refine ⟨B, hBI, hB, ?_⟩
    change σ.z B + dz E w σ B = 0
    have hBO : B ∉ σ.O := fun h => hinv.OI B h hBI
    simp only [dz, hBO, hBI, ↓reduceIte]; linarith

/-- **Each step decreases the measure.** -/
theorem measure_lt {σ τ : State V} (hinv : Inv E w σ) (h : Step E w σ τ) :
    Lex5 (measure E w τ) (measure E w σ) := by
  classical
  have hroot : ∀ {σ : State V}, Inv E w σ → Valid σ → σ.r ∈ unmatchedPos σ := by
    intro σ hinv hv
    obtain ⟨X, hX, -⟩ := State.mem_Overt.mp hv.1
    exact mem_unmatchedPos.mpr ⟨hinv.root ⟨X, hX⟩, hv.2⟩
  cases h with
  | augment hv M' hm ht hf hc =>
    refine Prod.Lex.left _ _ (card_lt_card ⟨fun v hv' => ?_, fun hsub => ?_⟩)
    · obtain ⟨h1, h2⟩ := mem_unmatchedPos.mp hv'
      refine mem_unmatchedPos.mpr ⟨fun h => ?_, h2⟩
      rcases hc v (Or.inl h) with h' | h'
      · exact h1 h'
      · exact absurd h' h2.ne'
    · obtain ⟨h1, h2⟩ := mem_unmatchedPos.mp (hsub (hroot hinv hv))
      rcases hc σ.r (Or.inr rfl) with h' | h'
      · exact h1 h'
      · exact absurd h' h2.ne'
  | grow hv hX hY hYO hYI ha hb hab ht hZ hc hd hYZ hcd =>
    rename_i X Y Z a b c d
    have hZO : Z ∉ σ.O := fun h' =>
      hYI ((hinv.medge hcd hZ hY (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hd hc
        (Ne.symm hYZ)).1 h')
    have hsub : σ.Overt ⊆ (State.Overt { σ with O := insert Z σ.O, I := insert Y σ.I }) :=
      Overt_mono (subset_insert _ _)
    have h3 := outN_lt hsub (State.mem_Overt.mpr ⟨Z, mem_insert_self _ _, hd⟩)
      (fun h' => hZO ((hinv.mem_Overt_iff hZ hd).mp h'))
    have hv' : Valid ({ σ with O := insert Z σ.O, I := insert Y σ.I } : State V) :=
      ⟨hsub hv.1, hv.2⟩
    have h2 := rootFlag_of_valid hv'
    have h2' := rootFlag_of_valid hv
    simp only [measure, Lex5, Prod.lex_def]
    right
    exact ⟨rfl, Or.inr ⟨h2.trans h2'.symm, Or.inl h3⟩⟩
  | shrink hv c hodd h3 hC hC0 hinj ha hb he ht halt p A hp hA hAs =>
    have hd : ShrinkData E w σ c := ⟨hodd, h3, hC, hC0, hinj, ha, hb, he, ht, halt⟩
    have hn := hd.n_pos
    have hsub : σ.Overt ⊆ (shrunk σ c).Overt := by
      intro v hv'
      obtain ⟨X, hX, hvX⟩ := State.mem_Overt.mp hv'
      by_cases hXN : X ∈ cycNodes c
      · obtain ⟨i, hi, rfl⟩ := mem_cycNodes.mp hXN
        exact State.mem_Overt.mpr ⟨_, mem_insert_self _ _, hd.C_sub hi hvX⟩
      · exact State.mem_Overt.mpr ⟨X, mem_insert_of_mem (mem_sdiff.mpr ⟨hX, hXN⟩), hvX⟩
    -- an inner node on the cycle
    obtain ⟨k, hk, hkI⟩ : ∃ k < c.n, c.C k ∈ σ.I := by
      have h1 : 1 < c.n := by omega
      have h2 : nxt c.n 1 < c.n := nxt_lt hn
      have hM := (halt 1 h1).mpr odd_one
      have hne : c.C 1 ≠ c.C (nxt c.n 1) := fun h' => by
        have := hinj 1 h1 _ h2 h'
        exact nxt_ne_self (by omega) h1 this.symm
      have hm := hinv.medge hM (hd.C_S hinv h1) (hd.C_S hinv h2) (Sym2.mem_mk_left _ _)
        (Sym2.mem_mk_right _ _) (ha 1 h1) (hb 1 h1) hne
      rcases hC 1 h1 with h' | h'
      · exact ⟨_, h2, hm.1 h'⟩
      · exact ⟨1, h1, h'⟩
    have hy := ha k hk
    have h3' := outN_lt hsub (State.mem_Overt.mpr ⟨_, mem_insert_self _ _, hd.C_sub hk hy⟩)
      (fun h' => hinv.OI _ ((hinv.mem_Overt_iff (hd.C_S hinv hk) hy).mp h') hkI)
    have h2 := rootFlag_of_valid (show Valid (shrunk σ c) from ⟨hsub hv.1, hv.2⟩)
    have h2' := rootFlag_of_valid hv
    simp only [measure, Lex5, Prod.lex_def]
    right
    exact ⟨rfl, Or.inr ⟨h2.trans h2'.symm, Or.inl h3'⟩⟩
  | expand hv hB hBI hz q W hq hWB hWs m π ps pt hπ hπinj hπ0 hps hpt hpe hptt hpalt hend =>
    rename_i B
    have hsub : σ.Overt ⊆ (expanded σ B m π).Overt := Overt_mono (subset_union_left)
    have h3 := outN_le hsub
    have hBS := hinv.I_sub hBI
    have h4 : blN (expanded σ B m π) < blN σ := by
      unfold blN
      have hBmem : B ∈ σ.Ω.filter fun B => ¬ B ⊆ σ.Overt := by
        refine mem_filter.mpr ⟨hB, fun hs => ?_⟩
        obtain ⟨y, hy⟩ := hinv.wf.node_nonempty (Or.inl hB)
        exact hinv.OI B ((hinv.mem_Overt_iff hBS hy).mp (hs hy)) hBI
      refine lt_of_le_of_lt (card_le_card fun B' hB' => ?_) (card_erase_lt_of_mem hBmem)
      obtain ⟨h1, h2⟩ := mem_filter.mp hB'
      exact mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_filter.mpr ⟨(mem_erase.mp h1).2,
        fun hs => h2 (hs.trans hsub)⟩⟩
    have h2 := rootFlag_of_valid (show Valid (expanded σ B m π) from ⟨hsub hv.1, hv.2⟩)
    have h2' := rootFlag_of_valid hv
    simp only [measure, Lex5, Prod.lex_def]
    right
    refine ⟨rfl, Or.inr ⟨h2.trans h2'.symm, ?_⟩⟩
    rcases lt_or_eq_of_le h3 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, Or.inl h4⟩
  | adjust hv h1 h2 h3 h4 =>
    have hΔ := delta_nonneg hinv hv
    have hU : unmatchedPos (adjusted E w σ) ⊆ unmatchedPos σ := by
      intro v hv'
      obtain ⟨hc, hx⟩ := mem_unmatchedPos.mp hv'
      refine mem_unmatchedPos.mpr ⟨hc, ?_⟩
      change 0 < σ.x v + dx E w σ v at hx
      unfold dx at hx
      split_ifs at hx with ha hb
      · linarith
      · obtain ⟨Y, hY, hvY⟩ := State.mem_Ivert.mp hb
        exact absurd (hinv.inner_cover Y hY hvY) hc
      · linarith
    by_cases hr : 0 < (adjusted E w σ).x σ.r
    · have hv' : Valid (adjusted E w σ) := ⟨hv.1, hr⟩
      have he1 : evFlag E w σ = 1 := by
        have : ¬ (Ev1 σ ∨ Ev2 E w σ ∨ Ev3 E w σ ∨ Ev4 σ) := by tauto
        simp only [evFlag, this, ↓reduceIte]
      have he0 : evFlag E w (adjusted E w σ) = 0 := by
        simp only [evFlag, event_adjusted hinv hv hr, ↓reduceIte]
      have hc := card_le_card hU
      have h2 := rootFlag_of_valid hv'
      have h2' := rootFlag_of_valid hv
      have hO : outN (adjusted E w σ) = outN σ := rfl
      have hb : blN (adjusted E w σ) = blN σ := rfl
      simp only [measure, Lex5, Prod.lex_def]
      omega
    · have hlt : (unmatchedPos (adjusted E w σ)).card < (unmatchedPos σ).card := by
        refine card_lt_card ⟨hU, fun hs => hr ?_⟩
        exact (mem_unmatchedPos.mp (hs (hroot hinv hv) |> fun h => by
          have := hroot hinv hv
          exact (show σ.r ∈ unmatchedPos (adjusted E w σ) from h))).2
      exact Prod.Lex.left _ _ hlt
  | reroot hv r' hr' hx X hX hrX =>
    have h2 := rootFlag_of_valid (show Valid ({ σ with r := r', O := {X}, I := ∅ } : State V)
      from ⟨State.mem_Overt.mpr ⟨X, mem_singleton_self _, hrX⟩, hx⟩)
    have h2' := rootFlag_of_not_valid hv
    simp only [measure, Lex5, Prod.lex_def]
    right
    exact ⟨rfl, Or.inl (by rw [h2, h2']; exact Nat.zero_lt_one)⟩

omit [Fintype V] in
/-- **Termination.** No infinite sequence of steps starts from a state satisfying the
invariants. -/
theorem step_wellFounded [Finite V] :
    WellFounded (fun τ σ : State V => Inv E w σ ∧ Step E w σ τ) :=
  have := Fintype.ofFinite V
  Subrelation.wf (fun h => measure_lt h.1 h.2) (InvImage.wf (measure E w) lex5_wellFounded)

end Measure

/-! ### Augmenting through blossoms -/

section Lift

variable {σ : State V}

variable (E w) in
/-- An alternating path of distinct surface nodes from the root (Definition 17.5 in the
collapsed graph): edge `t` joins `node t` to `node (t + 1)`, is tight, and is matched exactly
when `t` is odd. -/
structure APath (σ : State V) (k : ℕ) where
  /-- The nodes. -/
  node : ℕ → Finset V
  /-- The end of edge `t` in `node t`. -/
  src : ℕ → V
  /-- The end of edge `t` in `node (t + 1)`. -/
  tgt : ℕ → V
  root : σ.r ∈ node 0
  mem_S : ∀ t ≤ k, node t ∈ σ.S
  inj : ∀ t ≤ k, ∀ t' ≤ k, node t = node t' → t = t'
  src_mem : ∀ t < k, src t ∈ node t
  tgt_mem : ∀ t < k, tgt t ∈ node (t + 1)
  edge_mem : ∀ t < k, s(src t, tgt t) ∈ E
  tight : ∀ t < k, Tight w σ s(src t, tgt t)
  alt : ∀ t < k, (s(src t, tgt t) ∈ σ.M ↔ Odd t)

/-- The vertex of path node `t` left to the path edges after augmenting along a path of length
`k`: the end of the incoming edge at odd `t`, the start of the outgoing edge at even `t < k`, and
the free vertex `y` at the end of a path of even length. -/
def liftVertex (src tgt : ℕ → V) (k : ℕ) (y : V) (t : ℕ) : V :=
  if Odd t then tgt (t - 1) else if t < k then src t else y

/-- The matching after augmenting along the path `node 0, …, node k` with edges
`s(src t, tgt t)`: the old matched edges away from the path, the path edges at even positions,
and the matchings `N t` rebuilt inside the path nodes. -/
noncomputable def liftM (M : Finset (Sym2 V)) (node : ℕ → Finset V) (src tgt : ℕ → V) (k : ℕ)
    (N : ℕ → Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical exact M.filter (fun e => ∀ v ∈ e, ¬ ∃ t ≤ k, v ∈ node t) ∪
    ((range k).filter Even).image (fun t => s(src t, tgt t)) ∪ (range (k + 1)).biUnion N

private theorem lift_onPathM (hinv : Inv E w σ) (hroot : σ.r ∉ cover σ.M) {k : ℕ}
    (P : APath E w σ k)
    (hend : Odd k → ∀ e ∈ σ.M, ∀ u ∈ e, u ∈ P.node k → e.toFinset ⊆ P.node k) :
    ∀ e ∈ σ.M, ∀ u ∈ e, ∀ v ∈ e, (∃ t ≤ k, u ∈ P.node t) → ∃ t ≤ k, v ∈ P.node t := by
  intro e he u hu v hve hpu
  obtain ⟨t, ht, hut⟩ := hpu
  by_cases hout : e.toFinset ⊆ P.node t
  · exact ⟨t, ht, hout (Sym2.mem_toFinset.mpr hve)⟩
  have onPath : ∀ {t'}, t' < k → Odd t' → (t' = t ∨ t' + 1 = t) → ∃ t ≤ k, v ∈ P.node t := by
    intro t' ht' ho ht't
    have hM := (P.alt t' ht').mpr ho
    have hne : P.node t' ≠ P.node (t' + 1) := fun h => by
      have := P.inj _ (by omega) _ (by omega) h; omega
    rcases ht't with rfl | rfl
    · have := hinv.ext_unique (P.mem_S t' (by omega)) he hM hu hut hout
        (Sym2.mem_mk_left _ _) (P.src_mem t' ht') (fun hs => hne (hinv.node_eq
          (P.mem_S _ (by omega)) (P.mem_S _ (by omega))
          (hs (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))) (P.tgt_mem t' ht')))
      subst this
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨t', by omega, P.src_mem t' ht'⟩
      · exact ⟨t' + 1, by omega, P.tgt_mem t' ht'⟩
    · have := hinv.ext_unique (P.mem_S (t' + 1) (by omega)) he hM hu hut hout
        (Sym2.mem_mk_right _ _) (P.tgt_mem t' ht') (fun hs => hne (hinv.node_eq
          (P.mem_S _ (by omega)) (P.mem_S _ (by omega)) (P.src_mem t' ht')
          (hs (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))))
      subst this
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨t', by omega, P.src_mem t' ht'⟩
      · exact ⟨t' + 1, by omega, P.tgt_mem t' ht'⟩
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · exact (hout (hinv.no_ext_of_exposed (P.mem_S 0 ht) P.root hroot he hu hut)).elim
  · rcases Nat.even_or_odd t with hev | hodd
    · exact onPath (t' := t - 1) (by omega)
        (by rcases hev with ⟨a, ha⟩; exact ⟨a - 1, by omega⟩) (Or.inr (by omega))
    · by_cases htk : t < k
      · exact onPath htk hodd (Or.inl rfl)
      · have htk' : t = k := by omega
        subst htk'
        exact (hout (hend hodd e he u hu hut)).elim

private theorem lift_fits (hinv : Inv E w σ) {k : ℕ} (P : APath E w σ k) {y : V}
    (N : ℕ → Finset (Sym2 V))
    (hN : ∀ t (_ : t ≤ k), Covers E (Tight w σ) σ.Ω σ.cyc (P.node t)
      (liftVertex P.src P.tgt k y t) (N t)) :
    ∀ B ∈ σ.Ω, Fits (liftM σ.M P.node P.src P.tgt k N) B (σ.cyc B) := by
  classical
  have nodeIdx : ∀ {t t'}, t ≤ k → t' ≤ k → ∀ {v}, v ∈ P.node t → v ∈ P.node t' → t = t' :=
    fun ht ht' _ h1 h2 => P.inj _ ht _ ht' (hinv.node_eq (P.mem_S _ ht) (P.mem_S _ ht') h1 h2)
  let PV : V → Prop := fun v => ∃ t ≤ k, v ∈ P.node t
  have memM' : ∀ {e}, e ∈ liftM σ.M P.node P.src P.tgt k N ↔ (e ∈ σ.M ∧ ∀ v ∈ e, ¬ PV v) ∨
      (∃ t < k, Even t ∧ e = s(P.src t, P.tgt t)) ∨ ∃ t, ∃ _ : t ≤ k, e ∈ N t := by
    intro e
    simp only [liftM, PV, mem_union, mem_filter, mem_image, mem_range, mem_biUnion]
    constructor
    · rintro ((h | ⟨t, ⟨ht, he⟩, rfl⟩) | ⟨t, ht, he⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨t, ht, he, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, by omega, he⟩)
    · rintro (h | ⟨t, ht, he, rfl⟩ | ⟨t, ht, he⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨t, ⟨ht, he⟩, rfl⟩)
      · exact Or.inr ⟨t, by omega, he⟩
  have inN : ∀ t (ht : t ≤ k) {e v}, e ∈ N t → v ∈ e → v ∈ P.node t := fun t ht e v he hv => by
    have : v ∈ cover (N t) := mem_cover.mpr ⟨e, he, hv⟩
    rw [(hN t ht).cover, mem_erase] at this
    exact this.2
  intro B hB
  obtain ⟨X, hX, hBX⟩ := hinv.inS B hB
  by_cases hXP : ∃ t ≤ k, P.node t = X
  · obtain ⟨t, ht, rfl⟩ := hXP
    obtain ⟨j, hj⟩ := (hN t ht).fits B hB hBX
    refine ⟨j, fitsAt_congr hinv.wf hB (fun e heB => ⟨fun he => memM'.mpr (Or.inr (Or.inr
      ⟨t, ht, he⟩)), fun he => ?_⟩) hj⟩
    obtain ⟨u, hu⟩ := Sym2.toFinset_nonempty e
    have huB := heB hu
    rw [Sym2.mem_toFinset] at hu
    rcases memM'.mp he with ⟨-, hpe⟩ | ⟨t', ht', -, rfl⟩ | ⟨t', ht', he⟩
    · exact absurd ⟨t, ht, hBX huB⟩ (hpe u hu)
    · exfalso
      have h1 := nodeIdx (by omega) ht (P.src_mem t' ht') (hBX (heB (by simp)))
      have h2 := nodeIdx (by omega) ht (P.tgt_mem t' ht') (hBX (heB (by simp)))
      omega
    · have := nodeIdx ht' ht (inN t' ht' he hu) (hBX huB)
      subst this
      exact he
  · push Not at hXP
    obtain ⟨j, hj⟩ := hinv.fits B hB
    refine ⟨j, fitsAt_congr hinv.wf hB (fun e heB => ⟨fun he => memM'.mpr (Or.inl ⟨he,
      fun u hu hpu => ?_⟩), fun he => ?_⟩) hj⟩
    · obtain ⟨t, ht, hut⟩ := hpu
      exact hXP t ht (hinv.node_eq (P.mem_S t ht) hX hut (hBX (heB (Sym2.mem_toFinset.mpr hu))))
    · obtain ⟨u, hu⟩ := Sym2.toFinset_nonempty e
      have huX := hBX (heB hu)
      rw [Sym2.mem_toFinset] at hu
      rcases memM'.mp he with ⟨he, -⟩ | he'
      · exact he
      · exfalso
        have : PV u := by
          rcases he' with ⟨t, ht, -, rfl⟩ | ⟨t, ht, he⟩
          · rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact ⟨t, by omega, P.src_mem t ht⟩
            · exact ⟨t + 1, by omega, P.tgt_mem t ht⟩
          · exact ⟨t, ht, inN t ht he hu⟩
        obtain ⟨t, ht, hut⟩ := this
        exact hXP t ht (hinv.node_eq (P.mem_S t ht) hX hut huX)

/-- **Augmenting along a path of the collapsed graph, with the construction.** Reverse the path
(Subroutine 17.1) and rebuild the matching inside each node `node t` on it around the vertex
`liftVertex` left to the path, by any matching `N t` covering it. The path ends either at a node
not matched to the outside (odd length) or at a vertex `y` of weight `0` (even length). The
result covers the root and every matched vertex except possibly `y`; the old matched edges meeting
the path lie on it. -/
theorem lift_spec (hinv : Inv E w σ) (hroot : σ.r ∉ cover σ.M) {k : ℕ} (P : APath E w σ k)
    {y : V} (hy : Even k → y ∈ P.node k ∧ σ.x y = 0)
    (hend : Odd k → ∀ e ∈ σ.M, ∀ u ∈ e, u ∈ P.node k → e.toFinset ⊆ P.node k)
    (N : ℕ → Finset (Sym2 V))
    (hN : ∀ t (_ : t ≤ k), Covers E (Tight w σ) σ.Ω σ.cyc (P.node t)
      (liftVertex P.src P.tgt k y t) (N t)) :
    IsMatching E (liftM σ.M P.node P.src P.tgt k N) ∧
      (∀ e ∈ liftM σ.M P.node P.src P.tgt k N, Tight w σ e) ∧
      (∀ B ∈ σ.Ω, Fits (liftM σ.M P.node P.src P.tgt k N) B (σ.cyc B)) ∧
      (∀ v, v ∈ cover σ.M ∨ v = σ.r → v ∈ cover (liftM σ.M P.node P.src P.tgt k N) ∨
        σ.x v = 0) ∧
      (∀ e ∈ σ.M, ∀ u ∈ e, ∀ v ∈ e, (∃ t ≤ k, u ∈ P.node t) → ∃ t ≤ k, v ∈ P.node t) := by
  classical
  have nodeIdx : ∀ {t t'}, t ≤ k → t' ≤ k → ∀ {v}, v ∈ P.node t → v ∈ P.node t' → t = t' :=
    fun ht ht' _ h1 h2 => P.inj _ ht _ ht' (hinv.node_eq (P.mem_S _ ht) (P.mem_S _ ht') h1 h2)
  set sv : ℕ → V := liftVertex P.src P.tgt k y
  let PV : V → Prop := fun v => ∃ t ≤ k, v ∈ P.node t
  let M0 := σ.M.filter fun e => ∀ v ∈ e, ¬ PV v
  let Pe := ((range k).filter Even).image fun t => s(P.src t, P.tgt t)
  let NN := (range (k + 1)).biUnion N
  have memM' : ∀ {e}, e ∈ M0 ∪ Pe ∪ NN ↔ (e ∈ σ.M ∧ ∀ v ∈ e, ¬ PV v) ∨
      (∃ t < k, Even t ∧ e = s(P.src t, P.tgt t)) ∨ ∃ t, ∃ _ : t ≤ k, e ∈ N t := by
    intro e
    simp only [M0, Pe, NN, mem_union, mem_filter, mem_image, mem_range, mem_biUnion]
    constructor
    · rintro ((h | ⟨t, ⟨ht, he⟩, rfl⟩) | ⟨t, ht, he⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨t, ht, he, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, by omega, he⟩)
    · rintro (h | ⟨t, ht, he, rfl⟩ | ⟨t, ht, he⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨t, ⟨ht, he⟩, rfl⟩)
      · exact Or.inr ⟨t, by omega, he⟩
  have inN : ∀ t (ht : t ≤ k) {e v}, e ∈ N t → v ∈ e → v ∈ P.node t ∧ v ≠ sv t := by
    intro t ht e v he hv
    have : v ∈ cover (N t) := mem_cover.mpr ⟨e, he, hv⟩
    rw [(hN t ht).cover, mem_erase] at this
    exact ⟨this.2, this.1⟩
  have sv_even : ∀ {t}, t < k → Even t → sv t = P.src t := fun ht he => by
    simp [sv, liftVertex, Nat.not_odd_iff_even.mpr he, ht]
  have sv_succ : ∀ {t}, Even t → sv (t + 1) = P.tgt t := fun he => by
    simp [sv, liftVertex, he.add_one]
  have onPathM := lift_onPathM hinv hroot P hend
  have hfits := lift_fits hinv P N hN
  change IsMatching E (M0 ∪ Pe ∪ NN) ∧ (∀ e ∈ M0 ∪ Pe ∪ NN, Tight w σ e) ∧
    (∀ B ∈ σ.Ω, Fits (M0 ∪ Pe ∪ NN) B (σ.cyc B)) ∧
    (∀ v, v ∈ cover σ.M ∨ v = σ.r → v ∈ cover (M0 ∪ Pe ∪ NN) ∨ σ.x v = 0) ∧
    (∀ e ∈ σ.M, ∀ u ∈ e, ∀ v ∈ e, PV u → PV v)
  refine ⟨⟨fun e he => ?_, fun e he f hf v hve hvf => ?_⟩, fun e he => ?_,
    hfits, fun v hv => ?_, onPathM⟩
  · rcases memM'.mp he with ⟨he, -⟩ | ⟨t, ht, -, rfl⟩ | ⟨t, ht, he⟩
    · exact hinv.matching.subset he
    · exact P.edge_mem t ht
    · exact (hN t ht).matching.subset he
  · -- a matching
    have pe_N : ∀ t, t < k → Even t → ∀ t' (ht' : t' ≤ k) {f v}, f ∈ N t' →
        v ∈ s(P.src t, P.tgt t) → v ∈ f → False := by
      intro t ht hev t' ht' f v hf hv hvf
      obtain ⟨hvt', hvs⟩ := inN t' ht' hf hvf
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · have := nodeIdx (by omega) ht' (P.src_mem t ht) hvt'
        subst this
        exact hvs (sv_even ht hev).symm
      · have := nodeIdx (by omega) ht' (P.tgt_mem t ht) hvt'
        subst this
        exact hvs (sv_succ hev).symm
    have pv_of : ∀ {e v}, (∃ t < k, Even t ∧ e = s(P.src t, P.tgt t)) ∨
        (∃ t, ∃ _ : t ≤ k, e ∈ N t) → v ∈ e → PV v := by
      rintro e v (⟨t, ht, -, rfl⟩ | ⟨t, ht, he⟩) hv
      · rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨t, by omega, P.src_mem t ht⟩
        · exact ⟨t + 1, by omega, P.tgt_mem t ht⟩
      · exact ⟨t, ht, (inN t ht he hv).1⟩
    rcases memM'.mp he with ⟨he, hpe⟩ | he' <;> rcases memM'.mp hf with ⟨hf, hpf⟩ | hf'
    · exact hinv.matching.disjoint e he f hf v hve hvf
    · exact absurd (pv_of hf' hvf) (hpe v hve)
    · exact absurd (pv_of he' hve) (hpf v hvf)
    rcases he' with ⟨t, ht, hev, rfl⟩ | ⟨t, ht, he⟩ <;>
      rcases hf' with ⟨t', ht', hev', rfl⟩ | ⟨t', ht', hf⟩
    · have key : ∀ {i j}, (i = t ∨ i = t + 1) → (j = t' ∨ j = t' + 1) → i = j → t = t' := by
        rintro i j (rfl | rfl) (rfl | rfl) h
        · exact h
        · exfalso; rcases hev with ⟨a, ha⟩; rcases hev' with ⟨b, hb⟩; omega
        · exfalso; rcases hev with ⟨a, ha⟩; rcases hev' with ⟨b, hb⟩; omega
        · omega
      have hv1 : ∃ i, (i = t ∨ i = t + 1) ∧ i ≤ k ∧ v ∈ P.node i := by
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨t, Or.inl rfl, by omega, P.src_mem t ht⟩
        · exact ⟨t + 1, Or.inr rfl, by omega, P.tgt_mem t ht⟩
      have hv2 : ∃ j, (j = t' ∨ j = t' + 1) ∧ j ≤ k ∧ v ∈ P.node j := by
        rcases Sym2.mem_iff.mp hvf with rfl | rfl
        · exact ⟨t', Or.inl rfl, by omega, P.src_mem t' ht'⟩
        · exact ⟨t' + 1, Or.inr rfl, by omega, P.tgt_mem t' ht'⟩
      obtain ⟨i, hi, hik, hvi⟩ := hv1
      obtain ⟨j, hj, hjk, hvj⟩ := hv2
      rw [key hi hj (nodeIdx hik hjk hvi hvj)]
    · exact (pe_N t ht hev t' ht' hf hve hvf).elim
    · exact (pe_N t' ht' hev' t ht he hvf hve).elim
    · have := nodeIdx ht ht' (inN t ht he hve).1 (inN t' ht' hf hvf).1
      subst this
      exact (hN t ht).matching.disjoint e he f hf v hve hvf
  · rcases memM'.mp he with ⟨he, -⟩ | ⟨t, ht, -, rfl⟩ | ⟨t, ht, he⟩
    · exact hinv.tight e he
    · exact P.tight t ht
    · exact (hN t ht).tight e he
  · -- coverage
    by_cases hPV : PV v
    · obtain ⟨t, ht, hvt⟩ := hPV
      by_cases hvs : v = sv t
      · by_cases ho : Odd t
        · left
          have h1 : 1 ≤ t := by rcases ho with ⟨a, ha⟩; omega
          refine mem_cover.mpr ⟨s(P.src (t - 1), P.tgt (t - 1)), memM'.mpr (Or.inr (Or.inl
            ⟨t - 1, by omega, by rcases ho with ⟨a, ha⟩; exact ⟨a, by omega⟩, rfl⟩)), ?_⟩
          rw [hvs]; simp [sv, liftVertex, ho]
        · by_cases hk : t < k
          · left
            refine mem_cover.mpr ⟨s(P.src t, P.tgt t), memM'.mpr (Or.inr (Or.inl
              ⟨t, hk, Nat.not_odd_iff_even.mp ho, rfl⟩)), ?_⟩
            rw [hvs, sv_even hk (Nat.not_odd_iff_even.mp ho)]; exact Sym2.mem_mk_left _ _
          · right
            have htk : t = k := by omega
            subst htk
            have : v = y := by simp only [sv, liftVertex, ho, hk, ↓reduceIte] at hvs; exact hvs
            rw [this]; exact (hy (Nat.not_odd_iff_even.mp ho)).2
      · left
        have : v ∈ cover (N t) := by rw [(hN t ht).cover]; exact mem_erase.mpr ⟨hvs, hvt⟩
        obtain ⟨e, he, hve⟩ := mem_cover.mp this
        exact mem_cover.mpr ⟨e, memM'.mpr (Or.inr (Or.inr ⟨t, ht, he⟩)), hve⟩
    · left
      have hvM : v ∈ cover σ.M := by
        rcases hv with hv | rfl
        · exact hv
        · exact absurd ⟨0, Nat.zero_le _, P.root⟩ hPV
      obtain ⟨e, he, hve⟩ := mem_cover.mp hvM
      exact mem_cover.mpr ⟨e, memM'.mpr (Or.inl ⟨he, fun u hu hpu =>
        hPV (onPathM e he u hu v hve hpu)⟩), hve⟩

/-- **Augmenting along a path of the collapsed graph.** Reverse the path (Subroutine 17.1) and
rebuild the matching inside each node on it (`exists_cover`); the result covers the root and every
matched vertex except possibly the free vertex `y` at the end of a path of even length. -/
theorem exists_lift (hinv : Inv E w σ) (hroot : σ.r ∉ cover σ.M) {k : ℕ} (P : APath E w σ k)
    {y : V} (hy : Even k → y ∈ P.node k ∧ σ.x y = 0)
    (hend : Odd k → ∀ e ∈ σ.M, ∀ u ∈ e, u ∈ P.node k → e.toFinset ⊆ P.node k) :
    ∃ M', IsMatching E M' ∧ (∀ e ∈ M', Tight w σ e) ∧ (∀ B ∈ σ.Ω, Fits M' B (σ.cyc B)) ∧
      ∀ v, v ∈ cover σ.M ∨ v = σ.r → v ∈ cover M' ∨ σ.x v = 0 := by
  classical
  have hsv : ∀ t ≤ k, liftVertex P.src P.tgt k y t ∈ P.node t := by
    intro t ht
    unfold liftVertex
    by_cases ho : Odd t
    · have h1 : 1 ≤ t := by rcases ho with ⟨a, ha⟩; omega
      simp only [ho, ↓reduceIte]
      have := P.tgt_mem (t - 1) (by omega)
      rwa [show t - 1 + 1 = t by omega] at this
    · by_cases hk : t < k
      · simp only [ho, hk, ↓reduceIte]; exact P.src_mem t hk
      · simp only [ho, hk, ↓reduceIte]
        rw [show t = k by omega] at ho ⊢
        exact (hy (Nat.not_odd_iff_even.mp ho)).1
  have := fun t (ht : t ≤ k) =>
    exists_cover hinv.wf _ (hinv.S_node _ (P.mem_S t ht)) _ (hsv t ht)
  choose N hN using this
  obtain ⟨h1, h2, h3, h4, -⟩ := lift_spec hinv hroot P hy hend
    (fun t => if ht : t ≤ k then N t ht else ∅) fun t ht => by simpa [ht] using hN t ht
  exact ⟨_, h1, h2, h3, h4⟩

end Lift

/-! ### Every event can be acted on -/

section Complete

variable {σ : State V}

/-- A simple walk is a path of the collapsed graph. -/
def Walk.toAPath (hinv : Inv E w σ) {n : ℕ} (W : Walk E w σ n) (hs : W.Simple) :
    APath E w σ n where
  node := W.node
  src := W.src
  tgt := W.tgt
  root := W.root
  mem_S _ ht := W.node_mem_S hinv ht
  inj := hs
  src_mem := W.src_mem
  tgt_mem := W.tgt_mem
  edge_mem := W.edge_mem
  tight := W.tight
  alt := W.alt

/-- A simple walk to an outer node, extended by a tight unmatched edge to a node outside the tree:
a path of the collapsed graph (Subroutine 17.5, case 1). -/
def Walk.extend (hinv : Inv E w σ) {n : ℕ} (W : Walk E w σ n) (hs : W.Simple) (hn : Even n)
    {Y : Finset V} {a b : V} (hY : Y ∈ σ.S) (hYO : Y ∉ σ.O) (hYI : Y ∉ σ.I)
    (haX : a ∈ W.node n) (hbY : b ∈ Y) (hab : s(a, b) ∈ E) (htab : Tight w σ s(a, b))
    (habM : s(a, b) ∉ σ.M) : APath E w σ (n + 1) where
  node t := if t ≤ n then W.node t else Y
  src t := if t < n then W.src t else a
  tgt t := if t < n then W.tgt t else b
  root := by simp only [Nat.zero_le, ↓reduceIte]; exact W.root
  mem_S t ht := by
    split_ifs with h
    · exact W.node_mem_S hinv h
    · exact hY
  inj t ht t' ht' heq := by
    have hWY : ∀ t ≤ n, W.node t ≠ Y := fun t ht h => by
      rcases Nat.even_or_odd t with he | ho
      · exact hYO (h ▸ (W.lab t ht).1 he)
      · exact hYI (h ▸ (W.lab t ht).2 ho)
    by_cases h1 : t ≤ n <;> by_cases h2 : t' ≤ n <;> simp only [h1, h2, ↓reduceIte] at heq
    · exact hs t h1 t' h2 heq
    · exact absurd heq (hWY t h1)
    · exact absurd heq.symm (hWY t' h2)
    · omega
  src_mem t ht := by
    by_cases h1 : t < n
    · simp only [h1, h1.le, ↓reduceIte]; exact W.src_mem t h1
    · simp only [h1, show t ≤ n by omega, ↓reduceIte]
      rw [show t = n by omega]; exact haX
  tgt_mem t ht := by
    by_cases h1 : t < n
    · simp only [h1, show t + 1 ≤ n by omega, ↓reduceIte]; exact W.tgt_mem t h1
    · simp only [h1, show ¬ t + 1 ≤ n by omega, ↓reduceIte]; exact hbY
  edge_mem t ht := by
    by_cases h1 : t < n
    · simp only [h1, ↓reduceIte]; exact W.edge_mem t h1
    · simp only [h1, ↓reduceIte]; exact hab
  tight t ht := by
    by_cases h1 : t < n
    · simp only [h1, ↓reduceIte]; exact W.tight t h1
    · simp only [h1, ↓reduceIte]; exact htab
  alt t ht := by
    by_cases h1 : t < n
    · simp only [h1, ↓reduceIte]; exact W.alt t h1
    · simp only [h1, ↓reduceIte]
      rw [show t = n by omega]
      exact ⟨fun h => absurd h habM, fun h => absurd hn (Nat.not_even_iff_odd.mpr h)⟩

theorem exists_simple_walk (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.O) :
    ∃ n, ∃ W : Walk E w σ n, W.Simple ∧ Even n ∧ W.node n = X := by
  obtain ⟨n, W, hn, hW⟩ := hinv.outer_walk X hX
  obtain ⟨m, W', hs, hpar, hend⟩ := W.exists_simple hinv
  exact ⟨m, W', hs, hpar.mpr hn, hend.trans hW⟩

theorem exists_simple_walk_inner (hinv : Inv E w σ) {Y : Finset V} (hY : Y ∈ σ.I) :
    ∃ n, ∃ W : Walk E w σ n, W.Simple ∧ Odd n ∧ W.node n = Y := by
  obtain ⟨n, W, hn, hW⟩ := hinv.inner_walk Y hY
  obtain ⟨m, W', hs, hpar, hend⟩ := W.exists_simple hinv
  refine ⟨m, W', hs, ?_, hend.trans hW⟩
  rw [← Nat.not_even_iff_odd, hpar, Nat.not_even_iff_odd]; exact hn

/-- Event `Δ₁` allows an augmentation (step 6(a) of Algorithm 17.6). -/
theorem step_of_ev1 (hinv : Inv E w σ) (hv : Valid σ) (h : Ev1 σ) :
    ∃ τ, Step E w σ τ := by
  obtain ⟨y, hyO, -, hy0⟩ := h
  obtain ⟨X, hX, hyX⟩ := State.mem_Overt.mp hyO
  obtain ⟨n, W, hs, hn, hW⟩ := exists_simple_walk hinv hX
  have hroot : σ.r ∉ cover σ.M := hinv.root ⟨X, hX⟩
  obtain ⟨M', hm, ht, hf, hc⟩ := exists_lift hinv hroot (W.toAPath hinv hs) (y := y)
    (fun _ => ⟨by change y ∈ W.node n; rw [hW]; exact hyX, hy0⟩)
    (fun ho => absurd hn (Nat.not_even_iff_odd.mpr ho))
  exact ⟨_, Step.augment hv M' hm ht hf hc⟩

/-- Event `Δ₂` allows growing the tree (Subroutine 17.5, case 2) or augmenting (case 1). -/
theorem step_of_ev2 (hinv : Inv E w σ) (hv : Valid σ) (h : Ev2 E w σ) :
    ∃ τ, Step E w σ τ := by
  classical
  obtain ⟨a, b, hab, ha, hbO, hbI, htab⟩ := h
  obtain ⟨X, hX, haX⟩ := State.mem_Overt.mp ha
  obtain ⟨Y, hY, hbY⟩ := hinv.S_cover b
  have hYO : Y ∉ σ.O := fun h => hbO ((hinv.mem_Overt_iff hY hbY).mpr h)
  have hYI : Y ∉ σ.I := fun h => hbI ((hinv.mem_Ivert_iff hY hbY).mpr h)
  by_cases hext : ∃ e ∈ σ.M, ∃ c ∈ e, c ∈ Y ∧ ¬ e.toFinset ⊆ Y
  · obtain ⟨e, he, c, hce, hcY, hout⟩ := hext
    set d := Sym2.Mem.other hce with hd
    have hcd : s(c, d) = e := Sym2.other_spec hce
    have hdY : d ∉ Y := fun hdY => hout (by
      rw [← hcd]; intro u hu; rw [Sym2.mem_toFinset, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> assumption)
    obtain ⟨Z, hZ, hdZ⟩ := hinv.S_cover d
    have hYZ : Y ≠ Z := fun h => hdY (h ▸ hdZ)
    exact ⟨_, Step.grow hv hX hY hYO hYI haX hbY hab htab hZ hcY hdZ hYZ (hcd ▸ he)⟩
  · push Not at hext
    obtain ⟨n, W, hs, hn, hW⟩ := exists_simple_walk hinv hX
    have hroot : σ.r ∉ cover σ.M := hinv.root ⟨X, hX⟩
    have hXY : X ≠ Y := fun h => hYO (h ▸ hX)
    have habM : s(a, b) ∉ σ.M := fun hM => hYI ((hinv.medge hM (hinv.O_sub hX) hY
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) haX hbY hXY).1 hX)
    obtain ⟨M', hm, ht', hf, hc⟩ := exists_lift hinv hroot
      (W.extend hinv hs hn hY hYO hYI (by rw [hW]; exact haX) hbY hab htab habM) (y := b)
      (fun he => absurd hn (by rw [Nat.even_add_one] at he; exact he))
      (fun _ e he u hue huY => by
        simp only [Walk.extend, show ¬ n + 1 ≤ n by omega, ↓reduceIte] at huY ⊢
        exact hext e he u hue huY)
    exact ⟨_, Step.augment hv M' hm ht' hf hc⟩

/-- The number `m` of edge pairs on the even path through a blossom with cycle length `n` from
the sub-node `α` to the base sub-node `j` (step 7 of Subroutine 17.3). -/
def cycPathLen (n j α : ℕ) : ℕ := if Even (off n j α) then off n j α / 2 else (n - off n j α) / 2

/-- The sub-node index at position `t` of the even path through a blossom from the sub-node `α`
to the base sub-node `j`: backward along the cycle when the distance from `j` to `α` is even,
forward otherwise. -/
def cycPathIdx (n j α t : ℕ) : ℕ :=
  if Even (off n j α) then (if t ≤ α then α - t else α + n - t)
  else (if α + t < n then α + t else α + t - n)

/-- The end in sub-node `cycPathIdx … t` of the `t`-th edge of the even path through a blossom. -/
def cycPathSrc (c : Cyc V) (j α t : ℕ) : V :=
  if Even (off c.n j α) then c.b (cycPathIdx c.n j α (t + 1)) else c.a (cycPathIdx c.n j α t)

/-- The end in sub-node `cycPathIdx … (t + 1)` of the `t`-th edge of the even path through a
blossom. -/
def cycPathTgt (c : Cyc V) (j α t : ℕ) : V :=
  if Even (off c.n j α) then c.a (cycPathIdx c.n j α (t + 1)) else c.b (cycPathIdx c.n j α t)

/-- **The even path through a blossom** from the sub-node `C α` to the base sub-node `C j`, the
first edge matched (step 7 of Subroutine 17.3). -/
theorem cycPath_spec {T : Sym2 V → Prop} {Ω : Finset (Finset V)} {cyc : Finset V → Cyc V}
    {M : Finset (Sym2 V)} (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {j : ℕ}
    (hfit : FitsAt M B (cyc B) j) {α : ℕ} (hα : α < (cyc B).n) :
    let m := cycPathLen (cyc B).n j α
    let π := cycPathIdx (cyc B).n j α
    let ps := cycPathSrc (cyc B) j α
    let pt := cycPathTgt (cyc B) j α
    (∀ t ≤ 2 * m, π t < (cyc B).n) ∧
      (∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, π t = π t' → t = t') ∧ π 0 = α ∧ π (2 * m) = j ∧
      (∀ t < 2 * m, ps t ∈ (cyc B).C (π t)) ∧ (∀ t < 2 * m, pt t ∈ (cyc B).C (π (t + 1))) ∧
      (∀ t < 2 * m, ∃ i < (cyc B).n, s(ps t, pt t) = (cyc B).edge i) ∧
      (∀ t < 2 * m, (s(ps t, pt t) ∈ M ↔ Even t)) := by
  intro m π ps pt
  obtain ⟨hj, halt, -⟩ := hfit
  set n := (cyc B).n with hndef
  have hodd := h.odd B hB
  have hn := h.n_pos hB
  set d := off n j α with hd
  have hdl : d < n := off_lt hn
  have hdα : (j ≤ α ∧ d = α - j) ∨ (α < j ∧ d = α + n - j) := by
    rw [hd, off_eq hα hj]; split_ifs <;> omega
  rcases Nat.even_or_odd d with hev | hdo
  · -- backward from `α` to `j`, over `d` edges
    have hm : d = m + m := by
      simp only [m, cycPathLen, ← hndef, ← hd, hev, ↓reduceIte]
      rcases hev with ⟨k, hk⟩; omega
    have hπ : ∀ t, π t = if t ≤ α then α - t else α + n - t := fun t => by
      simp only [π, cycPathIdx, ← hndef, ← hd, hev, ↓reduceIte]
    have hps : ∀ t, ps t = (cyc B).b (π (t + 1)) := fun t => by
      simp only [ps, cycPathSrc, ← hndef, ← hd, hev, ↓reduceIte]; rfl
    have hpt : ∀ t, pt t = (cyc B).a (π (t + 1)) := fun t => by
      simp only [pt, cycPathTgt, ← hndef, ← hd, hev, ↓reduceIte]; rfl
    have hπn : ∀ t ≤ 2 * m, π t < n := fun t ht => by simp only [hπ]; split_ifs <;> omega
    have hπs : ∀ t < 2 * m, π (t + 1) = prv n (π t) := fun t ht => by
      rw [prv_eq (hπn t ht.le)]; simp only [hπ]; split_ifs <;> omega
    have hπn' : ∀ t < 2 * m, nxt n (π (t + 1)) = π t := fun t ht => by
      rw [hπs t ht, nxt_prv (hπn t ht.le)]
    have hoff : ∀ t < 2 * m, off n j (π (t + 1)) = d - t - 1 := fun t ht => by
      rw [off_eq (hπn (t + 1) (by omega)) hj]; simp only [hπ]; split_ifs <;> omega
    refine ⟨hπn, fun t ht t' ht' heq => ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩
    · simp only [hπ] at heq; split_ifs at heq <;> omega
    · simp [hπ]
    · simp only [hπ]; split_ifs <;> omega
    · rw [hps]
      have := h.b_mem B hB _ (hπn (t + 1) (by omega)); rwa [hπn' t ht] at this
    · rw [hpt]; exact h.a_mem B hB _ (hπn (t + 1) (by omega))
    · exact ⟨_, hπn (t + 1) (by omega), by rw [hps, hpt]; exact Sym2.eq_swap⟩
    · rw [hps, hpt, Sym2.eq_swap]
      change (cyc B).edge _ ∈ M ↔ _
      rw [halt _ (hπn (t + 1) (by omega)), hoff t ht]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨m - a - 1, by omega⟩
      · rintro ⟨a, ha⟩; exact ⟨m - a - 1, by omega⟩
  · -- forward from `α` to `j`, over `n - d` edges
    have hnd : Even (n - d) := by
      rcases hodd with ⟨a, ha⟩; rcases hdo with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    have hne : ¬ Even d := Nat.not_even_iff_odd.mpr hdo
    have hm : n - d = m + m := by
      simp only [m, cycPathLen, ← hndef, ← hd, hne, ↓reduceIte]
      rcases hnd with ⟨k, hk⟩; omega
    have hd1 : 1 ≤ d := by rcases hdo with ⟨b, hb⟩; omega
    have hπ : ∀ t, π t = if α + t < n then α + t else α + t - n := fun t => by
      simp only [π, cycPathIdx, ← hndef, ← hd, hne, ↓reduceIte]
    have hps : ∀ t, ps t = (cyc B).a (π t) := fun t => by
      simp only [ps, cycPathSrc, ← hndef, ← hd, hne, ↓reduceIte]; rfl
    have hpt : ∀ t, pt t = (cyc B).b (π t) := fun t => by
      simp only [pt, cycPathTgt, ← hndef, ← hd, hne, ↓reduceIte]; rfl
    have hπn : ∀ t ≤ 2 * m, π t < n := fun t ht => by simp only [hπ]; split_ifs <;> omega
    have hπs : ∀ t < 2 * m, π (t + 1) = nxt n (π t) := fun t ht => by
      rw [nxt_eq (hπn t ht.le)]; simp only [hπ]; split_ifs <;> omega
    have hoff : ∀ t < 2 * m, off n j (π t) = d + t := fun t ht => by
      rw [off_eq (hπn t ht.le) hj]; simp only [hπ]; split_ifs <;> omega
    refine ⟨hπn, fun t ht t' ht' heq => ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩
    · simp only [hπ] at heq; split_ifs at heq <;> omega
    · simp [hπ, hα]
    · simp only [hπ]; split_ifs <;> omega
    · rw [hps]; exact h.a_mem B hB _ (hπn t ht.le)
    · rw [hpt, hπs t ht]; exact h.b_mem B hB _ (hπn t ht.le)
    · exact ⟨_, hπn t ht.le, by rw [hps, hpt]; rfl⟩
    · rw [hps, hpt]
      change (cyc B).edge _ ∈ M ↔ _
      rw [halt _ (hπn t ht.le), hoff t ht]
      rcases hdo with ⟨b, hb⟩
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a - b, by omega⟩
      · rintro ⟨a, ha⟩; exact ⟨a + b, by omega⟩

/-- Event `Δ₄` allows expanding an inner blossom (step 6(c) and Subroutine 17.3). -/
theorem step_of_ev4 (hinv : Inv E w σ) (hv : Valid σ) (h : Ev4 σ) :
    ∃ τ, Step E w σ τ := by
  obtain ⟨B, hBI, hB, hz⟩ := h
  obtain ⟨q, W, hs, hq, hWB⟩ := exists_simple_walk_inner hinv hBI
  have hq1 : 1 ≤ q := by rcases hq with ⟨a, ha⟩; omega
  have hWs : ∀ t < q, W.node t ≠ B := fun t ht h => by
    have := hs t ht.le q le_rfl (h.trans hWB.symm); omega
  have hent : W.tgt (q - 1) ∈ B := by
    have := W.tgt_mem (q - 1) (by omega)
    rwa [show q - 1 + 1 = q by omega, hWB] at this
  obtain ⟨α, hα, hαC⟩ := hinv.wf.exists_idx hB hent
  obtain ⟨j, hj⟩ := hinv.fits B hB
  obtain ⟨β, hβC, hcov⟩ := exists_base_step hinv.wf hinv.matching hB hj fun i hi =>
    exists_erase_subset hinv.wf hinv.matching hinv.fits _ (hinv.wf.node B hB i hi)
  obtain ⟨hπ, hinj, h0, hend, hps, hpt, hedge, halt⟩ := cycPath_spec hinv.wf hB hj hα
  refine ⟨_, Step.expand hv hB hBI hz q W hq hWB hWs (cycPathLen _ j α) (cycPathIdx _ j α)
    (cycPathSrc _ j α) (cycPathTgt _ j α) hπ hinj (by rw [h0]; exact hαC) hps hpt
    (fun t ht => ?_) (fun t ht => ?_) halt (fun e he u hue huB hout => ?_)⟩
  · obtain ⟨i, hi, he⟩ := hedge t ht; rw [he]; exact hinv.wf.edge_mem B hB i hi
  · obtain ⟨i, hi, he⟩ := hedge t ht; rw [he]; exact hinv.wf.edge_T B hB i hi
  · rw [hend, ext_eq_base hinv.matching hcov he hue huB hout]; exact hβC

/-- The closed walk of a blossom detection: the nodes `nu 0, …, nu p1` of the walk to one end
of the detected edge, then the nodes `nv p2, …, nv 0` of the walk to its other end. -/
def glue (nu nv : ℕ → Finset V) (p1 p2 t : ℕ) : Finset V :=
  if t ≤ p1 then nu t else nv (p1 + 1 + p2 - t)

/-- The odd cycle of a blossom detection: the stretch `i, …, j - 1` of the closed walk `glue`,
whose edges are those of the two walks (with ends `su`, `tu` and `sv`, `tv`) and the detected
edge `s(a0, b0)`. -/
def cycOf (nu nv : ℕ → Finset V) (su tu sv tv : ℕ → V) (p1 p2 : ℕ) (a0 b0 : V) (i j : ℕ) :
    Cyc V where
  n := j - i
  C t := glue nu nv p1 p2 (i + t)
  a t := if i + t < p1 then su (i + t) else if i + t = p1 then a0
    else tv (p1 + 1 + p2 - 1 - (i + t))
  b t := if i + t < p1 then tu (i + t) else if i + t = p1 then b0
    else sv (p1 + 1 + p2 - 1 - (i + t))

private theorem glue_consec (hinv : Inv E w σ) {p1 p2 : ℕ}
    (Wu : Walk E w σ p1) (Wv : Walk E w σ p2) (hXY : Wu.node p1 ≠ Wv.node p2)
    {t : ℕ} (htL : t < p1 + 1 + p2) :
    glue Wu.node Wv.node p1 p2 t ≠ glue Wu.node Wv.node p1 p2 (t + 1) := by
  intro heq
  by_cases h1 : t < p1
  · simp only [glue, show t ≤ p1 by omega, show t + 1 ≤ p1 by omega, ↓reduceIte] at heq
    rcases Nat.even_or_odd t with he | ho
    · exact hinv.OI _ ((Wu.lab t h1.le).1 he) (heq ▸ (Wu.lab (t + 1) h1).2 he.add_one)
    · exact hinv.OI _ ((Wu.lab (t + 1) h1).1 ho.add_one) (heq.symm ▸ (Wu.lab t h1.le).2 ho)
  · by_cases h2 : t = p1
    · simp only [h2, glue, le_rfl, show ¬ p1 + 1 ≤ p1 by omega,
        show p1 + 1 + p2 - (p1 + 1) = p2 by omega, ↓reduceIte] at heq
      exact hXY heq
    · simp only [glue, show ¬ t ≤ p1 by omega, show ¬ t + 1 ≤ p1 by omega, ↓reduceIte] at heq
      rcases Nat.even_or_odd (p1 + 1 + p2 - (t + 1)) with he | ho
      · have h3 := (Wv.lab (p1 + 1 + p2 - (t + 1)) (by omega)).1 he
        have h4 := (Wv.lab (p1 + 1 + p2 - t) (by omega)).2
          (by rw [show p1 + 1 + p2 - t = p1 + 1 + p2 - (t + 1) + 1 by omega]; exact he.add_one)
        exact hinv.OI _ h3 (heq ▸ h4)
      · have h3 := (Wv.lab (p1 + 1 + p2 - (t + 1)) (by omega)).2 ho
        have h4 := (Wv.lab (p1 + 1 + p2 - t) (by omega)).1
          (by rw [show p1 + 1 + p2 - t = p1 + 1 + p2 - (t + 1) + 1 by omega]; exact ho.add_one)
        exact hinv.OI _ h4 (heq ▸ h3)

private theorem glue_first_rep_even (hinv : Inv E w σ) {p1 p2 : ℕ}
    (Wu : Walk E w σ p1) (Wv : Walk E w σ p2) (hsu : Wu.Simple) (hsv : Wv.Simple)
    (hp1 : Even p1) (hp2 : Even p2) (hXY : Wu.node p1 ≠ Wv.node p2)
    {i j : ℕ} (hij : i < j) (hjL : j ≤ p1 + 1 + p2) (hip1 : i ≤ p1) (hjp1 : p1 < j)
    (hgij : glue Wu.node Wv.node p1 p2 i = glue Wu.node Wv.node p1 p2 j)
    (noRep : ∀ {i1 i2}, i1 < i2 → i2 < j →
      glue Wu.node Wv.node p1 p2 i1 ≠ glue Wu.node Wv.node p1 p2 i2) :
    Even i := by
  have hLodd : Odd (p1 + 1 + p2) := by
    rcases hp1 with ⟨a, ha⟩; rcases hp2 with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
  set L := p1 + 1 + p2 with hL
  set g : ℕ → Finset V := glue Wu.node Wv.node p1 p2
  have g_lo : ∀ {t}, t ≤ p1 → g t = Wu.node t := fun ht => by simp [g, glue, ht]
  have g_hi : ∀ {t}, p1 < t → g t = Wv.node (L - t) := fun {t} ht => by
    simp [g, glue, hL, show ¬ t ≤ p1 by omega]
  set k := L - j
  have hgj : g j = Wv.node k := g_hi hjp1
  by_contra hio
  rw [Nat.not_even_iff_odd] at hio
  have hip : i < p1 := by rcases hp1 with ⟨a, ha⟩; rcases hio with ⟨b, hb⟩; omega
  have hgiI : g i ∈ σ.I := by rw [g_lo hip1]; exact (Wu.lab i hip1).2 hio
  have hko : Odd k := by
    by_contra hke
    rw [Nat.not_odd_iff_even] at hke
    exact hinv.OI _ (by rw [hgj]; exact (Wv.lab k (by omega)).1 hke) (hgij ▸ hgiI)
  have hkp : k < p2 := by rcases hp2 with ⟨a, ha⟩; rcases hko with ⟨b, hb⟩; omega
  have hN : Wu.node i = Wv.node k := by rw [← g_lo hip1, ← hgj, hgij]
  have hNS := Wu.node_mem_S hinv hip1
  have hu1 : Wu.node (i + 1) ≠ Wu.node i := fun h' => by
    have := hsu _ (by omega) _ hip1 h'; omega
  have hv1 : Wv.node (k + 1) ≠ Wv.node k := fun h' => by
    have := hsv _ (by omega) _ (by omega) h'; omega
  have heq := hinv.ext_unique hNS ((Wu.alt i hip).mpr hio) ((Wv.alt k hkp).mpr hko)
    (Sym2.mem_mk_left _ _) (Wu.src_mem i hip)
    (fun hs => hu1 (hinv.node_eq (Wu.node_mem_S hinv (by omega)) hNS (Wu.tgt_mem i hip)
      (hs (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)))))
    (Sym2.mem_mk_left _ _) (hN ▸ Wv.src_mem k hkp)
    (fun hs => hv1 (hinv.node_eq (Wv.node_mem_S hinv (by omega)) (hN ▸ hNS) (Wv.tgt_mem k hkp)
      (hN ▸ hs (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)))))
  have hmem : Wu.tgt i ∈ s(Wv.src k, Wv.tgt k) := heq ▸ Sym2.mem_mk_right _ _
  have hnext : Wu.node (i + 1) = Wv.node (k + 1) := by
    rcases Sym2.mem_iff.mp hmem with h' | h'
    · exact absurd (hinv.node_eq (Wu.node_mem_S hinv (by omega)) hNS (Wu.tgt_mem i hip)
        (h' ▸ hN ▸ Wv.src_mem k hkp)) hu1
    · exact hinv.node_eq (Wu.node_mem_S hinv (by omega)) (Wv.node_mem_S hinv (by omega))
        (Wu.tgt_mem i hip) (h' ▸ Wv.tgt_mem k hkp)
  have hj2 : p1 + 1 < j := by
    by_contra h'
    have : k = p2 := by omega
    rw [this] at hko
    exact (Nat.not_even_iff_odd.mpr hko) hp2
  have hpar : Odd (j - i) := by
    rcases hio with ⟨a, ha⟩; rcases hko with ⟨b, hb⟩; rcases hLodd with ⟨c, hc⟩
    exact ⟨c - a - b - 1, by omega⟩
  have hji : i + 1 ≠ j := fun h' => glue_consec hinv Wu Wv hXY (by omega) (h' ▸ hgij)
  have hlt : i + 1 < j - 1 := by rcases hpar with ⟨a, ha⟩; omega
  refine noRep hlt (by omega) ?_
  rw [g_lo (by omega), g_hi (by omega), show L - (j - 1) = k + 1 by omega]
  exact hnext

/-- **Blossom detection with the cycle** (Subroutine 17.5, case 3). Two simple walks from the root
to different outer nodes joined by a tight edge close an odd cycle at their first repeated
node: the stretch of the closed walk from `i` to `j`, where `glue … i = glue … j` and no node
repeats before `j`. -/
theorem shrink_of_walks (hinv : Inv E w σ) (hv : Valid σ) {p1 p2 : ℕ}
    (Wu : Walk E w σ p1) (Wv : Walk E w σ p2) (hsu : Wu.Simple) (hsv : Wv.Simple)
    (hp1 : Even p1) (hp2 : Even p2) {a0 b0 : V} (hab : s(a0, b0) ∈ E) (haX : a0 ∈ Wu.node p1)
    (hbY : b0 ∈ Wv.node p2) (hXY : Wu.node p1 ≠ Wv.node p2) (htab : Tight w σ s(a0, b0))
    {i j : ℕ} (hij : i < j) (hjL : j ≤ p1 + 1 + p2)
    (hgij : glue Wu.node Wv.node p1 p2 i = glue Wu.node Wv.node p1 p2 j)
    (noRep : ∀ {i1 i2}, i1 < i2 → i2 < j →
      glue Wu.node Wv.node p1 p2 i1 ≠ glue Wu.node Wv.node p1 p2 i2) :
    Even i ∧
      ShrinkData E w σ (cycOf Wu.node Wv.node Wu.src Wu.tgt Wv.src Wv.tgt p1 p2 a0 b0 i j) ∧
      Step E w σ
        (shrunk σ (cycOf Wu.node Wv.node Wu.src Wu.tgt Wv.src Wv.tgt p1 p2 a0 b0 i j)) := by
  classical
  have hX : Wu.node p1 ∈ σ.O := (Wu.lab p1 le_rfl).1 hp1
  have hY : Wv.node p2 ∈ σ.O := (Wv.lab p2 le_rfl).1 hp2
  have habM : s(a0, b0) ∉ σ.M := fun hM => hinv.OI _ hY ((hinv.medge hM (hinv.O_sub hX)
    (hinv.O_sub hY) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) haX hbY hXY).1 hX)
  have hLodd : Odd (p1 + 1 + p2) := by
    rcases hp1 with ⟨a, ha⟩; rcases hp2 with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
  set L := p1 + 1 + p2 with hL
  set g : ℕ → Finset V := glue Wu.node Wv.node p1 p2 with hg
  have g_lo : ∀ {t}, t ≤ p1 → g t = Wu.node t := fun ht => by simp [g, glue, ht]
  have g_hi : ∀ {t}, p1 < t → g t = Wv.node (L - t) := fun {t} ht => by
    simp [g, glue, hL, show ¬ t ≤ p1 by omega]
  have gO : ∀ {t}, t ≤ L → (t ≤ p1 ∧ Even t ∨ p1 < t ∧ Even (L - t)) → g t ∈ σ.O := by
    rintro t htL (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [g_lo h1]; exact (Wu.lab t h1).1 h2
    · rw [g_hi h1]; exact (Wv.lab _ (by omega)).1 h2
  have gI : ∀ {t}, t ≤ L → (t ≤ p1 ∧ Odd t ∨ p1 < t ∧ Odd (L - t)) → g t ∈ σ.I := by
    rintro t htL (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [g_lo h1]; exact (Wu.lab t h1).2 h2
    · rw [g_hi h1]; exact (Wv.lab _ (by omega)).2 h2
  have hjp1 : p1 < j := by
    by_contra hle
    have := hsu i (by omega) j (by omega) (by rw [← g_lo (by omega), ← g_lo (by omega)]; exact hgij)
    omega
  have hip1 : i ≤ p1 := by
    by_contra hlt
    have := hsv (L - i) (by omega) (L - j) (by omega)
      (by rw [← g_hi (by omega), ← g_hi hjp1]; exact hgij)
    omega
  set k := L - j with hk
  have hie : Even i :=
    glue_first_rep_even hinv Wu Wv hsu hsv hp1 hp2 hXY hij hjL hip1 hjp1 hgij noRep
  have hke : Even k := by
    by_contra hko
    rw [Nat.not_even_iff_odd] at hko
    exact hinv.OI _ (gO (by omega) (Or.inl ⟨hip1, hie⟩)) (hgij ▸ gI hjL (Or.inr ⟨hjp1, hko⟩))
  have hn3 : 3 ≤ j - i := by
    have hpar : Odd (j - i) := by
      rcases hie with ⟨a, ha⟩; rcases hke with ⟨b, hb⟩; rcases hLodd with ⟨c, hc⟩
      exact ⟨c - a - b, by omega⟩
    have hji : i + 1 ≠ j := fun h' => glue_consec hinv Wu Wv hXY (by omega) (h' ▸ hgij)
    rcases hpar with ⟨a, ha⟩; omega
  -- the cycle
  set c : Cyc V := cycOf Wu.node Wv.node Wu.src Wu.tgt Wv.src Wv.tgt p1 p2 a0 b0 i j with hc
  have hcn : c.n = j - i := rfl
  have hnxt : ∀ t < c.n, c.C (nxt c.n t) = g (i + t + 1) := by
    intro t ht
    rw [nxt_eq ht]
    split_ifs with h'
    · rfl
    · change g (i + 0) = _; rw [add_zero, hgij, show i + t + 1 = j by omega]
  have hodd' : Odd c.n := by
    rcases hie with ⟨a, ha⟩; rcases hke with ⟨b, hb⟩; rcases hLodd with ⟨c', hc⟩
    exact ⟨c' - a - b, by omega⟩
  have hpar_t : ∀ t, (Odd (i + t) ↔ Odd t) := fun t => by
    rcases hie with ⟨a, ha⟩
    constructor <;> rintro ⟨b, hb⟩
    · exact ⟨b - a, by omega⟩
    · exact ⟨b + a, by omega⟩
  have hd : ShrinkData E w σ c := by
    refine ⟨hodd', by omega, fun t ht => ?_, ?_, fun t ht t' ht' heq => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · change g (i + t) ∈ σ.O ∨ g (i + t) ∈ σ.I
      by_cases h1 : i + t ≤ p1
      · rcases Nat.even_or_odd (i + t) with h2 | h2
        · exact Or.inl (gO (by omega) (Or.inl ⟨h1, h2⟩))
        · exact Or.inr (gI (by omega) (Or.inl ⟨h1, h2⟩))
      · rcases Nat.even_or_odd (L - (i + t)) with h2 | h2
        · exact Or.inl (gO (by omega) (Or.inr ⟨by omega, h2⟩))
        · exact Or.inr (gI (by omega) (Or.inr ⟨by omega, h2⟩))
    · exact gO (by omega) (Or.inl ⟨by omega, by simpa using hie⟩)
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact noRep (show i + t < i + t' by omega) (by omega) heq
      · exact noRep (show i + t' < i + t by omega) (by omega) heq.symm
    · change (if i + t < p1 then Wu.src (i + t) else if i + t = p1 then a0
          else Wv.tgt (p1 + 1 + p2 - 1 - (i + t))) ∈ g (i + t)
      rw [← hL]
      split_ifs with h1 h2
      · rw [g_lo h1.le]; exact Wu.src_mem _ h1
      · rw [h2, g_lo le_rfl]; exact haX
      · rw [g_hi (by omega)]
        have := Wv.tgt_mem (L - 1 - (i + t)) (by omega)
        rwa [show L - 1 - (i + t) + 1 = L - (i + t) by omega] at this
    · rw [hnxt t ht]
      change (if i + t < p1 then Wu.tgt (i + t) else if i + t = p1 then b0
          else Wv.src (p1 + 1 + p2 - 1 - (i + t))) ∈ g (i + t + 1)
      rw [← hL]
      split_ifs with h1 h2
      · rw [g_lo h1]; exact Wu.tgt_mem _ h1
      · rw [h2, g_hi (by omega), show L - (p1 + 1) = p2 by omega]; exact hbY
      · rw [g_hi (by omega), show L - (i + t + 1) = L - 1 - (i + t) by omega]
        exact Wv.src_mem _ (by omega)
    · change s(c.a t, c.b t) ∈ E
      simp only [c, cycOf, ← hL]
      split_ifs with h1 h2
      · exact Wu.edge_mem _ h1
      · exact hab
      · rw [Sym2.eq_swap]; exact Wv.edge_mem _ (by omega)
    · change Tight w σ s(c.a t, c.b t)
      simp only [c, cycOf, ← hL]
      split_ifs with h1 h2
      · exact Wu.tight _ h1
      · exact htab
      · rw [Sym2.eq_swap]; exact Wv.tight _ (by omega)
    · change s(c.a t, c.b t) ∈ σ.M ↔ Odd t
      simp only [c, cycOf, ← hL]
      split_ifs with h1 h2
      · rw [Wu.alt _ h1, hpar_t]
      · rw [← hpar_t, h2]
        exact ⟨fun h' => absurd h' habM, fun h' => absurd hp1 (Nat.not_even_iff_odd.mpr h')⟩
      · rw [Sym2.eq_swap, Wv.alt _ (by omega), ← hpar_t]
        rcases hLodd with ⟨a, ha⟩
        constructor <;> rintro ⟨b, hb⟩
        · exact ⟨a - b - 1, by omega⟩
        · exact ⟨a - b - 1, by omega⟩
  refine ⟨hie, hd, Step.shrink hv c hd.odd hd.three hd.lab hd.zero hd.inj hd.a_mem hd.b_mem
    hd.edge_mem hd.tight hd.alt i (Wu.take i hip1) hie
    (by change Wu.node i = g (i + 0); rw [add_zero, g_lo hip1]) (fun t' ht' t ht => ?_)⟩
  change Wu.node t' ≠ g (i + t)
  rw [← g_lo (by omega)]
  exact noRep (by omega) (by omega)


/-- **Blossom detection** (Subroutine 17.5, case 3). Event `Δ₃`, a tight edge between two outer
nodes, closes with the walks from the root an odd cycle of tree nodes, which can be collapsed. -/
theorem step_of_ev3 (hinv : Inv E w σ) (hv : Valid σ) (h : Ev3 E w σ) :
    ∃ τ, Step E w σ τ := by
  classical
  obtain ⟨a0, b0, hab, ha, hb, hsep, htab⟩ := h
  obtain ⟨X, hX, haX⟩ := State.mem_Overt.mp ha
  obtain ⟨Y, hY, hbY⟩ := State.mem_Overt.mp hb
  have hXY : X ≠ Y := fun h => hsep X (hinv.O_sub hX) haX (h ▸ hbY)
  obtain ⟨p1, Wu, hsu, hp1, hWu⟩ := exists_simple_walk hinv hX
  obtain ⟨p2, Wv, hsv, hp2, hWv⟩ := exists_simple_walk hinv hY
  set g : ℕ → Finset V := glue Wu.node Wv.node p1 p2 with hg
  have hL0 : g 0 = g (p1 + 1 + p2) := by
    simp only [g, glue, Nat.zero_le, ↓reduceIte, show ¬ p1 + 1 + p2 ≤ p1 by omega,
      Nat.sub_self]
    exact hinv.node_eq (Wu.node_mem_S hinv (Nat.zero_le _)) (Wv.node_mem_S hinv (Nat.zero_le _))
      Wu.root Wv.root
  have hP : ∃ j, ∃ i < j, g i = g j := ⟨_, 0, by omega, hL0⟩
  obtain ⟨i, hij, hgij⟩ := Nat.find_spec hP
  exact ⟨_, (shrink_of_walks hinv hv Wu Wv hsu hsv hp1 hp2 hab (hWu ▸ haX) (hWv ▸ hbY)
    (by rw [hWu, hWv]; exact hXY) htab hij (Nat.find_min' hP ⟨0, by omega, hL0⟩) hgij
    fun h12 h2j heq => Nat.find_min hP h2j ⟨_, h12, heq⟩).2.2⟩

end Complete

/-! ### Correctness -/

section Correctness

variable {σ : State V}

/-- **When no step applies, every unmatched vertex has weight `0`** (the termination condition
after Algorithm 17.6). -/
theorem unmatched_zero_of_terminal (hinv : Inv E w σ)
    (hterm : ∀ τ, ¬ Step E w σ τ) : ∀ v, v ∉ cover σ.M → σ.x v = 0 := by
  intro u hu
  by_contra hxu
  have hpos : 0 < σ.x u := lt_of_le_of_ne (hinv.x_nonneg u) (Ne.symm hxu)
  by_cases hv : Valid σ
  · by_cases h1 : Ev1 σ
    · obtain ⟨τ, h⟩ := step_of_ev1 hinv hv h1; exact hterm τ h
    by_cases h2 : Ev2 E w σ
    · obtain ⟨τ, h⟩ := step_of_ev2 hinv hv h2; exact hterm τ h
    by_cases h3 : Ev3 E w σ
    · obtain ⟨τ, h⟩ := step_of_ev3 hinv hv h3; exact hterm τ h
    by_cases h4 : Ev4 σ
    · obtain ⟨τ, h⟩ := step_of_ev4 hinv hv h4; exact hterm τ h
    exact hterm _ (Step.adjust hv h1 h2 h3 h4)
  · obtain ⟨X, hX, huX⟩ := hinv.S_cover u
    exact hterm _ (Step.reroot hv u hu hpos X hX huX)

/-- The vertex and blossom weights of a state are feasible dual variables. -/
theorem Inv.feasible_dual (hinv : Inv E w σ) : σ.dual.Feasible E w :=
  ⟨hinv.x_nonneg, hinv.z_nonneg, hinv.feasible⟩

/-- **Fullness.** Every blossom contains `⌊|B| / 2⌋` matched edges. -/
theorem Inv.card_inside (hE : Loopless E) (hinv : Inv E w σ) {B : Finset V} (hB : B ∈ σ.Ω) :
    (inside σ.M B).card = B.card / 2 := by
  obtain ⟨β, hβ, hcov⟩ := exists_base hE hinv.wf hinv.matching hinv.fits B (Or.inl hB)
  have := Blossom.card_inside hE hinv.matching hβ hcov
  omega

/-- In a terminal state the dual variables are in complementary slackness with the
matching. -/
theorem slack_of_terminal (hE : Loopless E) (hinv : Inv E w σ)
    (hterm : ∀ τ, ¬ Step E w σ τ) : σ.dual.Slack w σ.M :=
  ⟨hinv.tight, unmatched_zero_of_terminal hinv hterm,
    fun _ hB _ => hinv.card_inside hE hB⟩

/-- **Correctness.** When no step applies, the matching has maximum weight. -/
theorem isMaxWeight_of_terminal [Finite V] (hE : Loopless E) (hinv : Inv E w σ)
    (hterm : ∀ τ, ¬ Step E w σ τ) : IsMaxWeight E w σ.M :=
  isMaxWeight_of_slack hE hinv.matching hinv.feasible_dual (slack_of_terminal hE hinv hterm)

/-- **The blossoms are laminar** (the structure that Algorithm 17.6 maintains). Two blossoms
are nested or disjoint. -/
theorem Inv.laminar (hinv : Inv E w σ) {B B' : Finset V} (hB : B ∈ σ.Ω) (hB' : B' ∈ σ.Ω) :
    B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  have wf := hinv.wf
  -- inside a node, by induction on its size
  have key : ∀ X, IsNode σ.Ω X → ∀ {B B'}, B ∈ σ.Ω → B' ∈ σ.Ω → B ⊆ X → B' ⊆ X →
      B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
    intro X
    induction hX : X.card using Nat.strong_induction_on generalizing X with
    | _ m ih =>
      intro hXn B B' hB hB' hBX hB'X
      rcases hXn with hXΩ | ⟨v, rfl⟩
      · rcases wf.nested X hXΩ B hB hBX with rfl | ⟨i, hi, hBi⟩
        · exact Or.inr (Or.inl hB'X)
        rcases wf.nested X hXΩ B' hB' hB'X with rfl | ⟨i', hi', hB'i⟩
        · exact Or.inl hBX
        by_cases hd : Disjoint B B'
        · exact Or.inr (Or.inr hd)
        obtain ⟨y, hyB, hyB'⟩ := not_disjoint_iff.mp hd
        have := wf.disj X hXΩ i hi i' hi' y (hBi hyB) (hB'i hyB')
        subst this
        exact ih _ (hX ▸ wf.card_C_lt hXΩ hi) _ rfl (wf.node X hXΩ i hi) hB hB' hBi hB'i
      · have h1 := wf.card_C_lt hB (wf.n_pos hB)
        have h2 := card_le_card hBX
        have h3 := card_pos.mpr (wf.C_nonempty hB (wf.n_pos hB))
        rw [card_singleton] at h2
        omega
  obtain ⟨X, hX, hBX⟩ := hinv.inS B hB
  obtain ⟨X', hX', hB'X'⟩ := hinv.inS B' hB'
  by_cases hXX : X = X'
  · subst hXX
    exact key X (hinv.S_node X hX) hB hB' hBX hB'X'
  · refine Or.inr (Or.inr (disjoint_left.mpr fun y hy hy' => hXX ?_))
    exact hinv.node_eq hX hX' (hBX hy) (hB'X' hy')

/-! ### The whole algorithm -/

variable [Fintype V]

variable (E w) in
/-- The vertex weights of step 1 of Algorithm 17.6, over `ℚ`: `xᵢ = max(0, maxⱼ wᵢⱼ) / 2`. -/
noncomputable def initX (v : V) : ℚ := (E.filter (v ∈ ·)).fold max 0 w / 2

omit [Fintype V] in
theorem le_fold_incident {e : Sym2 V} (he : e ∈ E) {v : V} (hv : v ∈ e) :
    w e ≤ (E.filter (v ∈ ·)).fold max 0 w :=
  (le_fold_max _).mpr (Or.inr ⟨e, mem_filter.mpr ⟨he, hv⟩, le_rfl⟩)

variable (E w) in
/-- **Step 1 of Algorithm 17.6**: `M = ∅`, no blossom, every vertex its own surface node,
`xᵢ = max(0, maxⱼ wᵢⱼ) / 2`, and no tree (the root `r` is only a placeholder). -/
noncomputable def init (r : V) : State V where
  M := ∅
  x := initX E w
  Ω := ∅
  z := fun _ => 0
  cyc := fun _ => ⟨0, fun _ => ∅, fun _ => r, fun _ => r⟩
  S := univ.image singleton
  r := r
  O := ∅
  I := ∅

theorem inv_init (hE : Loopless E) (r : V) : Inv E w (init E w r) where
  matching := IsMatching.empty E
  x_nonneg v := div_nonneg ((le_fold_max _).mpr (Or.inl le_rfl)) zero_le_two
  z_nonneg := by simp [init]
  feasible e he := by
    induction e using Sym2.ind with
    | mk a b =>
      have hab : a ≠ b := fun h => hE _ he (Sym2.mk_isDiag_iff.mpr h)
      have h1 := le_fold_incident (w := w) he (Sym2.mem_mk_left a b)
      have h2 := le_fold_incident (w := w) he (Sym2.mem_mk_right a b)
      simp only [Dual.load, State.dual, init, filter_empty, sum_empty, add_zero, pot_mk _ hab,
        initX]
      linarith
  tight e he := absurd he (notMem_empty e)
  wf := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [init]
  fits := by simp [init]
  S_cover v := ⟨{v}, mem_image.mpr ⟨v, mem_univ _, rfl⟩, mem_singleton_self v⟩
  S_disj X hX Y hY v hvX hvY := by
    obtain ⟨a, -, rfl⟩ := mem_image.mp hX
    obtain ⟨b, -, rfl⟩ := mem_image.mp hY
    rw [mem_singleton] at hvX hvY
    rw [← hvX, hvY]
  S_node X hX := by
    obtain ⟨a, -, rfl⟩ := mem_image.mp hX
    exact Or.inr ⟨a, rfl⟩
  inS := by simp [init]
  O_sub := empty_subset _
  I_sub := empty_subset _
  OI := by simp [init]
  root := by simp [init]
  medge_inner := by simp [init]
  inner_cover := by simp [init]
  outer_walk := by simp [init]
  inner_walk := by simp [init]

omit [Fintype V] in
/-- Runs preserve the invariants. -/
theorem inv_of_run (hE : Loopless E) {σ τ : State V}
    (h : Relation.ReflTransGen (Step E w) σ τ) (hinv : Inv E w σ) : Inv E w τ := by
  induction h with
  | refl => exact hinv
  | tail _ hst ih => exact hst.inv hE ih

omit [Fintype V] in
/-- From every state with the invariants some run reaches a state where no step applies. -/
theorem exists_terminal_of_inv [Finite V] (hE : Loopless E) {σ : State V}
    (hinv : Inv E w σ) :
    ∃ τ, Relation.ReflTransGen (Step E w) σ τ ∧ Inv E w τ ∧ ∀ ρ, ¬ Step E w τ ρ := by
  revert hinv
  refine (step_wellFounded (E := E) (w := w)).induction σ
    (C := fun σ => Inv E w σ → ∃ τ, Relation.ReflTransGen (Step E w) σ τ ∧ Inv E w τ ∧
      ∀ ρ, ¬ Step E w τ ρ) ?_
  intro σ ih hinv
  by_cases h : ∃ ρ, Step E w σ ρ
  · obtain ⟨ρ, hρ⟩ := h
    obtain ⟨τ, hrun, hτ, hterm⟩ := ih ρ ⟨hinv, hρ⟩ (hρ.inv hE hinv)
    exact ⟨τ, Relation.ReflTransGen.head hρ hrun, hτ, hterm⟩
  · push Not at h
    exact ⟨σ, .refl, hinv, h⟩

/-- **Algorithm 17.6 on a general graph, with blossoms.** Started from step 1 (`M = ∅`, no
blossom), every run is finite, a terminal state is reachable, and every reachable state in which
no step applies carries a maximum-weight matching, together with vertex weights and weights on a
laminar family of odd blossoms certifying it. -/
theorem algorithm_correct (hE : Loopless E) (r : V) :
    (¬ ∃ f : ℕ → State V, f 0 = init E w r ∧ ∀ n, Step E w (f n) (f (n + 1))) ∧
      (∃ τ, Relation.ReflTransGen (Step E w) (init E w r) τ ∧ ∀ ρ, ¬ Step E w τ ρ) ∧
      ∀ τ, Relation.ReflTransGen (Step E w) (init E w r) τ → (∀ ρ, ¬ Step E w τ ρ) →
        IsMaxWeight E w τ.M ∧ τ.dual.Feasible E w ∧ τ.dual.Slack w τ.M ∧
          (∀ B ∈ τ.Ω, Odd B.card) ∧
          ∀ B ∈ τ.Ω, ∀ B' ∈ τ.Ω, B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  refine ⟨fun ⟨f, h0, hf⟩ => ?_, ?_, fun τ hrun hterm => ?_⟩
  · have hinv : ∀ n, Inv E w (f n) := by
      intro n
      induction n with
      | zero => exact h0 ▸ inv_init hE r
      | succ n ih => exact (hf n).inv hE ih
    obtain ⟨n, hn⟩ := (step_wellFounded (E := E) (w := w)).not_rel_apply_succ f
    exact hn ⟨hinv n, hf n⟩
  · obtain ⟨τ, hrun, -, hterm⟩ := exists_terminal_of_inv hE (inv_init (w := w) hE r)
    exact ⟨τ, hrun, hterm⟩
  · have hinv := inv_of_run hE hrun (inv_init hE r)
    refine ⟨isMaxWeight_of_terminal hE hinv hterm, hinv.feasible_dual,
      slack_of_terminal hE hinv hterm, fun B hB => ?_, fun B hB B' hB' => hinv.laminar hB hB'⟩
    obtain ⟨β, hβ, hcov⟩ := exists_base hE hinv.wf hinv.matching hinv.fits B (Or.inl hB)
    exact ⟨(inside τ.M B).card, (Blossom.card_inside hE hinv.matching hβ hcov).symm⟩

omit [Fintype V] in
/-- **Strong duality with a laminar family of odd sets**, obtained from the algorithm: some
maximum-weight matching has feasible vertex and set weights in complementary slackness, the
sets being odd and laminar. (`Edmonds.exists_optimal_dual` proves this without laminarity and
without the algorithm.) -/
theorem exists_laminar_certificate [Finite V] (hE : Loopless E) :
    ∃ M, ∃ d : Dual V, IsMaxWeight E w M ∧ d.Feasible E w ∧ d.Slack w M ∧
      (∀ B ∈ d.sets, Odd B.card) ∧
      ∀ B ∈ d.sets, ∀ B' ∈ d.sets, B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B' := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    refine ⟨∅, ⟨0, ∅, 0⟩, ⟨IsMatching.empty E, fun M' hM' => ?_⟩, ⟨fun _ => le_rfl, by simp,
      fun e he => ?_⟩, ⟨by simp, fun v => isEmptyElim v, by simp⟩, by simp, by simp⟩
    · have : M' = ∅ := eq_empty_of_forall_notMem fun e _ => by
        induction e using Sym2.ind with
        | mk a b => exact isEmptyElim a
      simp [this, weight]
    · induction e using Sym2.ind with
      | mk a b => exact isEmptyElim a
  | inr hV =>
    have := Fintype.ofFinite V
    obtain ⟨r⟩ := hV
    obtain ⟨-, ⟨τ, hrun, hterm⟩, hall⟩ := algorithm_correct (w := w) hE r
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall τ hrun hterm
    exact ⟨τ.M, τ.dual, h1, h2, h3, h4, h5⟩

end Correctness

end Blossom

end Edmonds
