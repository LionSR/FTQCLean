/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.NetworkCoding

/-!
# Max-flow min-cut, Menger's theorem, and the network coding theorem

For a finite set of edges `E` with tail and head nodes `tl, hd : E → ℕ`:

* `NetworkCoding.maxflow_mincut`: if every vertex cut `U ∋ s`, `t ∉ U` is crossed by at least
  `h` edges leaving `U`, there is a `0/1` flow (an edge set `F` satisfying conservation at all
  nodes other than `s, t`) of value at least `h`.  *Proof*: take a maximum flow.  If `t` is
  reachable from `s` in the residual graph, build an augmenting edge set layer by layer along
  the breadth-first layers (`exists_aug`), contradicting maximality.  Otherwise the residually
  reachable set is a cut all of whose outgoing edges are saturated and incoming edges empty, so
  the flow value equals the cut size (`sum_net`).
* `NetworkCoding.pathSystem_of_flow`: in an acyclic network (`tl e < hd e`) a flow of value
  `≥ h` contains `h` edge-disjoint paths from `s` to `t` (a `PathSystem`): match the incoming
  flow edges at every node injectively to outgoing ones, and follow the matchings.
* `NetworkCoding.menger`: Menger's theorem (edge version) for acyclic networks.
* `NetworkCoding.exists_code_of_mincut`: **the network coding theorem.**  If every sink has
  min-cut at least `h` from the source, a linear network code over any coefficient set `S` with
  `#S > #sinks · h · (D + 1)` lets every sink decode all `h` source symbols.

## References

* L. R. Ford and D. R. Fulkerson, *Maximal flow through a network*, Canad. J. Math. 8 (1956).
* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927).
* R. Ahlswede, N. Cai, S.-Y. R. Li and R. W. Yeung, *Network information flow* (2000).
-/

open Finset

namespace NetworkCoding

variable {E : Type*} {tl hd : E → ℕ}

/-- Net outflow of the edge set `G` at node `u`. -/
def net (tl hd : E → ℕ) (G : Finset E) (u : ℕ) : ℤ :=
  #(G.filter fun e => tl e = u) - #(G.filter fun e => hd e = u)

section Flow

theorem card_filter_insert [DecidableEq E] {G : Finset E} {e : E} (he : e ∉ G) (p : E → Prop)
    [DecidablePred p] : (#((insert e G).filter p) : ℤ) = #(G.filter p) + if p e then 1 else 0 := by
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (fun h => he (mem_filter.1 h).1)]; push_cast; ring
  · ring

theorem net_insert [DecidableEq E] {G : Finset E} {e : E} (he : e ∉ G) (u : ℕ) :
    net tl hd (insert e G) u =
      net tl hd G u + (if tl e = u then 1 else 0) - (if hd e = u then 1 else 0) := by
  simp only [net, card_filter_insert he]
  ring

theorem net_erase [DecidableEq E] {G : Finset E} {e : E} (he : e ∈ G) (u : ℕ) :
    net tl hd (G.erase e) u =
      net tl hd G u - (if tl e = u then 1 else 0) + (if hd e = u then 1 else 0) := by
  have := net_insert (tl := tl) (hd := hd) (notMem_erase e G) u
  rw [insert_erase he] at this
  linarith

/-- Toggle the membership of `e` in `G`. -/
def toggle [DecidableEq E] (G : Finset E) (e : E) : Finset E :=
  if e ∈ G then G.erase e else insert e G

theorem mem_toggle_of_ne [DecidableEq E] {G : Finset E} {e e' : E} (h : e' ≠ e) :
    e' ∈ toggle G e ↔ e' ∈ G := by
  unfold toggle
  split_ifs
  · exact ⟨mem_of_mem_erase, mem_erase_of_ne_of_mem h⟩
  · exact ⟨fun h' => (mem_insert.1 h').resolve_left h, mem_insert_of_mem⟩

/-- `e` is an edge of the residual graph of `G` from `v` to `w`. -/
def resid (tl hd : E → ℕ) (G : Finset E) (e : E) (v w : ℕ) : Prop :=
  (e ∉ G ∧ tl e = v ∧ hd e = w) ∨ (e ∈ G ∧ hd e = v ∧ tl e = w)

theorem net_toggle [DecidableEq E] {G : Finset E} {e : E} {v w : ℕ} (hr : resid tl hd G e v w)
    (u : ℕ) :
    net tl hd (toggle G e) u =
      net tl hd G u + (if v = u then 1 else 0) - (if w = u then 1 else 0) := by
  rcases hr with ⟨he, rfl, rfl⟩ | ⟨he, rfl, rfl⟩
  · simp only [toggle, he, ↓reduceIte]
    exact net_insert he u
  · simp only [toggle, he, ↓reduceIte]
    rw [net_erase he]
    ring

theorem resid_iff_of_mem_iff {G G' : Finset E} {e : E} (h : e ∈ G ↔ e ∈ G') {v w : ℕ} :
    resid tl hd G e v w ↔ resid tl hd G' e v w := by
  simp only [resid, h]

/-- Nodes reachable from `s` in the residual graph of `F` in at most `n` steps. -/
def reach (tl hd : E → ℕ) (F : Finset E) (s : ℕ) : ℕ → ℕ → Prop
  | 0, v => v = s
  | n + 1, w => reach tl hd F s n w ∨ ∃ e v, resid tl hd F e v w ∧ reach tl hd F s n v

/-- **Augmenting along breadth-first layers.**  For every node `w` reachable in `n` steps there
is an edge set `G`, differing from `F` only on edges with both ends reachable in `n` steps,
whose net flow is that of `F` plus one unit from `s` to `w`. -/
theorem exists_aug (F : Finset E) (s : ℕ) : ∀ n w, reach tl hd F s n w →
    ∃ G : Finset E, (∀ e, (¬ reach tl hd F s n (tl e) ∨ ¬ reach tl hd F s n (hd e)) →
      (e ∈ G ↔ e ∈ F)) ∧
      ∀ u, net tl hd G u = net tl hd F u + (if s = u then 1 else 0) - (if w = u then 1 else 0)
  | 0, w, hw => by
    have hw : w = s := hw
    subst hw
    exact ⟨F, fun _ _ => Iff.rfl, fun u => by ring⟩
  | n + 1, w, hw => by
    classical
    have weaken : ∀ G : Finset E, (∀ e, (¬ reach tl hd F s n (tl e) ∨
        ¬ reach tl hd F s n (hd e)) → (e ∈ G ↔ e ∈ F)) →
        ∀ e, (¬ reach tl hd F s (n + 1) (tl e) ∨ ¬ reach tl hd F s (n + 1) (hd e)) →
          (e ∈ G ↔ e ∈ F) := fun G hG e he =>
      hG e (he.imp (fun h1 h2 => h1 (Or.inl h2)) (fun h1 h2 => h1 (Or.inl h2)))
    by_cases hwn : reach tl hd F s n w
    · obtain ⟨G, hG, hnet⟩ := exists_aug F s n w hwn
      exact ⟨G, weaken G hG, hnet⟩
    rcases hw with hw | ⟨e, v, hres, hv⟩
    · exact absurd hw hwn
    obtain ⟨G, hG, hnet⟩ := exists_aug F s n v hv
    have hwe : tl e = w ∨ hd e = w := by
      rcases hres with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · exact Or.inr h
      · exact Or.inl h
    have hmem : e ∈ G ↔ e ∈ F := hG e (by
      rcases hwe with h | h
      · exact Or.inl (h ▸ hwn)
      · exact Or.inr (h ▸ hwn))
    have hres' : resid tl hd G e v w := (resid_iff_of_mem_iff hmem).2 hres
    have hvr : reach tl hd F s (n + 1) v := Or.inl hv
    have hwr : reach tl hd F s (n + 1) w := Or.inr ⟨e, v, hres, hv⟩
    have hboth : reach tl hd F s (n + 1) (tl e) ∧ reach tl hd F s (n + 1) (hd e) := by
      rcases hres with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · rw [h1, h2]; exact ⟨hvr, hwr⟩
      · rw [h1, h2]; exact ⟨hwr, hvr⟩
    refine ⟨toggle G e, fun e' he' => ?_, fun u => ?_⟩
    · have hne : e' ≠ e := by
        rintro rfl
        rcases he' with h | h
        · exact h hboth.1
        · exact h hboth.2
      rw [mem_toggle_of_ne hne]
      exact weaken G hG e' he'
    · rw [net_toggle hres', hnet]
      ring

/-- Summing net flows over a vertex set counts the edges leaving it minus those entering it. -/
theorem sum_net (G : Finset E) (U : Finset ℕ) :
    ∑ u ∈ U, net tl hd G u = #(G.filter fun e => tl e ∈ U ∧ hd e ∉ U) -
      #(G.filter fun e => hd e ∈ U ∧ tl e ∉ U) := by
  have hfib : ∀ f : E → ℕ, ∑ u ∈ U, (#(G.filter fun e => f e = u) : ℤ) =
      #(G.filter fun e => f e ∈ U) := by
    intro f
    rw [card_eq_sum_card_fiberwise (s := G.filter fun e => f e ∈ U) (f := f) (t := U)
      (fun e he => (mem_filter.1 he).2)]
    push_cast
    refine sum_congr rfl fun u hu => ?_
    rw [filter_filter]
    congr 2
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hu, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  have hsplit : ∀ p q : E → Prop, ∀ [DecidablePred p] [DecidablePred q],
      #(G.filter p) = #(G.filter fun e => p e ∧ ¬ q e) + #(G.filter fun e => p e ∧ q e) := by
    intro p q _ _
    rw [← card_filter_add_card_filter_not (s := G.filter p) q, filter_filter, filter_filter,
      add_comm]
  simp only [net, sum_sub_distrib, hfib]
  have h1 := hsplit (fun e => tl e ∈ U) (fun e => hd e ∈ U)
  have h2 := hsplit (fun e => hd e ∈ U) (fun e => tl e ∈ U)
  have h3 : (G.filter fun e => tl e ∈ U ∧ hd e ∈ U) = G.filter fun e => hd e ∈ U ∧ tl e ∈ U :=
    by simp only [and_comm]
  rw [h3] at h1
  omega

/-- **Max-flow min-cut** (for unit capacities).  If every cut separating `s` from `t` is
crossed by at least `h` edges, there is a flow of value at least `h`. -/
theorem maxflow_mincut [Fintype E] {s t h : ℕ} (hst : s ≠ t)
    (hcut : ∀ U : Finset ℕ, s ∈ U → t ∉ U → h ≤ #(univ.filter fun e => tl e ∈ U ∧ hd e ∉ U)) :
    ∃ F : Finset E, (∀ u, u ≠ s → u ≠ t → net tl hd F u = 0) ∧ (h : ℤ) ≤ net tl hd F s := by
  classical
  set valid : Finset E → Prop := fun F => ∀ u, u ≠ s → u ≠ t → net tl hd F u = 0
  obtain ⟨F, hFmem, hFmax⟩ := exists_max_image ((univ : Finset E).powerset.filter valid)
    (fun F => net tl hd F s) ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun u _ _ => by simp [net]⟩⟩
  have hFv : valid F := (mem_filter.1 hFmem).2
  refine ⟨F, hFv, ?_⟩
  by_cases hreach : ∃ n, reach tl hd F s n t
  · exfalso
    obtain ⟨n, hn⟩ := hreach
    obtain ⟨G, -, hG⟩ := exists_aug F s n t hn
    have hGv : valid G := fun u hus hut => by
      rw [hG u, hFv u hus hut]
      simp [Ne.symm hus, Ne.symm hut]
    have := hFmax G (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hGv⟩)
    rw [hG s] at this
    simp [hst.symm] at this
  push Not at hreach
  set M := s + univ.sup tl + univ.sup hd + 1
  have htlM : ∀ e, tl e < M := fun e => by
    have := le_sup (f := tl) (mem_univ e); omega
  have hhdM : ∀ e, hd e < M := fun e => by
    have := le_sup (f := hd) (mem_univ e); omega
  set U := (range M).filter fun u => ∃ n, reach tl hd F s n u
  have hmemU : ∀ u, u < M → (u ∈ U ↔ ∃ n, reach tl hd F s n u) := fun u hu => by
    simp [U, hu]
  have hsU : s ∈ U := (hmemU s (by omega)).2 ⟨0, rfl⟩
  have htU : t ∉ U := fun h => by
    obtain ⟨n, hn⟩ := (mem_filter.1 h).2
    exact hreach n hn
  have hout : ∀ e, tl e ∈ U → hd e ∉ U → e ∈ F := by
    intro e h1 h2
    by_contra heF
    obtain ⟨n, hn⟩ := (hmemU _ (htlM e)).1 h1
    exact h2 ((hmemU _ (hhdM e)).2 ⟨n + 1, Or.inr ⟨e, tl e, Or.inl ⟨heF, rfl, rfl⟩, hn⟩⟩)
  have hin : ∀ e, hd e ∈ U → tl e ∉ U → e ∉ F := by
    intro e h1 h2 heF
    obtain ⟨n, hn⟩ := (hmemU _ (hhdM e)).1 h1
    exact h2 ((hmemU _ (htlM e)).2 ⟨n + 1, Or.inr ⟨e, hd e, Or.inr ⟨heF, rfl, rfl⟩, hn⟩⟩)
  have hsum := sum_net (tl := tl) (hd := hd) F U
  rw [sum_eq_single_of_mem s hsU (fun u hu hus => hFv u hus (fun h => htU (h ▸ hu)))] at hsum
  have hF1 : (F.filter fun e => tl e ∈ U ∧ hd e ∉ U) =
      univ.filter fun e => tl e ∈ U ∧ hd e ∉ U := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hout e h.1 h.2, h⟩⟩
  have hF2 : (F.filter fun e => hd e ∈ U ∧ tl e ∉ U) = ∅ := by
    ext e
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    exact fun heF h1 h2 => hin e h1 h2 heF
  rw [hF1, hF2, card_empty, Nat.cast_zero, sub_zero] at hsum
  rw [hsum]
  exact_mod_cast hcut U hsU htU

end Flow

open Classical in
/-- Labels obtained by following predecessors back to a first edge. -/
noncomputable def labOf {h : ℕ} (tl : E → ℕ) (pred : E → Option E)
    (hpred : ∀ e e', pred e = some e' → tl e' < tl e) (fst : Fin h → E) (e : E) :
    Option (Fin h) :=
  match _hp : pred e with
  | none => if hf : ∃ i, fst i = e then some hf.choose else none
  | some e' => labOf tl pred hpred fst e'
termination_by tl e
decreasing_by exact hpred e e' _hp

theorem labOf_of_some {h : ℕ} {pred : E → Option E}
    {hpred : ∀ e e', pred e = some e' → tl e' < tl e} {fst : Fin h → E} {e e' : E}
    (hp : pred e = some e') : labOf tl pred hpred fst e = labOf tl pred hpred fst e' := by
  rw [labOf]
  split <;> simp_all

open Classical in
theorem labOf_of_none {h : ℕ} {pred : E → Option E}
    {hpred : ∀ e e', pred e = some e' → tl e' < tl e} {fst : Fin h → E} {e : E}
    (hp : pred e = none) :
    labOf tl pred hpred fst e = if hf : ∃ i, fst i = e then some hf.choose else none := by
  rw [labOf]
  split <;> simp_all

/-- **Flow decomposition.**  In an acyclic network a flow of value at least `h` contains `h`
edge-disjoint paths from `s` to `t`. -/
theorem pathSystem_of_flow [Finite E] (hlt : ∀ e, tl e < hd e) {s t h : ℕ} (F : Finset E)
    (hF : ∀ u, u ≠ s → u ≠ t → net tl hd F u = 0) (hval : (h : ℤ) ≤ net tl hd F s) :
    Nonempty (PathSystem tl hd s h t) := by
  classical
  have := Fintype.ofFinite E
  set Out : ℕ → Finset E := fun u => F.filter fun e => tl e = u with hOut
  set In : ℕ → Finset E := fun u => F.filter fun e => hd e = u with hIn
  have hnet : ∀ u, net tl hd F u = #(Out u) - #(In u) := fun u => rfl
  have hOs : h ≤ #(Out s) := by have := hval; rw [hnet] at this; omega
  obtain ⟨Fs, hFsOut, hFs⟩ := exists_subset_card_eq hOs
  set fst : Fin h → E := fun i => (Fs.equivFin.symm (Fin.cast hFs.symm i)).val with hfst_def
  have hfst_mem : ∀ i, fst i ∈ Fs := fun i => (Fs.equivFin.symm _).property
  have hfst_inj : Function.Injective fst := fun i j hij =>
    (Fin.cast_inj _).1 (Fs.equivFin.symm.injective (Subtype.ext hij))
  have htl_fst : ∀ i, tl (fst i) = s := fun i => (mem_filter.1 (hFsOut (hfst_mem i))).2
  set Fsu : ℕ → Finset E := fun u => if u = s then Fs else ∅ with hFsu
  have hcard : ∀ u, u ≠ t → #(In u) ≤ #(Out u \ Fsu u) := by
    intro u hut
    by_cases hus : u = s
    · subst hus
      simp only [hFsu, ↓reduceIte]
      rw [card_sdiff_of_subset hFsOut, hFs]
      have := hval; rw [hnet] at this; omega
    · simp only [hFsu, hus, ↓reduceIte, sdiff_empty]
      have := hF u hus hut; rw [hnet] at this; omega
  have hg : ∀ u, ∃ g : E → E, u ≠ t → Set.InjOn g (In u) ∧
      Set.MapsTo g (In u) (Out u \ Fsu u) := by
    intro u
    by_cases hut : u = t
    · exact ⟨id, fun h => absurd hut h⟩
    obtain ⟨emb⟩ : Nonempty (↥(In u) ↪ ↥(Out u \ Fsu u)) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hcard u hut)
    refine ⟨fun e => if he : e ∈ In u then (emb ⟨e, he⟩).val else e, fun _ => ⟨?_, ?_⟩⟩
    · intro a ha b hb hab
      simp only [mem_coe] at ha hb
      have hab' : (emb ⟨a, ha⟩).val = (emb ⟨b, hb⟩).val := by
        simpa only [ha, hb, ↓reduceDIte] using hab
      exact congrArg Subtype.val (emb.injective (Subtype.ext hab'))
    · intro a ha
      simp only [mem_coe] at ha
      simp only [ha, ↓reduceDIte]
      have := (emb ⟨a, ha⟩).property
      rw [mem_sdiff] at this
      exact ⟨mem_coe.2 this.1, fun h' => this.2 (mem_coe.1 h')⟩
  choose g hg using hg
  set pred : E → Option E := fun e' =>
    if hx : tl e' ≠ t ∧ ∃ e ∈ In (tl e'), g (tl e') e = e' then some hx.2.choose else none
    with hpred_def
  have hpred_iff : ∀ e' e, pred e' = some e ↔ tl e' ≠ t ∧ e ∈ In (tl e') ∧ g (tl e') e = e' := by
    intro e' e
    constructor
    · intro hp
      simp only [hpred_def] at hp
      split_ifs at hp with hx
      obtain rfl := Option.some.inj hp
      exact ⟨hx.1, hx.2.choose_spec.1, hx.2.choose_spec.2⟩
    · rintro ⟨h1, h2, h3⟩
      have hx : tl e' ≠ t ∧ ∃ e ∈ In (tl e'), g (tl e') e = e' := ⟨h1, e, h2, h3⟩
      simp only [hpred_def, hx, ne_eq, not_false_eq_true, true_and, ↓reduceDIte,
        Option.some.injEq]
      exact (hg (tl e') h1).1 (mem_coe.2 hx.2.choose_spec.1) (mem_coe.2 h2)
        (hx.2.choose_spec.2.trans h3.symm)
  have hpred_lt : ∀ e' e, pred e' = some e → tl e < tl e' := by
    intro e' e hp
    obtain ⟨-, h2, -⟩ := (hpred_iff e' e).1 hp
    have := (mem_filter.1 h2).2
    rw [← this]
    exact hlt e
  set lab := labOf tl pred hpred_lt fst with hlab
  have hpred_fst : ∀ i, pred (fst i) = none := by
    intro i
    by_contra hne
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨h1, h2, h3⟩ := (hpred_iff _ _).1 he
    rw [htl_fst] at h1 h2 h3
    have := (hg s h1).2 (mem_coe.2 h2)
    rw [h3] at this
    simp only [hFsu, ↓reduceIte, Set.mem_sdiff, mem_coe] at this
    exact this.2 (hfst_mem i)
  have hlab_fst : ∀ i, lab (fst i) = some i := by
    intro i
    have hf : ∃ j, fst j = fst i := ⟨i, rfl⟩
    rw [hlab, labOf_of_none (hpred_fst i)]
    simp only [hf, ↓reduceDIte, Option.some.injEq]
    exact hfst_inj hf.choose_spec
  -- following the matchings from a labelled flow edge reaches `t`
  set M := univ.sup hd + 1
  have hhdM : ∀ e, hd e < M := fun e => Nat.lt_succ_of_le (le_sup (mem_univ e))
  have chain : ∀ k, ∀ e ∈ F, M - hd e = k → ∀ i, lab e = some i →
      ∃ e'', lab e'' = some i ∧ hd e'' = t := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro e heF hk i hi
      by_cases hht : hd e = t
      · exact ⟨e, hi, hht⟩
      have heIn : e ∈ In (hd e) := mem_filter.2 ⟨heF, rfl⟩
      have h1 := (hg (hd e) hht).2 (mem_coe.2 heIn)
      simp only [Set.mem_sdiff, mem_coe] at h1
      have he₁ := mem_filter.1 h1.1
      have hp : pred (g (hd e) e) = some e := by
        refine (hpred_iff _ e).2 ⟨?_, ?_, ?_⟩ <;> rw [he₁.2]
        · exact hht
        · exact heIn
      have hl₁ : lab (g (hd e) e) = some i := (labOf_of_some hp).trans hi
      have := hlt (g (hd e) e)
      have := hhdM (g (hd e) e)
      have := hhdM e
      exact ih (M - hd (g (hd e) e)) (by omega) (g (hd e) e) he₁.1 rfl i hl₁
  have hlst : ∀ i, ∃ e, lab e = some i ∧ hd e = t := fun i =>
    chain _ (fst i) (mem_filter.1 (hFsOut (hfst_mem i))).1 rfl i (hlab_fst i)
  choose lst hlst using hlst
  exact ⟨{
    lab := lab
    pred := pred
    fst := fst
    lst := lst
    lab_fst := hlab_fst
    tl_fst := htl_fst
    pred_fst := hpred_fst
    eq_fst := fun e i hl hp => by
      rw [hlab, labOf_of_none hp] at hl
      split_ifs at hl with hf
      obtain rfl := Option.some.inj hl
      exact hf.choose_spec.symm
    pred_some := fun e e' hp => by
      obtain ⟨-, h2, -⟩ := (hpred_iff e e').1 hp
      exact ⟨(mem_filter.1 h2).2, (labOf_of_some hp).symm⟩
    lab_lst := fun i => (hlst i).1
    hd_lst := fun i => (hlst i).2 }⟩

/-- **Menger's theorem** (edge version, acyclic networks).  If every cut separating `s` from
`t` is crossed by at least `h` edges, there are `h` edge-disjoint paths from `s` to `t`. -/
theorem menger [Fintype E] (hlt : ∀ e, tl e < hd e) {s t h : ℕ} (hst : s ≠ t)
    (hcut : ∀ U : Finset ℕ, s ∈ U → t ∉ U → h ≤ #(univ.filter fun e => tl e ∈ U ∧ hd e ∉ U)) :
    Nonempty (PathSystem tl hd s h t) := by
  classical
  obtain ⟨F, hF, hval⟩ := maxflow_mincut hst hcut
  exact pathSystem_of_flow hlt F hF hval

/-- **The network coding theorem.**  If every sink has min-cut at least `h` from the source,
then over any coefficient set `S` with `#S > #sinks · h · (D + 1)` there is a linear network
code with which every sink decodes all `h` source symbols. -/
theorem exists_code_of_mincut [Fintype E] (hlt : ∀ e, tl e < hd e) {s h : ℕ}
    {F : Type*} [Field F] {ι : Type*} [Fintype ι] (sink : ι → ℕ) (hsink : ∀ τ, sink τ ≠ s)
    (hcut : ∀ τ (U : Finset ℕ), s ∈ U → sink τ ∉ U →
      h ≤ #(univ.filter fun e => tl e ∈ U ∧ hd e ∉ U))
    (S : Finset F) (hS : Fintype.card ι * (h * (univ.sup tl + 1)) < #S) :
    ∃ k : Var E h → F, (∀ v, k v ∈ S) ∧ ∀ τ, ∃ L : Fin h → E, (∀ i, hd (L i) = sink τ) ∧
      ∀ x x' : Fin h → F, (∀ i, sym tl hd s h hlt k x (L i) = sym tl hd s h hlt k x' (L i)) →
        x = x' := by
  classical
  have P : ∀ τ, PathSystem tl hd s h (sink τ) := fun τ =>
    (menger hlt (Ne.symm (hsink τ)) (hcut τ)).some
  obtain ⟨k, hkS, hdet⟩ := exists_code hlt sink P S hS
  exact ⟨k, hkS, fun τ => ⟨(P τ).lst, (P τ).hd_lst, decode hlt k (P τ) (hdet τ)⟩⟩


/-- Behind a cut, every global encoding vector lies in the span of those of the edges leaving
the cut. -/
theorem gv_mem_span_cut [Fintype E] (hlt : ∀ e, tl e < hd e) {s h : ℕ}
    {F : Type*} [Field F] (k : Var E h → F) (U : Finset ℕ) (hs : s ∈ U) (e : E)
    (he : tl e ∉ U) : gv tl hd s h hlt k e ∈ Submodule.span F
      (gv tl hd s h hlt k '' ↑((univ : Finset E).filter fun e => tl e ∈ U ∧ hd e ∉ U)) := by
  induction hn : tl e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    have hes : tl e ≠ s := fun h' => he (h' ▸ hs)
    have hvec : gv tl hd s h hlt k e =
        ∑ e' : {e' : E // hd e' = tl e}, k (Sum.inl (e'.val, e)) • gv tl hd s h hlt k e'.val := by
      funext i
      rw [gv_eq]
      simp only [hes, ↓reduceIte, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hvec]
    refine Submodule.sum_mem _ fun e' _ => Submodule.smul_mem _ _ ?_
    by_cases h' : tl e'.val ∈ U
    · refine Submodule.subset_span ⟨e'.val, mem_coe.2 ?_, rfl⟩
      exact mem_filter.2 ⟨mem_univ _, h', by rw [e'.property]; exact he⟩
    · exact ih (tl e'.val) ((lt_of_lt_of_eq (hlt e'.val) e'.property).trans_eq hn) e'.val h' rfl

/-- **Min-cut is an upper bound.**  If a sink can decode all `h` source symbols from the
symbols on `h` of its incoming edges, every cut separating it from the source is crossed by
at least `h` edges.  Together with `exists_code_of_mincut` this is the max-flow min-cut theorem
for linear network coding. -/
theorem mincut_of_decodable [Fintype E] (hlt : ∀ e, tl e < hd e) {s h : ℕ} {F : Type*}
    [Field F] (k : Var E h → F) {t : ℕ} (L : Fin h → E) (hL : ∀ i, hd (L i) = t)
    (hdet : (Matrix.of fun i j => gv tl hd s h hlt k (L i) j).det ≠ 0) (U : Finset ℕ)
    (hs : s ∈ U) (ht : t ∉ U) : h ≤ #(univ.filter fun e => tl e ∈ U ∧ hd e ∉ U) := by
  classical
  set C := (univ : Finset E).filter fun e => tl e ∈ U ∧ hd e ∉ U
  have hind := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hrange : Set.range (fun i => (Matrix.of fun i j => gv tl hd s h hlt k (L i) j) i) ≤
      Submodule.span F ((C.image (gv tl hd s h hlt k) : Finset (Fin h → F)) : Set (Fin h → F)) := by
    rintro _ ⟨i, rfl⟩
    change gv tl hd s h hlt k (L i) ∈ _
    by_cases hi : tl (L i) ∈ U
    · exact Submodule.subset_span (mem_coe.2 (mem_image_of_mem _
        (mem_filter.2 ⟨mem_univ _, hi, (hL i).symm ▸ ht⟩)))
    · rw [coe_image]
      exact gv_mem_span_cut hlt k U hs (L i) hi
  have := linearIndependent_le_span' _ hind _ hrange
  have h2 : (h : Cardinal.{u_2}) ≤ (#(C.image (gv tl hd s h hlt k)) : Cardinal.{u_2}) := by
    simpa using this
  exact (Nat.cast_le.1 h2).trans card_image_le

end NetworkCoding
