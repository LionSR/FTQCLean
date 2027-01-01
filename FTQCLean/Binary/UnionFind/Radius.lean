/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.ClusterRadius
import FTQCLean.Binary.UnionFind.CycleGeneration
import FTQCLean.Binary.UnionFind.Rounds

/-!
# The union-find decoder corrects `t` erasures and `s` errors when `t + 2s < d`

Theorem 1 of Delfosse–Nickerson (arXiv:1709.06218v3): `uf_corrects`. The printed proof bounds the
diameter of a grown cluster by `t + 2s` edges, which does not suffice
(`docs/paper-gaps/dn_cluster_diameter.tex`). The proof here bounds the *radius* of a cluster by
`t + 2s` half-edges, and this does.

1. **Charges.** Every erased edge has charge one, and so does every half-edge of the error outside
   the erasure. In each round an odd cluster grows a half-edge of the error
   (`exists_ungrown_of_isOdd`) and takes its charge.
2. **No charge is taken twice.** Two odd clusters never grow the same half-edge in one round
   (`PhaseInv.not_both_isOdd`). After an even number of rounds an odd cluster contains no edge that
   is grown only by half, and after an odd number of rounds all half-edges at its vertices are grown
   (`PhaseInv`). So the clusters at the two ends of a half-edge that is not grown are not both odd.
3. **Radius.** A round increases the radius of an odd cluster by one, and the radius of a fused
   cluster is at most the sum of the radii (`ClusterRadius.RadiusLE.of_le`). So the radius of a
   cluster is at most its charge, and the total charge is at most `t + 2s` (`exists_radiusLE`).
   The half-edges of the error that are never grown are added at the end, with their charges.
4. **Short cycles.** A cluster of radius `ρ` half-edges has fundamental cycles of at most
   `2ρ + 1` half-edges, and a cycle has an even number of half-edges. So for `ρ < d` they have fewer
   than `d` edges and are stabilizers (`mem_of_radiusLE`).

The graph is arbitrary, and it may have open vertices; the source states the theorem for the torus.
-/

open Finset Peeling ClusterRadius

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} {σ : V → F2} {H H' : Finset (E × Bool)}

/-! ### Reachability of odd clusters -/

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem halfGraph_mono (h : H ⊆ H') : halfGraph ends H ≤ halfGraph ends H' :=
  fun _ _ ⟨i, hi, hpq⟩ => ⟨i, h hi, hpq⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem IsOdd.of_reachable {p q : V ⊕ E} (h : IsOdd ends O H σ p)
    (hpq : (halfGraph ends H).Reachable p q) : IsOdd ends O H σ q := by
  classical
  refine ⟨fun v hv => h.1 v (hpq.trans hv), ?_⟩
  rw [← h.2]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simpa using ⟨hpq.trans, hpq.symm.trans⟩

omit [DecidableEq V] in
theorem mem_grow {h : E × Bool} : h ∈ grow ends O σ H ↔
    h ∈ H ∨ IsOdd ends O H σ (.inl (endOf ends h)) ∨ IsOdd ends O H σ (.inr h.1) := by
  classical
  simp only [grow, mem_union, mem_filter, mem_univ, true_and]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨p, hp, h1 | h1⟩
    · exact Or.inl (hp.of_reachable h1)
    · exact Or.inr (hp.of_reachable h1)
  · rintro (h1 | h1)
    · exact ⟨_, h1, Or.inl (.refl _)⟩
    · exact ⟨_, h1, Or.inr (.refl _)⟩

omit [DecidableEq V] in
/-- A new link joins the two ends of a half-edge that was not grown, and one of them is in an odd
cluster. -/
theorem adj_grow {x y : V ⊕ E} (h : (halfGraph ends (grow ends O σ H)).Adj x y) :
    (halfGraph ends H).Adj x y ∨ ∃ i ∉ H, ((x = .inl (endOf ends i) ∧ y = .inr i.1) ∨
      (y = .inl (endOf ends i) ∧ x = .inr i.1)) ∧ (IsOdd ends O H σ x ∨ IsOdd ends O H σ y) := by
  obtain ⟨i, hi, hxy⟩ := h
  by_cases hiH : i ∈ H
  · exact Or.inl ⟨i, hiH, hxy⟩
  refine Or.inr ⟨i, hiH, hxy, ?_⟩
  have := (mem_grow.1 hi).resolve_left hiH
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact this.symm

/-! ### The phase of the growth -/

variable (ends) in
/-- All half-edges at the node `x` are grown. -/
def Full (H : Finset (E × Bool)) (x : V ⊕ E) : Prop :=
  ∀ i : E × Bool, (x = .inl (endOf ends i) ∨ x = .inr i.1) → i ∈ H

variable (ends) in
/-- In the cluster of `p`, the midpoints (`b = true`) or the vertices (`b = false`) are full. -/
def Phase (H : Finset (E × Bool)) (b : Bool) (p : V ⊕ E) : Prop :=
  ∀ y, (halfGraph ends H).Reachable p y → y.isRight = b → Full ends H y

variable (ends O σ) in
/-- Every cluster has full midpoints or full vertices, and `b` tells which of the two holds for the
odd clusters. -/
def PhaseInv (H : Finset (E × Bool)) (b : Bool) : Prop :=
  (∀ p, ∃ b', Phase ends H b' p) ∧ ∀ p, IsOdd ends O H σ p → Phase ends H b p

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **Two odd clusters never grow the same half-edge.** -/
theorem PhaseInv.not_both_isOdd {b : Bool} (h : PhaseInv ends O σ H b) {i : E × Bool} (hi : i ∉ H)
    (h1 : IsOdd ends O H σ (.inl (endOf ends i))) : ¬ IsOdd ends O H σ (.inr i.1) := by
  intro h2
  cases b with
  | false => exact hi (h.2 _ h1 _ (.refl _) rfl i (Or.inl rfl))
  | true => exact hi (h.2 _ h2 _ (.refl _) rfl i (Or.inr rfl))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In a cluster with a node at a half-edge that is not grown, the nodes of the other kind are
full. -/
theorem Phase.eq_not {b : Bool} {p q : V ⊕ E} (h : Phase ends H b p)
    (hq : (halfGraph ends H).Reachable p q) {i : E × Bool} (hi : i ∉ H)
    (hqi : q = .inl (endOf ends i) ∨ q = .inr i.1) : b = !q.isRight := by
  by_contra hb
  exact hi (h q hq (by cases b <;> cases h : q.isRight <;> simp_all) i hqi)

omit [DecidableEq V] in
/-- One round changes the phase. -/
theorem PhaseInv.grow {b : Bool} (h : PhaseInv ends O σ H b) :
    PhaseInv ends O σ (grow ends O σ H) (!b) := by
  classical
  set G := halfGraph ends H
  set G' := halfGraph ends (UnionFind.grow ends O σ H)
  have hle : G ≤ G' := halfGraph_mono (subset_grow σ H)
  have hfull : ∀ {y}, Full ends H y → Full ends (UnionFind.grow ends O σ H) y :=
    fun hy i hi => subset_grow σ H (hy i hi)
  -- a cluster that contains an odd cluster is odd or was touched by one
  have htouch : ∀ {y o}, G'.Reachable y o → IsOdd ends O H σ o → IsOdd ends O H σ y ∨
      ∃ q x, G.Reachable y q ∧ IsOdd ends O H σ x ∧ ∃ i ∉ H,
        (x = .inl (endOf ends i) ∧ q = .inr i.1) ∨ (q = .inl (endOf ends i) ∧ x = .inr i.1) := by
    rintro y o ⟨w⟩ ho
    induction w with
    | nil => exact Or.inl ho
    | @cons y z o hadj w ih =>
      rcases adj_grow hadj with hG | ⟨i, hi, hyz, hy | hz⟩
      · rcases ih ho with hz | ⟨q, x, hq, hx⟩
        · exact Or.inl (hz.of_reachable hG.symm.reachable)
        · exact Or.inr ⟨q, x, hG.reachable.trans hq, hx⟩
      · exact Or.inl hy
      · exact Or.inr ⟨y, z, .refl _, hz, i, hi, hyz.symm⟩
  have key : ∀ p, Phase ends (UnionFind.grow ends O σ H) (!b) p ∨
      ((∃ b', Phase ends (UnionFind.grow ends O σ H) b' p) ∧
        ¬ IsOdd ends O (UnionFind.grow ends O σ H) σ p) := by
    intro p
    by_cases hex : ∃ o, G'.Reachable p o ∧ IsOdd ends O H σ o
    · obtain ⟨o, hpo, ho⟩ := hex
      refine Or.inl fun y hy hyb => ?_
      rcases htouch (hy.symm.trans hpo) ho with hodd | ⟨q, x, hq, hx, i, hi, hxq⟩
      · rintro i (rfl | rfl)
        · exact mem_grow.2 (Or.inr (Or.inl hodd))
        · exact mem_grow.2 (Or.inr (Or.inr hodd))
      · obtain ⟨b', hb'⟩ := h.1 y
        have h1 := hb'.eq_not hq hi (by tauto)
        have h2 := (h.2 x hx).eq_not (.refl _) hi (by tauto)
        have h3 : b' = !b := by
          rcases hxq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
        exact hfull (hb' y (.refl _) (by rw [hyb, h3]))
    · push Not at hex
      have hsame : ∀ {x y}, G'.Reachable x y → G'.Reachable p x → G.Reachable x y := by
        rintro x y ⟨w⟩ hx
        induction w with
        | nil => rfl
        | @cons x z y hadj w ih =>
          have hz := hx.trans hadj.reachable
          rcases adj_grow hadj with hG | ⟨-, -, -, ho | ho⟩
          · exact hG.reachable.trans (ih hz)
          · exact absurd ho (hex _ hx)
          · exact absurd ho (hex _ hz)
      obtain ⟨b', hb'⟩ := h.1 p
      refine Or.inr ⟨⟨b', fun y hy hyb => hfull (hb' y (hsame hy (.refl _)) hyb)⟩, fun hodd => ?_⟩
      refine hex p (.refl _) ⟨fun v hv => hodd.1 v (hv.mono hle), ?_⟩
      rw [← hodd.2]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simpa using ⟨fun hv => hv.mono hle, fun hv => hsame hv (.refl _)⟩
  exact ⟨fun p => (key p).elim (fun h => ⟨_, h⟩) (·.1),
    fun p hp => (key p).resolve_right fun h => h.2 hp⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- At the start, only whole edges are grown. -/
theorem phaseInv_initHalves (ε : Finset E) : PhaseInv ends O σ (initHalves ε) true := by
  classical
  have hmid : ∀ {e : E} {y}, (halfGraph ends (initHalves ε)).Adj (.inr e) y → e ∈ ε := by
    rintro e y ⟨i, hi, ⟨h, -⟩ | ⟨-, h⟩⟩
    · cases h
    · cases h
      exact (Finset.mem_product.1 hi).1
  have key : ∀ p, Phase ends (initHalves ε) true p ∨ (Phase ends (initHalves ε) false p ∧
      ¬ IsOdd ends O (initHalves ε) σ p) := by
    intro p
    by_cases hp : ∃ e ∉ ε, p = .inr e
    · obtain ⟨e, he, rfl⟩ := hp
      have hiso : ∀ y, (halfGraph ends (initHalves ε)).Reachable (.inr e) y → y = .inr e := by
        rintro y ⟨w⟩
        cases w with
        | nil => rfl
        | cons hadj w => exact absurd (hmid hadj) he
      refine Or.inr ⟨fun y hy hyb => ?_, fun hodd => ?_⟩
      · rw [hiso y hy] at hyb
        cases hyb
      · have h2 := hodd.2
        rw [Finset.sum_eq_zero fun v hv => by cases hiso _ (mem_filter.1 hv).2] at h2
        exact zero_ne_one h2
    · push Not at hp
      refine Or.inl fun y hy hyb => ?_
      obtain ⟨e, rfl⟩ := Sum.isRight_iff.1 hyb
      have he : e ∈ ε := by
        obtain ⟨w⟩ := hy.symm
        cases w with
        | nil => exact not_not.1 fun h => hp e h rfl
        | cons hadj w => exact hmid hadj
      rintro i (h | h) <;> cases h
      exact Finset.mem_product.2 ⟨he, mem_univ _⟩
  exact ⟨fun p => (key p).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.1⟩,
    fun p hp => (key p).resolve_right fun h => h.2 hp⟩

/-! ### The radius of the clusters -/

omit [DecidableEq V] [DecidableEq E] in
/-- Put one unit of mass at the node `g i` for every `i ∈ T`. -/
theorem exists_charge {m : V ⊕ E → ℕ} (h : RadiusLE (halfGraph ends H) m ∅)
    (T : Finset (E × Bool)) (g : E × Bool → V ⊕ E) {A : Set (V ⊕ E)}
    (hA : ∀ a ∈ A, ∃ i ∈ T, (halfGraph ends H).Reachable a (g i)) :
    ∃ m', RadiusLE (halfGraph ends H) m' A ∧ ∑ x, m' x = ∑ x, m x + #T := by
  classical
  refine ⟨fun x => m x + #(T.filter (g · = x)), h.charge (fun x => Nat.le_add_right _ _) ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, hai⟩ := hA a ha
    have : 0 < #(T.filter (g · = g i)) := card_pos.2 ⟨i, mem_filter.2 ⟨hi, rfl⟩⟩
    exact ⟨_, hai, by omega⟩
  · rw [Finset.sum_add_distrib, Finset.card_eq_sum_card_fiberwise (f := g) (t := univ)
      fun x _ => mem_univ (g x)]

variable [DecidablePred O]

/-- **The radius of the clusters after the growth.** With `t` erased edges and `s` edges of the
error `z` outside the erasure, the clusters have radius at most their charge, and the total charge
is at most `t + 2s`, less the number of half-edges of the error that are not grown. -/
theorem exists_radiusLE {z : E → F2} (hσ : relBd ends O z = σ) (ε : Finset E) :
    ∃ m, RadiusLE (halfGraph ends (finalHalves ends O σ ε)) m ∅ ∧
      ∑ x, m x + #(ungrown z (finalHalves ends O σ ε)) ≤ #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) := by
  classical
  suffices ∀ n, (∃ b, PhaseInv ends O σ ((grow ends O σ)^[n] (initHalves ε)) b) ∧
      ∃ m, RadiusLE (halfGraph ends ((grow ends O σ)^[n] (initHalves ε))) m ∅ ∧
        ∑ x, m x + #(ungrown z ((grow ends O σ)^[n] (initHalves ε))) ≤
          #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) from (this _).2
  intro n
  induction n with
  | zero =>
    refine ⟨⟨true, phaseInv_initHalves ε⟩, Sum.elim 0 (fun e => if e ∈ ε then 1 else 0), ?_, ?_⟩
    · refine (RadiusLE.of_le (G := ⊥) (A := {x | ∃ e ∈ ε, x = .inr e}) ?_ bot_le ?_).empty
      · intro p
        refine ⟨p, .refl _, fun q hq => ?_⟩
        obtain rfl := SimpleGraph.reachable_bot.1 hq
        rw [SimpleGraph.dist_self, zero_add]
        split_ifs with hp
        · obtain ⟨e, he, rfl⟩ := hp
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (mem_filter.2 ⟨mem_univ (Sum.inr e), .refl _⟩))
          simp [he]
        · exact Nat.zero_le _
      · rintro u v ⟨i, hi, ⟨-, h⟩ | ⟨-, h⟩⟩ -
        · exact Or.inr ⟨_, (mem_product.1 hi).1, h⟩
        · exact Or.inl ⟨_, (mem_product.1 hi).1, h⟩
    · have := card_ungrown_initHalves_le z ε
      simpa [Fintype.sum_sum_type] using this
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (grow ends O σ)^[n] (initHalves ε) = H at ih
    obtain ⟨⟨b, hb⟩, m, hm, hcard⟩ := ih
    refine ⟨⟨_, hb.grow⟩, ?_⟩
    obtain ⟨m', hm', hsum⟩ := exists_charge hm (ungrown z H \ ungrown z (grow ends O σ H))
      (fun i => if IsOdd ends O H σ (.inl (endOf ends i)) then .inl (endOf ends i) else .inr i.1)
      (A := {x | IsOdd ends O H σ x}) (by
        intro a ha
        obtain ⟨i, hz, hi, hr⟩ := exists_ungrown_of_isOdd hσ ha
        have hodd := hr.imp (IsOdd.of_reachable ha) (IsOdd.of_reachable ha)
        refine ⟨i, ?_, ?_⟩
        · have : i ∈ grow ends O σ H := mem_grow.2 (Or.inr hodd)
          simp [ungrown, hz, hi, this]
        · split_ifs with h1
          · exact hr.resolve_right fun h2 => hb.not_both_isOdd hi h1 (IsOdd.of_reachable ha h2)
          · exact hr.resolve_left fun h2 => h1 (IsOdd.of_reachable ha h2))
    refine ⟨m', (hm'.of_le (halfGraph_mono (subset_grow σ H)) fun u v huv hn => ?_).empty, ?_⟩
    · obtain ⟨-, -, -, h⟩ := (adj_grow huv).resolve_left hn
      exact h
    · have := Finset.card_sdiff_add_card_eq_card
        (show ungrown z (grow ends O σ H) ⊆ ungrown z H from
          Finset.sdiff_subset_sdiff (subset_refl _) (subset_grow σ H))
      omega

/-! ### Small radius in half-edges -/

/-- Twice every edge: the vector on the half-edges. -/
def double : (E → F2) →ₗ[F2] (E × Bool → F2) := LinearMap.funLeft F2 F2 Prod.fst

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem graph_eq_halfGraph (H : Finset (E × Bool)) :
    LabelledCycles.graph (fun i : E × Bool => ((.inl (endOf ends i), .inr i.1) : (V ⊕ E) × (V ⊕ E)))
      H = halfGraph ends H := by
  ext u v
  simp only [LabelledCycles.graph, LabelledCycles.footprint, halfGraph, Sym2.eq_iff]
  constructor
  · rintro ⟨-, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨by simp, i, hi, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by simp, i, hi, Or.inr ⟨rfl, rfl⟩⟩

omit [DecidableEq E] in
/-- **Relative cycles in clusters of small radius are stabilizers.** Let every relative cycle of
weight below `d` lie in `S`. If the clusters of the half-edges `H` have radius less than `d`
half-edges, every relative cycle on edges with both halves in `H` lies in `S`. -/
theorem mem_of_radiusLE {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {m : V ⊕ E → ℕ} (hm : RadiusLE (halfGraph ends H) m ∅) (hmd : ∑ x, m x < d)
    {w : E → F2} (hw : ∀ e, w e ≠ 0 → ∀ b, (e, b) ∈ H) (hw0 : relBd ends O w = 0) : w ∈ S := by
  classical
  set ends' : E × Bool → (V ⊕ E) × (V ⊕ E) := fun i => (.inl (endOf ends i), .inr i.1)
  set O' : V ⊕ E → Prop := Sum.elim O fun _ => False
  -- the boundary of a doubled vector
  have hbdV : ∀ (w : E → F2) v, bd ends' (double w) (.inl v) = bd ends w v := by
    intro w v
    simp only [bd_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h : ∀ u, EndpointPairing.mark (.inl u) (.inr e : V ⊕ E) (.inl v) =
        (Pi.single u 1 : V → F2) v := fun u => by
      simp [EndpointPairing.mark, Pi.single_apply]
    change w e * EndpointPairing.mark (.inl (ends e).2) (.inr e : V ⊕ E) (.inl v) +
      w e * EndpointPairing.mark (.inl (ends e).1) (.inr e : V ⊕ E) (.inl v) = _
    rw [h, h, ← mul_add, add_comm]
    rfl
  have hbdE : ∀ (w' : E × Bool → F2) e, bd ends' w' (.inr e) = w' (e, true) + w' (e, false) := by
    intro w' e
    simp only [bd_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_eq_single e]
    · simp [ends', EndpointPairing.mark]
    · intro f _ hf
      simp [ends', EndpointPairing.mark, hf.symm]
    · exact fun h => absurd (mem_univ e) h
  have hdbl : relBd ends' O' (double w) = 0 := by
    refine relBd_eq_zero_of fun x hx => ?_
    cases x with
    | inl v =>
      have := congrFun hw0 v
      rw [relBd_eq_ite, ite_eq_right (show ¬ O v from hx)] at this
      rw [hbdV, this]
      rfl
    | inr e =>
      rw [hbdE]
      exact F2.add_self _
  have hd' : ∀ w', relBd ends' O' w' = 0 → hammingNorm w' < 2 * d → w' ∈ S.map double := by
    intro w' h0 hlt
    have hw' : double (fun e => w' (e, false)) = w' := by
      funext ⟨e, b⟩
      have h1 := congrFun h0 (.inr e)
      rw [relBd_eq_ite, ite_eq_right (show ¬ O' (.inr e) from id), hbdE] at h1
      have h2 : w' (e, true) = w' (e, false) := by
        rw [← add_zero (w' (e, true)), ← F2.add_self (w' (e, false)), ← add_assoc, h1]
        exact zero_add _
      cases b
      · rfl
      · exact h2.symm
    refine ⟨_, hd _ ?_ ?_, hw'⟩
    · refine relBd_eq_zero_of fun v hv => ?_
      have h1 := congrFun h0 (.inl v)
      rwa [relBd_eq_ite, ite_eq_right (show ¬ O' (.inl v) from hv), ← hw', hbdV] at h1
    · have : hammingNorm w' = 2 * #(univ.filter fun e => w' (e, false) ≠ 0) := by
        have hprod : univ.filter (fun i => w' i ≠ 0) =
            (univ.filter fun e => w' (e, false) ≠ 0) ×ˢ (univ : Finset Bool) := by
          ext ⟨e, b⟩
          have : w' (e, b) = w' (e, false) := (congrFun hw' (e, b)).symm
          simp [this]
        unfold hammingNorm
        rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
      omega
  choose c hc hdist using fun K : (halfGraph ends H).ConnectedComponent =>
    hm.dist_le K.exists_rep.choose
  have hrep : ∀ x, (halfGraph ends H).Reachable
      ((halfGraph ends H).connectedComponentMk x).exists_rep.choose x := fun x =>
    SimpleGraph.ConnectedComponent.exact
      ((halfGraph ends H).connectedComponentMk x).exists_rep.choose_spec
  have hD : ∀ x, (halfGraph ends H).dist (c ((halfGraph ends H).connectedComponentMk x)) x < d :=
    fun x => (hdist _ x (hrep x)).trans_lt hmd
  have hmem : double w ∈ S.map double := by
    refine mem_of_dist (ends := ends') (O := O') (D := H) hd'
      (fun x => c ((halfGraph ends H).connectedComponentMk x)) ?_ ?_ ?_ ?_ ?_ hdbl
    · intro x
      rw [graph_eq_halfGraph]
      exact (hc _).symm.trans (hrep x)
    · intro i hi
      exact congrArg c (SimpleGraph.ConnectedComponent.sound (adj_of_mem hi).reachable)
    · intro i _
      rw [graph_eq_halfGraph]
      have h1 := hD (ends' i).1
      have h2 := hD (ends' i).2
      omega
    · intro o o' _ _ _
      rw [graph_eq_halfGraph]
      have h1 := hD o
      have h2 := hD o'
      omega
    · rintro ⟨e, b⟩ he
      exact not_not.1 fun h => he (hw e h b)
  obtain ⟨u, hu, huw⟩ := hmem
  have : u = w := by
    funext e
    exact congrFun huw (e, false)
  exact this ▸ hu

/-! ### Theorem 1 -/

/-- **Theorem 1 of Delfosse–Nickerson.** If `t + 2s < d`, the union-find decoder corrects every
combination of `t` erased edges and `s` errors outside the erasure. Here `d` is given by its
meaning: every relative cycle of weight less than `d` lies in the stabilizer space `S`. The error
`z` is arbitrary on the erasure `ε`. Every complete run of the peeling loop on a spanning relative
forest of the grown erasure returns a correction `C` with `z + C ∈ S`. -/
theorem uf_corrects {z : E → F2} {ε F : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hts : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < d)
    (hF : IsForest ends O F) (hs : Spans ends O (ufErasure ends O (relBd ends O z) ε) F)
    {σ' : V → F2} {C : E → F2} (hrun : Run ends O (F, relBd ends O z, 0) (∅, σ', C)) :
    z + C ∈ S := by
  classical
  obtain ⟨m, hm, hcard⟩ := exists_radiusLE (ends := ends) (O := O) (z := z) rfl ε
  set H := finalHalves ends O (relBd ends O z) ε
  -- add the half-edges of the error that are not grown
  obtain ⟨m', hm', hsum⟩ := exists_charge hm (ungrown z H) (fun i => .inl (endOf ends i))
    (A := {x | ∃ i ∈ ungrown z H, (halfGraph ends H).Reachable x (.inl (endOf ends i))})
    fun _ h => h
  have hm'' : RadiusLE (halfGraph ends (H ∪ ungrown z H)) m' ∅ := by
    refine (hm'.of_le (halfGraph_mono Finset.subset_union_left) ?_).empty
    rintro u v ⟨i, hi, huv⟩ hn
    have hi' : i ∈ ungrown z H := (mem_union.1 hi).resolve_left fun h => hn ⟨i, h, huv⟩
    rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨i, hi', .refl _⟩
    · exact Or.inr ⟨i, hi', .refl _⟩
  refine uf_corrects_of hF hs (fun w hw hw0 => mem_of_radiusLE hd hm'' (by omega) ?_ hw0) hrun
  intro e he b
  have he' : e ∈ ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0) :=
    not_not.1 fun h => he (hw e h)
  by_cases hb : (e, b) ∈ H
  · exact mem_union_left _ hb
  refine mem_union_right _ ?_
  rcases mem_union.1 he' with h | h
  · have := (mem_filter.1 h).2
    cases b
    · exact absurd this.1 hb
    · exact absurd this.2 hb
  · simp only [ungrown, mem_sdiff, mem_product, mem_univ, and_true]
    exact ⟨h, hb⟩

/-- **Theorem 1 of Delfosse–Nickerson for `s = 0`:** an error inside an erasure of fewer than `d`
edges is corrected. -/
theorem uf_corrects_erasure {z : E → F2} {ε F : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hz : z ∈ supp ε) (ht : ε.card < d)
    (hF : IsForest ends O F) (hs : Spans ends O (ufErasure ends O (relBd ends O z) ε) F)
    {σ' : V → F2} {C : E → F2} (hrun : Run ends O (F, relBd ends O z, 0) (∅, σ', C)) :
    z + C ∈ S := by
  refine uf_corrects hd ?_ hF hs hrun
  have : univ.filter (z · ≠ 0) \ ε = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro e he
    exact not_not.1 fun h => (mem_filter.1 he).2 (hz e h)
  rw [this]
  simpa using ht

end UnionFind
