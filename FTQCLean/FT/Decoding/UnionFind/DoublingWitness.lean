/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.DoublingGrowth
import FTQCLean.FT.Decoding.UnionFind.Tail

/-!
# Witnesses for union-find with doubling growth

For the process of `FTQCLean/Binary/UnionFind/DoublingGrowth.lean` on a graph without open vertices:

* `exists_witness_of_active`: if a cluster is active at the beginning of the stage `j`, there is a
  connected set of edges with at least `2^j / 14` faults, at least `1/29` of its edges.
* `exists_witness_of_path`: a path of `ℓ` edges in the growth forest lies in a connected set of
  edges, at least `(#T - 1) / 57` of them faults.
* `exists_witness_of_fail`: if a correction inside the final erasure leaves a residual error outside
  the stabilizer space and every cycle outside this space has weight at least `d ≥ 2`, there is a
  connected set of at least `d` edges, at least `1/58` of them faults.

So below a constant rate the failure probability is `exp(-Ω(d))`, as for the growth in single
rounds, while the number of stages, in which the parities of the clusters are computed, is
`O(log log n)` with high probability.
-/

open Finset Peeling

namespace UnionFind.Doubling

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {σ : V → F2} {ε : Finset E}

/-! ### The final erasure -/

omit [DecidableEq V] [DecidablePred O] in
/-- Without active clusters the process stops. -/
theorem grown_eq_of_inactive {j : ℕ}
    (h : ∀ v, ¬ IsActive O σ (cluster ends (grown ends O σ ε (start j)) v)) {t : ℕ}
    (ht : start j ≤ t) : grown ends O σ ε t = grown ends O σ ε (start j) ∧
      base ends O σ ε t = grown ends O σ ε (start j) := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨rfl, base_start j⟩
  | succ t _ ih =>
    have h1 : grown ends O σ ε (t + 1) = grown ends O σ ε (start j) := by
      rw [grown_succ, ih.1, ih.2]
      ext e
      simp only [expand, mem_union, mem_filter, mem_univ, true_and]
      refine or_iff_left ?_
      rintro (⟨a, -, ha⟩ | ⟨a, -, ha⟩) <;> exact h a ha
    refine ⟨h1, ?_⟩
    change (if (t + 2).isPowerOfTwo then grown ends O σ ε (t + 1) else base ends O σ ε t) = _
    split_ifs
    · exact h1
    · exact ih.2

/-- As long as some cluster is active, a stage grows a new edge. -/
theorem card_grown_lt (hO : ∀ v, ¬ O v) {z : E → F2} (hz : relBd ends O z = σ) {j : ℕ} {v : V}
    (hv : IsActive O σ (cluster ends (grown ends O σ ε (start j)) v)) :
    #(grown ends O σ ε (start j)) < #(grown ends O σ ε (start (j + 1))) := by
  have h1 : ∑ w ∈ cluster ends (grown ends O σ ε (start j)) v, relBd ends O z w = 1 := by
    rw [hz]; exact hv.2
  rw [sum_relBd_eq fun w _ => hO w] at h1
  obtain ⟨e, he, -⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have hcr := (mem_filter.1 he).2
  have hhot : Hot ends O σ (base ends O σ ε (start j)) (grown ends O σ ε (start j)) v :=
    ⟨v, self_mem_cluster _ v, by rw [base_start]; exact hv⟩
  have h2 := mem_grown_of_crosses hhot hcr
  have hle : start j + 1 ≤ start (j + 1) := by
    rw [start_succ]; exact Nat.add_le_add_left Nat.one_le_two_pow _
  refine card_lt_card ⟨grown_mono (by omega), fun hsub => ?_⟩
  exact not_crosses_of_mem (hsub (grown_mono hle h2)) v hcr

/-- After at most `|E|` stages no cluster is active. -/
theorem exists_inactive (hO : ∀ v, ¬ O v) {z : E → F2} (hz : relBd ends O z = σ)
    (ε : Finset E) : ∃ j ≤ Fintype.card E,
      ∀ v, ¬ IsActive O σ (cluster ends (grown ends O σ ε (start j)) v) := by
  by_contra hno
  push Not at hno
  have h1 : ∀ j ≤ Fintype.card E + 1, j ≤ #(grown ends O σ ε (start j)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      obtain ⟨v, hv⟩ := hno j (by omega)
      exact lt_of_le_of_lt (ih (by omega)) (card_grown_lt hO hz hv)
  have h2 := h1 _ le_rfl
  have h3 := card_le_univ (grown ends O σ ε (start (Fintype.card E + 1)))
  omega

variable (ends O σ ε) in
/-- The number of stages until no cluster is active. -/
noncomputable def stages : ℕ :=
  sInf {j | ∀ v, ¬ IsActive O σ (cluster ends (grown ends O σ ε (start j)) v)}

variable (ends O σ ε) in
/-- The final erasure. -/
noncomputable def final : Finset E := grown ends O σ ε (start (stages ends O σ ε))

theorem stages_spec (hO : ∀ v, ¬ O v) {z : E → F2} (hz : relBd ends O z = σ) (v : V) :
    ¬ IsActive O σ (cluster ends (final ends O σ ε) v) := by
  obtain ⟨j, -, hj⟩ := exists_inactive hO hz ε
  exact Nat.sInf_mem (s := {j | ∀ v, ¬ IsActive O σ (cluster ends
    (grown ends O σ ε (start j)) v)}) ⟨j, hj⟩ v

theorem grown_eq_final (hO : ∀ v, ¬ O v) {z : E → F2} (hz : relBd ends O z = σ) {t : ℕ}
    (ht : start (stages ends O σ ε) ≤ t) : grown ends O σ ε t = final ends O σ ε :=
  (grown_eq_of_inactive (stages_spec hO hz) ht).1

theorem stages_le (hO : ∀ v, ¬ O v) {z : E → F2} (hz : relBd ends O z = σ) (ε : Finset E) :
    stages ends O σ ε ≤ Fintype.card E := by
  obtain ⟨j, hj, h⟩ := exists_inactive hO hz ε
  exact (Nat.sInf_le h).trans hj

/-- The growth forest and a correction in it. -/
theorem exists_forest (hO : ∀ v, ¬ O v) (z : E → F2) (ε : Finset E) :
    ∃ F, IsForest ends O F ∧ F ⊆ final ends O (relBd ends O z) ε ∧
      (∀ t, Spans ends O (grown ends O (relBd ends O z) ε t)
        (F ∩ grown ends O (relBd ends O z) ε t)) ∧
      (∀ c ∈ supp (final ends O (relBd ends O z) ε),
        ∃ a ∈ supp F, relBd ends O a = relBd ends O c) ∧
      ∃ C ∈ supp F, relBd ends O C = relBd ends O z := by
  set T := start (stages ends O (relBd ends O z) ε) with hT
  obtain ⟨F, hFK, hF, hs⟩ := exists_forest_spans_all (ends := ends) (O := O)
    (grown_mono (ends := ends) (O := O) (σ := relBd ends O z) (ε := ε)) T
  have hreal : ∀ c ∈ supp (final ends O (relBd ends O z) ε),
      ∃ a ∈ supp F, relBd ends O a = relBd ends O c := fun c hc => by
    obtain ⟨a, ha, h⟩ := (hs T le_rfl).2 c hc
    exact ⟨a, supp_mono inter_subset_left ha, h⟩
  obtain ⟨c, hc, hcz⟩ := realisable_of_components (ends := ends) (O := O)
    (final ends O (relBd ends O z) ε) (relBd ends O z) (fun v hv => absurd hv (hO v))
    fun u _ => by
      by_contra h
      exact stages_spec hO rfl u ⟨fun w _ => hO w, F2.eq_one_of_ne_zero h⟩
  obtain ⟨C, hC, hCc⟩ := hreal c hc
  refine ⟨F, hF, hFK, fun t => ?_, hreal, C, hC, hCc.trans hcz⟩
  rcases le_total t T with h | h
  · exact hs t h
  · have h1 := hs T le_rfl
    rw [grown_eq_final hO rfl h]
    exact h1

/-! ### Components of the pulled edges -/

variable {z : E → F2}

/-- A component of the pulled edges, the error and further edges `A`. -/
theorem card_component_le (hO : ∀ v, ¬ O v) {F T A : Finset E} {C p : E → F2}
    (hF : IsForest ends O F) (hFU : F ⊆ final ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grown ends O (relBd ends O z) ε t)
      (F ∩ grown ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B)
    (hTP : ∀ e ∈ T, (Pulled ends O (relBd ends O z) ε F C p e ∨ z e ≠ 0) ∨ e ∈ A)
    (hT : IsUnionOfComponents ends O (fun e =>
      (Pulled ends O (relBd ends O z) ε F C p e ∨ z e ≠ 0) ∨ e ∈ A) T) :
    #T ≤ (1 + 14 * (2 + #B)) * #(T ∩ faults z ε) + #A := by
  classical
  set W := T.filter (Pulled ends O (relBd ends O z) ε F C p) with hW
  have h1 := card_pulled_le (J := stages ends O (relBd ends O z) ε) hO hF
    (hFU.trans (grown_mono (by rw [start_succ]; exact Nat.le_add_right _ _))) hs hC hCz hp hB hT
    (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr h)) rfl (W := W)
    (fun e => by rw [hW, mem_filter])
  have h3 : #(T.filter (z · ≠ 0) \ ε) ≤ #(T ∩ faults z ε) := by
    refine card_le_card fun e he => ?_
    obtain ⟨h1, -⟩ := mem_sdiff.1 he
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    exact mem_inter.2 ⟨h1, mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2⟩)⟩
  have h4 : T ⊆ ((T ∩ faults z ε) ∪ (W \ ε)) ∪ A := by
    intro e he
    by_cases hef : e ∈ faults z ε
    · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨he, hef⟩))
    · simp only [faults, mem_union, mem_filter, mem_univ, true_and, not_or] at hef
      rcases hTP e he with (h | h) | h
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨he, h⟩, hef.1⟩))
      · exact absurd h hef.2
      · exact mem_union_right _ h
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h6 : (2 + #B) * (14 * #(T.filter (z · ≠ 0) \ ε)) ≤
      (2 + #B) * (14 * #(T ∩ faults z ε)) := by gcongr
  nlinarith

/-- **Late activity has a dense witness.** -/
theorem exists_witness_of_active (hO : ∀ v, ¬ O v) {j : ℕ} {v : V}
    (hact : IsActive O (relBd ends O z)
      (cluster ends (grown ends O (relBd ends O z) ε (start j)) v)) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 29 * #(T ∩ faults z ε) ∧ 2 ^ j ≤ 14 * #(T ∩ faults z ε) := by
  classical
  obtain ⟨F, hF, hFU, hs, -, C, hC, hCz⟩ := exists_forest (ends := ends) hO z ε
  obtain ⟨f, hf, hCf⟩ : ∃ f, Crosses ends
      (cluster ends (grown ends O (relBd ends O z) ε (start j)) v) f ∧ C f ≠ 0 := by
    have h1 : ∑ w ∈ cluster ends (grown ends O (relBd ends O z) ε (start j)) v,
        relBd ends O C w = 1 := by rw [hCz]; exact hact.2
    rw [sum_relBd_eq fun w _ => hO w] at h1
    obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact ⟨f, (mem_filter.1 hf).2, hne⟩
  obtain ⟨T, hconn, hfT, hTP, hT⟩ := exists_component (ends := ends) (O := O)
    (P := fun e => (Pulled ends O (relBd ends O z) ε F C 0 e ∨ z e ≠ 0) ∨ e ∈ (∅ : Finset E))
    (e₀ := f) (Or.inl (Or.inl (.corr hCf)))
  have h1 := card_component_le hO hF hFU hs hC hCz (Submodule.zero_mem _) (B := ∅)
    (fun v h => absurd (by simp) h) hTP hT
  have h2 := sum_stage_le hO hs hT (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr h))
    hCz rfl j
  have h3 : 1 ≤ #(act ends O (relBd ends O z) ε F C 0 T j) :=
    card_pos.2 ⟨_, mem_act.2 ⟨⟨v, rfl⟩, hact, f, hfT, .corr hCf, hf⟩⟩
  have h4 : 2 ^ j * #(act ends O (relBd ends O z) ε F C 0 T j) ≤
      ∑ i ∈ range (j + 1), 2 ^ i * #(act ends O (relBd ends O z) ε F C 0 T i) :=
    single_le_sum (f := fun i => 2 ^ i * #(act ends O (relBd ends O z) ε F C 0 T i))
      (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_self j))
  have h5 : #(T.filter (z · ≠ 0) \ ε) ≤ #(T ∩ faults z ε) := by
    refine card_le_card fun e he => ?_
    obtain ⟨h1, -⟩ := mem_sdiff.1 he
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    exact mem_inter.2 ⟨h1, mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2⟩)⟩
  have h6 : 2 ^ j ≤ 2 ^ j * #(act ends O (relBd ends O z) ε F C 0 T j) :=
    Nat.le_mul_of_pos_right _ h3
  rw [card_empty, card_empty] at h1
  exact ⟨T, hconn, by omega, by omega⟩

omit [Fintype V] in
/-- A vector of the forest whose boundary is two different vertices lies in one component. -/
theorem piecewise_eq_of_mark [Finite V] (hO : ∀ v, ¬ O v) {F T : Finset E} {P : E → Prop}
    {p : E → F2}
    (hF : IsForest ends O F) (hp : p ∈ supp F) {x a : V} (hne : x ≠ a)
    (hrel : relBd ends O p = EndpointPairing.mark x a)
    (hT : IsUnionOfComponents ends O P T) (hpP : ∀ e, p e ≠ 0 → P e) {e₀ : E} (he₀ : P e₀)
    (hinc : Inc ends e₀ x) (he₀T : e₀ ∈ T) : (T.piecewise p 0 : E → F2) = p := by
  classical
  have := Fintype.ofFinite V
  have hx1 : relBd ends O (T.piecewise p 0) x = 1 := by
    rcases relBd_component hT hpP (hO x) with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h, hrel]; simp [EndpointPairing.mark, hne]
    · exact absurd hinc (h e₀ he₀T he₀)
  have hw0 : ∀ w, w ≠ x → w ≠ a → relBd ends O (T.piecewise p 0) w = 0 := by
    intro w h1 h2
    rcases relBd_component hT hpP (hO w) with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, hrel]; simp [EndpointPairing.mark, h1, h2]
    · exact h
  have hsum : ∑ w, relBd ends O (T.piecewise p 0) w = 0 := by
    rw [sum_relBd_eq fun w _ => hO w]
    exact sum_eq_zero fun e he => absurd (iff_of_true (mem_univ _) (mem_univ _))
      (mem_filter.1 he).2
  have ha1 : relBd ends O (T.piecewise p 0) a = 1 := by
    rw [← sum_subset (subset_univ {x, a}) fun w _ hw => by
        simp only [mem_insert, mem_singleton, not_or] at hw
        exact hw0 w hw.1 hw.2, sum_pair hne, hx1] at hsum
    revert hsum
    generalize relBd ends O (T.piecewise p 0) a = b
    revert b; decide
  refine hF.eq_of_relBd_eq (fun e he => ?_) hp (funext fun w => ?_)
  · by_cases h : e ∈ T <;> simp [h, hp e he]
  · rw [hrel]
    by_cases h1 : w = x
    · subst h1; rw [hx1]; simp [EndpointPairing.mark, hne]
    · by_cases h2 : w = a
      · subst h2; rw [ha1]; simp [EndpointPairing.mark, h1]
      · rw [hw0 w h1 h2]; simp [EndpointPairing.mark, h1, h2]

/-- **Long paths of the growth forest have dense witnesses.** -/
theorem exists_witness_of_path (hO : ∀ v, ¬ O v) {F : Finset E} {C p : E → F2}
    (hF : IsForest ends O F) (hFU : F ⊆ final ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grown ends O (relBd ends O z) ε t)
      (F ∩ grown ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) {x a : V}
    (hne : x ≠ a) (hrel : relBd ends O p = EndpointPairing.mark x a) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧ univ.filter (p · ≠ 0) ⊆ T ∧
      #T ≤ 57 * #(T ∩ faults z ε) + 1 := by
  classical
  have hpx : relBd ends O p x = 1 := by rw [hrel]; simp [EndpointPairing.mark, hne]
  obtain ⟨e₀, he₀, hpe₀⟩ : ∃ e₀, Crosses ends {x} e₀ ∧ p e₀ ≠ 0 := by
    have h1 := sum_relBd_eq (ends := ends) (O := O) (N := {x}) (fun w _ => hO w) p
    rw [sum_singleton, hpx] at h1
    obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero (h1.symm.trans_ne one_ne_zero)
    exact ⟨f, (mem_filter.1 hf).2, hne⟩
  have he₀x : Inc ends e₀ x := by
    unfold Crosses at he₀
    simp only [mem_singleton] at he₀
    unfold Inc
    tauto
  obtain ⟨T, hconn, he₀T, hTP, hT⟩ := exists_component (ends := ends) (O := O)
    (P := fun e => (Pulled ends O (relBd ends O z) ε F C p e ∨ z e ≠ 0) ∨ e ∈ ({e₀} : Finset E))
    (e₀ := e₀) (Or.inr (mem_singleton_self _))
  have hcard := card_component_le hO hF hFU hs hC hCz hp (B := {x, a}) (fun w hw => by
    rw [hrel] at hw
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact hw (by simp [EndpointPairing.mark, h.1, h.2])) hTP hT
  rw [card_pair hne, card_singleton] at hcard
  have hpT := piecewise_eq_of_mark hO hF hp hne hrel hT
    (fun e he => Or.inl (Or.inl (.base he))) (Or.inr (mem_singleton_self _)) he₀x he₀T
  refine ⟨T, hconn, fun e he => ?_, by omega⟩
  by_contra heT
  refine (mem_filter.1 he).2 ?_
  rw [← hpT]; simp [heT]

/-- **Failure has a dense connected witness.** -/
theorem exists_witness_of_fail (hO : ∀ v, ¬ O v) {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd2 : 2 ≤ d) (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {C₀ : E → F2} (hC₀U : C₀ ∈ supp (final ends O (relBd ends O z) ε))
    (hC₀z : relBd ends O C₀ = relBd ends O z) (hfail : z + C₀ ∉ S) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧ d ≤ #T ∧
      #T ≤ 58 * #(T ∩ faults z ε) := by
  classical
  obtain ⟨F, hF, hFU, hs, hreal, C, hC, hCz⟩ := exists_forest (ends := ends) hO z ε
  set U := final ends O (relBd ends O z) ε
  by_cases hres : z + C ∈ S
  · -- some fundamental cycle of the growth forest is not in `S`
    choose! π hπF hπ using fun e (he : e ∈ U) => hreal (Pi.single e 1) (single_mem_supp he 1)
    have hdec : C₀ = ∑ e ∈ U, C₀ e • Pi.single e (1 : F2) := by
      funext e
      rw [Finset.sum_apply]
      by_cases he : e ∈ U
      · rw [sum_eq_single_of_mem e he fun b _ hb => by simp [Ne.symm hb]]
        simp
      · rw [hC₀U e he]
        refine (sum_eq_zero fun b hb => ?_).symm
        have : e ≠ b := fun h => he (h ▸ hb)
        simp [this]
    have hCdec : C = ∑ e ∈ U, C₀ e • π e := by
      refine hF.eq_of_relBd_eq hC
        (Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (hπF e he)) ?_
      have h1 := congrArg (relBd ends O) hdec
      rw [hC₀z, map_sum] at h1
      refine hCz.trans (h1.trans ?_)
      rw [map_sum]
      exact sum_congr rfl fun e he => by rw [map_smul, map_smul, hπ e he]
    obtain ⟨e₀, he₀, hne⟩ : ∃ e ∈ U, Pi.single e (1 : F2) + π e ∉ S := by
      by_contra h
      push Not at h
      have h1 : C₀ + C ∈ S := by
        have h2 : C₀ + C = ∑ e ∈ U, C₀ e • (Pi.single e (1 : F2) + π e) := by
          simp only [smul_add, sum_add_distrib]
          rw [← hdec, ← hCdec]
        rw [h2]
        exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (h e he)
      refine hfail ?_
      have h2 : z + C₀ = (z + C) + (C₀ + C) := by
        calc z + C₀ = z + C₀ + (C + C) := by rw [F2.vec_add_self, add_zero]
          _ = _ := by abel
      rw [h2]
      exact Submodule.add_mem _ hres h1
    have hrel : relBd ends O (π e₀) = EndpointPairing.mark (ends e₀).1 (ends e₀).2 := by
      rw [hπ e₀ he₀]; funext v; rw [relBd_eq_ite, ite_eq_right (hO v), bd_single]
    have hcyc : relBd ends O (Pi.single e₀ (1 : F2) + π e₀) = 0 := by
      rw [map_add, hπ e₀ he₀, F2.vec_add_self]
    have hdS : d ≤ #(univ.filter ((Pi.single e₀ (1 : F2) + π e₀ : E → F2) · ≠ 0)) := by
      by_contra h
      exact hne (hd _ hcyc (not_le.1 h))
    by_cases hloop : (ends e₀).1 = (ends e₀).2
    · -- a loop has no path
      have h0 : π e₀ = 0 := hF _ (hπF e₀ he₀) (by rw [hrel, hloop, mark_self])
      rw [h0, add_zero] at hdS
      have : #(univ.filter ((Pi.single e₀ (1 : F2) : E → F2) · ≠ 0)) ≤ 1 := by
        rw [← card_singleton e₀]
        refine card_le_card fun e he => ?_
        by_contra h
        exact (mem_filter.1 he).2 (by simp [Ne.symm (fun h' => h (mem_singleton.2 h'.symm))])
      omega
    -- the component of `e₀`
    set P : E → Prop := fun e =>
      (Pulled ends O (relBd ends O z) ε F C (π e₀) e ∨ z e ≠ 0) ∨ e ∈ ({e₀} : Finset E) with hP
    obtain ⟨T, hconn, he₀T, hTP, hT⟩ := exists_component (ends := ends) (O := O) (P := P)
      (e₀ := e₀) (Or.inr (mem_singleton_self _))
    have hcard := card_component_le hO hF hFU hs hC hCz (hπF e₀ he₀)
      (B := {(ends e₀).1, (ends e₀).2}) (fun w hw => by
        rw [hrel] at hw
        by_contra h
        simp only [mem_insert, mem_singleton, not_or] at h
        exact hw (by simp [EndpointPairing.mark, h.1, h.2])) hTP hT
    rw [card_pair hloop, card_singleton] at hcard
    have hpT := piecewise_eq_of_mark hO hF (hπF e₀ he₀) hloop hrel hT
      (fun e he => Or.inl (Or.inl (.base he))) (Or.inr (mem_singleton_self _)) (Or.inl rfl) he₀T
    have hdT : d ≤ #T := by
      refine hdS.trans (card_le_card fun e he => ?_)
      by_contra heT
      have h1 : e ≠ e₀ := fun h => heT (h ▸ he₀T)
      have h2 : π e₀ e = 0 := by rw [← hpT]; simp [heT]
      exact (mem_filter.1 he).2 (by simp [h1, h2])
    exact ⟨T, hconn, hdT, by omega⟩
  · -- some component of `z + C` is not in `S`
    set P : E → Prop := fun e =>
      (Pulled ends O (relBd ends O z) ε F C 0 e ∨ z e ≠ 0) ∨ e ∈ (∅ : Finset E) with hP
    have hsum : ∀ T : Finset E, ∑ e ∈ T, S.mkQ (Pi.single e ((z + C) e)) =
        S.mkQ (T.piecewise (z + C) 0) := by
      intro T
      rw [← map_sum]
      congr 1
      funext e
      rw [Finset.sum_apply]
      by_cases he : e ∈ T
      · rw [sum_eq_single_of_mem e he fun b _ hb => by simp [Ne.symm hb]]
        simp [he]
      · rw [sum_eq_zero fun b hb => ?_]
        · simp [he]
        · have : e ≠ b := fun h => he (h ▸ hb)
          simp [this]
    have hall : ((univ.filter P).piecewise (z + C) 0 : E → F2) = z + C := by
      funext e
      by_cases he : P e
      · simp [he]
      · have h1 : z e = 0 := by by_contra h; exact he (Or.inl (Or.inr h))
        have h2 : C e = 0 := by by_contra h; exact he (Or.inl (Or.inl (.corr h)))
        simp [he, h1, h2]
    obtain ⟨T, hTP, hconn, hiso, hne⟩ :=
      (edgeGraph ends O).exists_isolated_connected_sum_ne_zero (univ.filter P)
        (fun e => S.mkQ (Pi.single e ((z + C) e))) (by
          rw [hsum, hall]
          exact fun h => hres ((Submodule.Quotient.mk_eq_zero S).1 h))
    have hT := isUnionOfComponents_of_isolated hiso
    rw [hsum] at hne
    have hcyc : relBd ends O (T.piecewise (z + C) 0) = 0 := by
      have h1 : (T.piecewise (z + C) 0 : E → F2) = T.piecewise z 0 + T.piecewise C 0 := by
        funext e; by_cases he : e ∈ T <;> simp [he]
      rw [h1, map_add, relBd_component_eq hT (fun e he => Or.inl (Or.inr he))
        (fun e he => Or.inl (Or.inl (.corr he))) hCz.symm, F2.vec_add_self]
    have hdT : d ≤ #T := by
      by_contra h
      refine hne ((Submodule.Quotient.mk_eq_zero S).2 (hd _ hcyc (lt_of_le_of_lt ?_ (not_le.1 h))))
      refine card_le_card fun e he => ?_
      by_contra heT
      exact (mem_filter.1 he).2 (by simp [heT])
    have h1 := card_component_le (T := T) hO hF hFU hs hC hCz (Submodule.zero_mem _) (B := ∅)
      (fun v h => absurd (by simp) h) (fun e he => (mem_filter.1 (hTP he)).2) hT
    rw [card_empty, card_empty] at h1
    exact ⟨T, hconn, hdT, by omega⟩

end UnionFind.Doubling
