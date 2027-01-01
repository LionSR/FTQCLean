/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.Weights

/-!
# A first-passage bound for weighted matching

A minimum-cost failure has a vertex-simple witness which stops when it
reaches the opposite boundary. Sum its edge-product bound on the finite
tree of first hits, with no separate sum over the possible lengths.
A nonnegative potential which is superharmonic on the tree and at least
one on hits bounds the entire sum. It can depend on the visited vertices.
-/

open Finset Matrix

namespace MatchingGraph

namespace FirstPassage

variable {V : Type*}

/-- A search history has distinct vertices. Its preceding step, if present,
entered the current vertex along an allowed edge. -/
def Valid (N : V → Finset V) (u : V) (seen : List V) : Prop :=
  (u :: seen).Nodup ∧ ∀ p tail, seen = p :: tail → u ∈ N p

/-- Local inequalities sufficient for counting first hits, using the
product of nonnegative edge weights `c`. -/
structure Certificate [DecidableEq V] (N : V → Finset V) (B : Set V) (c : Sym2 V → ℝ)
    (P : V → List V → ℝ) : Prop where
  nonneg : ∀ u seen, Valid N u seen → 0 ≤ P u seen
  terminal : ∀ u seen, Valid N u seen → u ∈ B → 1 ≤ P u seen
  step : ∀ u seen, Valid N u seen → u ∉ B →
    ∑ v ∈ (N u).filter (fun v => v ∉ u :: seen), c s(u, v) * P v (u :: seen) ≤ P u seen

variable [AddCommGroup V] [DecidableEq V] {N : V → Finset V} {B : Set V}
  {c : Sym2 V → ℝ} {P : V → List V → ℝ}

open Classical in
/-- Step words which stop upon reaching `B`, with at most `n` steps. -/
noncomputable def routes (N : V → Finset V) (B : Set V) : ℕ → V → List V → Finset (List V)
  | 0, u, _ => if u ∈ B then {[]} else ∅
  | n + 1, u, seen => if u ∈ B then {[]} else
      ((N u).filter fun v => v ∉ u :: seen).biUnion fun v =>
        (routes N B n v (u :: seen)).image (List.cons (v - u))

omit [DecidableEq V] in
private theorem crossing_nil {a : V} {l : List V} (h : SimpleCrossing B a l)
    (ha : a ∈ B) : l = [] := by
  cases l with
  | nil => rfl
  | cons x l =>
    have h₁ := h.2.2 a List.mem_cons_self ha
    rw [List.sum_cons,← add_assoc] at h₁
    have h₂ := endpoint_mem_stepVertices (a + x) l
    rw [← h₁] at h₂
    exact ((List.nodup_cons.mp h.1).1 h₂).elim

theorem mem_routes {a : V} {l : List V} (h : SimpleCrossing B a l)
    (edges : ∀ u v, s(u, v) ∈ stepEdges a l → v ∈ N u)
    {n : ℕ} (hlen : l.length ≤ n) {seen : List V}
    (fresh : ∀ v ∈ stepVertices a l, v ∉ seen) : l ∈ routes N B n a seen := by
  classical
  induction n generalizing a l seen with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ha : a ∈ B := by simpa using h.2.1
    simp [routes,ha]
  | succ n ih =>
    by_cases ha : a ∈ B
    · rw [crossing_nil h ha]
      simp [routes,ha]
    cases l with
    | nil => exact (ha (by simpa using h.2.1)).elim
    | cons x l =>
      rw [routes,ite_eq_right ha]
      have hx : a + x ∈ N a := edges a (a + x) List.mem_cons_self
      have hmem : a + x ∈ stepVertices (a + x) l := by cases l <;> simp [stepVertices]
      have hne : a + x ≠ a := fun he =>
        (List.nodup_cons.mp h.1).1 ((congrArg (· ∈ stepVertices (a + x) l) he).mp hmem)
      have hfr := fresh _ (List.mem_cons_of_mem _ hmem)
      refine mem_biUnion.mpr ⟨a + x,mem_filter.mpr
        ⟨hx,by simp [hne,hfr]⟩,mem_image.mpr ⟨l,?_,by simp⟩⟩
      obtain ⟨nd,ht,hb⟩ := h
      rw [stepVertices,List.nodup_cons] at nd
      rw [List.sum_cons,← add_assoc] at ht hb
      refine ih ⟨nd.2,ht,fun v hv => hb v (List.mem_cons_of_mem _ hv)⟩
        (fun u v he => edges u v (List.mem_cons_of_mem _ he)) (by simpa using hlen) ?_
      intro v hv hv'
      rcases List.mem_cons.mp hv' with rfl | h'
      · exact nd.1 hv
      · exact fresh v (List.mem_cons_of_mem _ hv) h'

omit [DecidableEq V] in
private theorem prod_nonneg (hc : ∀ e, 0 ≤ c e) (a : V) (l : List V) :
    0 ≤ ((stepEdges a l).map c).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨e,-,rfl⟩ := List.mem_map.mp hx
  exact hc e

/-- No geometric tail in the path length is needed, even at equality in
the local superharmonicity condition. -/
theorem Certificate.sum_le (h : Certificate N B c P) (hc : ∀ e, 0 ≤ c e)
    (n : ℕ) (a : V) (seen : List V) (ok : Valid N a seen) :
    ∑ l ∈ routes N B n a seen, ((stepEdges a l).map c).prod ≤ P a seen := by
  classical
  induction n generalizing a seen with
  | zero =>
    by_cases ha : a ∈ B
    · simpa [routes,ha] using h.terminal a seen ok ha
    · simpa [routes,ha] using h.nonneg a seen ok
  | succ n ih =>
    by_cases ha : a ∈ B
    · simpa [routes,ha] using h.terminal a seen ok ha
    rw [routes,ite_eq_right ha]
    refine (sum_biUnion_le_sum_of_nonneg _ _ _ (prod_nonneg hc a)).trans
      ((sum_le_sum fun v hv => ?_).trans (h.step a seen ok ha))
    obtain ⟨hv,hs⟩ := mem_filter.mp hv
    have ok' : Valid N v (a :: seen) := by
      refine ⟨List.nodup_cons.mpr ⟨hs,ok.1⟩,?_⟩
      rintro _ _ eq
      cases eq
      exact hv
    refine (sum_image_le_sum_of_nonneg _ _ _ (prod_nonneg hc a)).trans ?_
    simp only [stepEdges_cons,add_sub_cancel,List.map_cons,List.prod_cons,← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _ _ ok') (hc _)

end FirstPassage

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} [DecidableEq ι] [AddCommGroup V] [DecidableEq V]
  (G : MatchingGraph P V) {r y c : Sym2 V → ℝ}

open FirstPassage

omit [DecidableEq ι] [DecidableEq V] [AddCommGroup V] in
private theorem prod_le {f g : Sym2 V → ℝ} (hf : ∀ e, 0 ≤ f e) (hfg : ∀ e, f e ≤ g e)
    (l : List (Sym2 V)) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    refine mul_le_mul (hfg _) ih ?_ ((hf e).trans (hfg e))
    exact List.prod_nonneg fun z hz => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; exact hf _

open Classical in
/-- **First-passage matching with rate interpolation.** If every
witness uses at least `j` links, the failure bound scales as the
`j`-th power of the rate reduction even for odd distances. -/
theorem prob_logicalFail_le_firstPassage_scaled {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hr : ∀ e, 0 ≤ r e) (hy : ∀ e, 0 ≤ y e) (hy1 : ∀ μ e, G.lab μ = some e → y e ≤ 1)
    (hy0 : ∀ μ e, G.lab μ = some e → 0 < y e)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost y))
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    {z : ℝ} {j : ℕ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hcount : ∀ E : Finset (Sym2 V), (∀ e ∈ E, ∃ μ, G.lab μ = some e) → d ≤ E.card →
      ∀ C ⊆ E, 2 * ∑ e ∈ C, Real.log (y e) ≤ ∑ e ∈ E, Real.log (y e) → j ≤ C.card)
    (hrate : ∀ e, linkRate G.lab q e ≤ z * (G.boundaryFactor κ e * r e))
    {N : V → Finset V} (edges : ∀ μ u v, G.lab μ = some s(u, v) → v ∈ N u)
    (hc : ∀ e, linkFactor r y e ≤ c e) {pot : V → List V → ℝ}
    (cert : Certificate N G.B c pot) {U : ℝ} (init : ∀ a ∈ S, pot a [] ≤ U) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      S.card * (z ^ j * κ ^ 2 * U) := by
  classical
  have hc0 (e) := (linkFactor_nonneg hr hy e).trans (hc e)
  let paths (a : V) := routes N G.B (Fintype.card ι) a []
  rw [sum_filter_eq_eventProb, ← nsmul_eq_mul, ← sum_const]
  refine eventProb_le_sum hw.nonneg S (fun a Φ => ∃ l ∈ paths a, d ≤ l.length ∧
    G.HalfFaultyWalk y a l Φ)
    (fun Φ hΦ => ?_) fun a ha => ?_
  · obtain ⟨a,ha,⟨μ,e,hμ,he⟩,l,-,cross,ld,len,links,nd,touch,fault⟩ :=
      G.exists_halfFaulty_simple_path hsteps hy1 hy0 hh hA hB hd hdec hΦ
    refine ⟨a,hS a ha μ e hμ he,l,mem_routes cross ?_ len (by simp),ld,⟨links,nd,touch⟩,fault⟩
    intro u v h
    obtain ⟨i,hi⟩ := links _ h
    exact edges i u v hi
  · have prob (l : List V) (_ : l ∈ paths a) :
        eventProb w (fun Φ => d ≤ l.length ∧ G.HalfFaultyWalk y a l Φ) ≤
          z ^ j * κ ^ 2 * ((stepEdges a l).map c).prod := by
      by_cases hlen : d ≤ l.length
      · refine (eventProb_mono hw.nonneg
          (fun Φ h => show G.HalfFaultyWalk y a l Φ from h.2)).trans ?_
        exact (G.prob_halfFaultyWalk_le_scaled hr hy hy0 hw hκ hz hz1 hrate a l
          (fun E hs he => hcount E hs (hlen.trans_eq he))).trans
          (mul_le_mul_of_nonneg_left (prod_le (linkFactor_nonneg hr hy) hc _) (by positivity))
      · rw [eventProb_eq_zero fun Φ h => hlen h.1]
        exact mul_nonneg (by positivity) (FirstPassage.prod_nonneg hc0 a l)
    refine (eventProb_le_sum hw.nonneg _ (fun l Φ => d ≤ l.length ∧ G.HalfFaultyWalk y a l Φ)
      (fun Φ H => H) prob).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((cert.sum_le hc0 _ _ _ (by simp [Valid])).trans
      (init a ha)) (by positivity)

open Classical in
/-- **First-passage matching theorem.** A certified potential with initial
value at most `U` gives a failure bound `|S| κ² U` for any minimum-cost
matching decoder. A line may have a separate upper bound `c e` for its
factor `r e / y e + y e`. -/
theorem prob_logicalFail_le_firstPassage {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hr : ∀ e, 0 ≤ r e) (hy : ∀ e, 0 ≤ y e) (hy1 : ∀ μ e, G.lab μ = some e → y e ≤ 1)
    (hy0 : ∀ μ e, G.lab μ = some e → 0 < y e)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost y))
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * r e)
    {N : V → Finset V} (edges : ∀ μ u v, G.lab μ = some s(u, v) → v ∈ N u)
    (hc : ∀ e, linkFactor r y e ≤ c e) {pot : V → List V → ℝ}
    (cert : Certificate N G.B c pot) {U : ℝ} (init : ∀ a ∈ S, pot a [] ≤ U) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      S.card * (κ ^ 2 * U) := by
  simpa only [one_pow,one_mul] using G.prob_logicalFail_le_firstPassage_scaled hsteps hr hy
    hy1 hy0 hh hA hB hd hS hdec hw hκ (j := 0) zero_le_one le_rfl
    (fun _ _ _ _ _ _ => Nat.zero_le _) (fun e => (hrate e).trans_eq (one_mul _).symm)
    edges hc cert init

end MatchingGraph
