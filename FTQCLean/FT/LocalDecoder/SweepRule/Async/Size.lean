/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.BadBoxes
import FTQCLean.FT.LocalDecoder.SweepRule.Paths

/-!
# Connected sets of boxes are small

* `exists_walk_of_system`: a path of points of a system with explanations gives a closed walk
  through many noise points.
* `exists_near_walk`: a walk with links of at most `2 H` becomes a walk with steps of at most `2`
  that is at most `H` times as long.
* `short_path`: **without a crowded walk on the torus of boxes, connected sets of boxes are small.**
-/

open Finset

namespace SweepRule.Dim

variable {d : ℕ}

/-- **A closed walk for a path in a system.** -/
theorem exists_walk_of_system {Y : System (Fin d → ℤ) (Option (Fin d))}
    {G : SimpleGraph (ℕ × (Fin d → ℤ))} {φ lam α : ℤ} (hE : ∀ s, Y.Explains G height φ s)
    (hlam : 0 ≤ lam) (hα : 2 * lam + 2 * lam * (d + 1) * φ ≤ α) {t : ℕ}
    {r : (Fin d → ℤ) → (Fin d → ℤ) → Prop} (hr : ∀ x ∈ Y.occ t ∪ Y.occ (t + 1), r x x)
    (hlink : ∀ x y, r x y → x ∈ Y.occ t ∪ Y.occ (t + 1) ∧ y ∈ Y.occ t ∪ Y.occ (t + 1) ∧
      ∀ k k', Y.rep t x k = Y.rep t y k' ∨ G.Adj (Y.rep t x k) (Y.rep t y k') ∧
        LinkCost (fun k z => height k z.2) φ (Y.rep t x k) (Y.rep t y k'))
    (hrep : ∀ x ∈ Y.occ t ∪ Y.occ (t + 1), ∀ k, height k x ≤ height k (Y.rep t x k).2)
    {x y : Fin d → ℤ} (hx : x ∈ Y.occ t ∪ Y.occ (t + 1)) (h : Relation.ReflTransGen r x y)
    (i : Fin d) : ∃ (a : ℕ × (Fin d → ℤ)) (w : G.Walk a a) (F : Finset (ℕ × (Fin d → ℤ))),
      (∀ p ∈ F, p ∈ w.support ∧ p.2 ∈ Y.noise p.1 ∧ p.1 ≤ t + 1) ∧
        lam * w.length + 2 * lam * (d + 1) * |x i - y i| ≤ α * (#F - 1) := by
  classical
  have hβ : (0 : ℤ) ≤ 2 * lam * (d + 1) := by positivity
  have hreg := System.reg_cluster (Y := Y) (α := α) (β := 2 * lam * (d + 1)) hE hlam (by simp) hα t
  have hy : y ∈ Y.occ t ∪ Y.occ (t + 1) := by
    rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, -, hc⟩
    exacts [h' ▸ hx, (hlink _ _ hc).2.1]
  obtain ⟨X, h1, h2, hX⟩ := System.exists_cover_path hβ hα (fun x => (sum_height x).le) hreg hr
    hlink hx h
  have key : ∀ a b : Fin d → ℤ, a ∈ Y.occ t ∪ Y.occ (t + 1) → b ∈ Y.occ t ∪ Y.occ (t + 1) →
      (∀ k, Y.rep t a k ∈ X ∧ Y.rep t b k ∈ X) →
      ∃ (c : ℕ × (Fin d → ℤ)) (w : G.Walk c c) (F : Finset (ℕ × (Fin d → ℤ))),
        (∀ p ∈ F, p ∈ w.support ∧ p.2 ∈ Y.noise p.1 ∧ p.1 ≤ t + 1) ∧
          lam * w.length + 2 * lam * (d + 1) * (a i - b i) ≤ α * (#F - 1) := by
    intro a b ha hb hab
    obtain ⟨c, w, F, -, e2, -, e4⟩ := h1
      (fun k => if k = some i then Y.rep t a k else Y.rep t b k) fun k => by
        split_ifs
        exacts [Set.mem_biUnion (hab k).1 (System.mem_cluster_self _ _),
          Set.mem_biUnion (hab k).2 (System.mem_cluster_self _ _)]
    refine ⟨c, w, F, fun p hp => ?_, ?_⟩
    · obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.1 (e2 p hp).2
      refine ⟨(e2 p hp).1, hj'.2, (System.time_le_of_mem_noiseBelow hj').trans ?_⟩
      rcases hX j hj with h | h <;> omega
    · have h3 : a i - b i ≤
          ∑ k, height k (if k = some i then Y.rep t a k else Y.rep t b k).2 := by
        calc _ = ∑ k, height k (if k = some i then a else b) := by
              have h4 : ∀ k, height k (if k = some i then a else b) = height k b +
                  if k = some i then height (some i) a - height (some i) b else 0 := by
                intro k
                split_ifs with hk
                · rw [hk]; ring
                · ring
              rw [sum_congr rfl fun k _ => h4 k, sum_add_distrib, sum_height b, sum_ite_eq' univ]
              simp [height]
          _ ≤ _ := sum_le_sum fun k _ => by
              split_ifs
              exacts [hrep a ha k, hrep b hb k]
      linarith [mul_le_mul_of_nonneg_left h3 hβ]
  rcases le_total (y i) (x i) with h0 | h0
  · rw [abs_of_nonneg (sub_nonneg.2 h0)]
    exact key x y hx hy h2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h0)]
    exact key y x hy hx fun k => (h2 k).symm

/-! ### Short steps -/

theorem exists_near_link {H : ℕ} : ∀ {a b : ℕ × (Fin d → ℤ)}, a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1 →
    (∀ i, |a.2 i - b.2 i| ≤ 2 * (H + 1 : ℕ)) → ∃ w : (nearGraph d).Walk a b, w.length ≤ H + 1 := by
  have h0 : ∀ {a b : ℕ × (Fin d → ℤ)}, a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1 →
      (∀ i, |a.2 i - b.2 i| ≤ 2) → ∃ w : (nearGraph d).Walk a b, w.length ≤ 1 := by
    intro a b h1 h2
    by_cases h : a = b
    · subst h
      exact ⟨.nil, by simp⟩
    · exact ⟨(show (nearGraph d).Adj a b from ⟨h, h1, h2⟩).toWalk, le_rfl⟩
  induction H with
  | zero => exact fun h1 h2 => h0 h1 fun i => by simpa using h2 i
  | succ H ih =>
    intro a b h1 h2
    let c : ℕ × (Fin d → ℤ) := (a.1, fun i => a.2 i + max (-2) (min 2 (b.2 i - a.2 i)))
    obtain ⟨w, hw⟩ := h0 (a := a) (b := c) ⟨by simp [c], by simp [c]⟩ fun i => by
      simp only [c]
      rw [abs_le]
      omega
    obtain ⟨w', hw'⟩ := ih (a := c) (b := b) h1 fun i => by
      have := abs_le.1 (h2 i)
      simp only [c]
      rw [abs_le]
      push_cast at *
      omega
    exact ⟨w.append w', by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem exists_near_walk {H : ℕ} {a b : ℕ × (Fin d → ℤ)}
    (w : (rangeGraph d (2 * (H + 1))).Walk a b) : ∃ w' : (nearGraph d).Walk a b,
      w'.length ≤ (H + 1) * w.length ∧ ∀ p ∈ w.support, p ∈ w'.support := by
  induction w with
  | nil => exact ⟨.nil, by simp, fun p hp => hp⟩
  | cons h w ih =>
    obtain ⟨w', h1, h2⟩ := ih
    obtain ⟨v, hv⟩ := exists_near_link h.2.1 fun i => by exact_mod_cast h.2.2 i
    refine ⟨v.append w', ?_, fun p hp => ?_⟩
    · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, mul_add, mul_one]
      omega
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hp
      rw [SimpleGraph.Walk.mem_support_append_iff]
      rcases hp with rfl | hp
      exacts [.inl v.start_mem_support, .inr (h2 p hp)]

/-! ### Boxes -/

variable {L n s g R K B M : ℕ} {A : ℕ → Vertex d L → Finset (Fin d) → Prop}
  [∀ t v S, Decidable (A t v S)] {N : ℕ → Cell d L → F2}

/-- The factor in the count of bad boxes. -/
def boxRate (d K : ℕ) : ℕ :=
  2 * (2 * K + 1) + 2 * (2 * K + 1) * (d + 1) * (2 * (2 * K + 1) * d)

variable (A N n B g R K) in
/-- Boxes of the blocks `m` and `m + 1` at a distance of at most `2 K + 2`. -/
def NextBox (m : ℕ) (c c' : Fin d → ℤ) : Prop :=
  c ∈ occBoxes A N g R n B m ∪ occBoxes A N g R n B (m + 1) ∧
    c' ∈ occBoxes A N g R n B m ∪ occBoxes A N g R n B (m + 1) ∧ ∀ i, |c i - c' i| ≤ 2 * K + 2

variable (A N n B g R M) in
/-- The bad boxes of the first `M` blocks. -/
def badUpTo (m : ℕ) : Set (Vertex d n) := {c | c ∈ badTorus A N n B g R m ∧ m ≤ M}

/-- **Without a crowded walk, connected sets of boxes are small.** -/
theorem short_path (h : Params d L n s g R K) {l m : ℕ} (hl : 0 < l) (hn : 2 * l ≤ n)
    (hm : m + 1 ≤ M) (hC : ¬ Crowded (badUpTo n g R B M A N) (boxRate d K) l) {c c' : Fin d → ℤ}
    (hc : c ∈ occBoxes A N g R n B m ∪ occBoxes A N g R n B (m + 1))
    (hp : Relation.ReflTransGen (NextBox n g R K B A N m) c c') (i : Fin d) :
    2 * |c i - c' i| < l := by
  set Y := blockSystem A N h B
  set H := 2 * K + 1 with hH
  have hE : ∀ m, Y.Explains (rangeGraph d (2 * H)) height ((2 * H : ℕ) * d) m := fun m => by
    have h1 := block_explains (A := A) (N := N) h B m
    have h2 : ∀ {a b}, (rangeGraph d (2 * K)).Adj a b → (rangeGraph d (2 * H)).Adj a b :=
      fun hab => ⟨hab.1, hab.2.1, fun i => (hab.2.2 i).trans (by exact_mod_cast (by omega))⟩
    refine ⟨h1.sum_nonpos, fun x k hx => h2 (h1.arrow x k hx), fun x k k' hx hne =>
      h2 (h1.fork x k k' hx hne), fun x k k' hx P _ => le_trans ?_ (h1.cost x k k' hx P),
        h1.progress⟩
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity))
  -- the representatives of a box
  have hrep : ∀ x ∈ Y.occ m ∪ Y.occ (m + 1), ∀ k, ((Y.rep m x k).1 = m ∨ (Y.rep m x k).1 = m + 1) ∧
      (∀ i, |(Y.rep m x k).2 i - x i| ≤ K) ∧ height k x ≤ height k (Y.rep m x k).2 := by
    intro x hx k
    rcases (System.rep_cases Y m x k hx).2 with h' | h' | ⟨ha, h'⟩ <;> rw [h']
    · simp
    · simp
    · have h3 := boxExcuse_spec (A := A) (N := N) h B m x k
      refine ⟨.inl rfl, h3.1, le_trans ?_ (h3.2 ha.1 ha.2).2⟩
      split_ifs <;> simp
  obtain ⟨a, w, F, hF, hw⟩ := exists_walk_of_system (α := boxRate d K) (lam := H) (t := m)
    (r := NextBox n g R K B A N m) hE (by positivity)
    (le_of_eq (by simp only [boxRate, hH]; push_cast; ring))
    (fun x hx => ⟨hx, hx, fun i => by rw [sub_self, abs_zero]; positivity⟩)
    (fun x y hxy => ⟨hxy.1, hxy.2.1, fun k k' => by
      obtain ⟨e1, e2, -⟩ := hrep x hxy.1 k
      obtain ⟨f1, f2, -⟩ := hrep y hxy.2.1 k'
      have hdist : ∀ i, |(Y.rep m x k).2 i - (Y.rep m y k').2 i| ≤ (2 * H : ℕ) := fun i => by
        have := abs_le.1 (e2 i)
        have := abs_le.1 (f2 i)
        have := abs_le.1 (hxy.2.2 i)
        rw [abs_le]
        push_cast [hH]
        constructor <;> linarith
      by_cases he : Y.rep m x k = Y.rep m y k'
      · exact .inl he
      · exact .inr ⟨⟨he, by omega, hdist⟩, linkCost_range _ _ hdist⟩⟩)
    (fun x hx k => (hrep x hx k).2.2) hc hp i
  obtain ⟨w', hw', hsup⟩ := exists_near_walk (H := 2 * K) w
  have hα : 0 < boxRate d K := by unfold boxRate; omega
  have hw'' : (w'.length : ℤ) ≤ H * w.length := by exact_mod_cast hw'
  have h0 := abs_nonneg (c i - c' i)
  have h1 : (0 : ℤ) ≤ 2 * H * (d + 1) * |c i - c' i| := by positivity
  rw [mul_sub, mul_one] at hw
  have hlen : w'.length + boxRate d K ≤ boxRate d K * #F := by
    zify
    linarith
  have hlt : boxRate d K * #F < l + boxRate d K := by
    by_contra! hge
    exact hC (crowded_of_walk hα hl hn w' (fun p hp => ⟨hsup p (hF p hp).1,
      proj_mem_badTorus (hF p hp).2.1, (hF p hp).2.2.trans hm⟩) hge hlen)
  have hlt' : (boxRate d K * #F : ℤ) < l + boxRate d K := by exact_mod_cast hlt
  have h2 : 2 * |c i - c' i| ≤ 2 * H * (d + 1) * |c i - c' i| := by
    refine mul_le_mul_of_nonneg_right ?_ h0
    have : 1 ≤ H * (d + 1) := Nat.mul_pos (by omega) (by omega)
    have : (1 : ℤ) ≤ H * (d + 1) := by exact_mod_cast this
    linarith
  linarith [Int.natCast_nonneg w'.length]

end SweepRule.Dim
