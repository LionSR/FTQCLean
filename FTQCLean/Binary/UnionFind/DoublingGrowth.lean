/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Witness

/-!
# Union-find with doubling growth

In the union-find decoder the parity of every cluster is computed again after each round of growth.
Here the parities are computed only at the beginning of *stages*. During a stage every cluster that
contains a cluster which was active at its beginning keeps growing by whole edges, also after it has
become even. The stage `j` has `2^j` rounds, so `O(log t)` stages replace `t` rounds.

The process is `grown t` with the set of edges `base t` at the beginning of the stage of `t`; a
cluster of `grown t` is *hot* if it contains an active cluster of `base t`. The graph has no open
vertices.

## The accounting

`Pulled` is the least set of edges that contains the correction `C` and a vector `p` and is closed
under two rules: two edges leaving a cluster are joined inside it by the path of the growth forest;
an edge leaving a cluster is joined to every vertex in it whose cluster was active at the beginning
of all stages so far. The second rule is new compared to `UnionFind.Linked`: a cluster that has
become even during a stage grows without being paid for by the errors that cross it, and the rule
attaches the errors inside.

Let `Z` be a union of components of the pulled edges and the error, `k j` the number of clusters
active at the beginning of the stage `j` that are left by a pulled edge of `Z`, and `u j` the number
of those that meet no other one during the stage.

* Each of the latter is crossed by an error of `Z` in each round, and these errors are different:
  `∑ 2^j u j ≤ 2 #errors`.
* An active cluster after the stage contains an odd number of the former: `3 k (j+1) ≤ k j + 2 u j`.

So `∑ 2^j k j ≤ 14 #errors` (`sum_stage_le`), and the pulled edges of `Z` outside the erasure number
at most `14 (2 + b)` times the errors (`card_pulled_le`), where `b` is the largest number of
boundary vertices of `p` in a final cluster.
-/

open Finset Peeling

namespace UnionFind.Doubling

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) (σ : V → F2) (ε : Finset E)

/-! ### The process -/

/-- The cluster of `v` for the edges `Y` contains an active cluster of `X`. -/
def Hot (X Y : Finset E) (v : V) : Prop :=
  ∃ a ∈ cluster ends Y v, IsActive O σ (cluster ends X a)

open Classical in
/-- One round: the hot clusters grow by one edge in every direction. -/
noncomputable def expand (X Y : Finset E) : Finset E :=
  Y ∪ univ.filter fun e => Hot ends O σ X Y (ends e).1 ∨ Hot ends O σ X Y (ends e).2

/-- The grown edges after `t` rounds, and those at the beginning of the current stage. A stage
begins after `2^j - 1` rounds. -/
noncomputable def state : ℕ → Finset E × Finset E
  | 0 => (ε, ε)
  | t + 1 =>
    let Y := expand ends O σ (state t).2 (state t).1
    (Y, if (t + 2).isPowerOfTwo then Y else (state t).2)

/-- The grown edges after `t` rounds. -/
noncomputable def grown (t : ℕ) : Finset E := (state ends O σ ε t).1

/-- The grown edges at the beginning of the stage of `t`. -/
noncomputable def base (t : ℕ) : Finset E := (state ends O σ ε t).2

/-- The first round of the stage `j`. -/
def start (j : ℕ) : ℕ := 2 ^ j - 1

variable {ends O σ ε}

theorem grown_zero : grown ends O σ ε 0 = ε := rfl

theorem grown_succ (t : ℕ) :
    grown ends O σ ε (t + 1) = expand ends O σ (base ends O σ ε t) (grown ends O σ ε t) := rfl

theorem grown_mono : Monotone (grown ends O σ ε) :=
  monotone_nat_of_le_succ fun t => by rw [grown_succ]; exact subset_union_left

theorem start_zero : start 0 = 0 := rfl

theorem start_succ (j : ℕ) : start (j + 1) = start j + 2 ^ j := by
  have := Nat.one_le_two_pow (n := j)
  unfold start; rw [pow_succ]; omega

theorem base_start (j : ℕ) : base ends O σ ε (start j) = grown ends O σ ε (start j) := by
  cases j with
  | zero => rfl
  | succ j =>
    have h1 := Nat.one_le_two_pow (n := j)
    obtain ⟨t, ht⟩ : ∃ t, start (j + 1) = t + 1 :=
      ⟨2 ^ (j + 1) - 2, by unfold start; rw [pow_succ]; omega⟩
    have h2 : (t + 2).isPowerOfTwo := ⟨j + 1, by unfold start at ht; omega⟩
    rw [ht]
    exact ite_eq_left h2

/-- During a stage the base does not change. -/
theorem base_eq (j : ℕ) {i : ℕ} (hi : i < 2 ^ j) :
    base ends O σ ε (start j + i) = grown ends O σ ε (start j) := by
  induction i with
  | zero => exact base_start j
  | succ i ih =>
    rw [← ih (by omega)]
    refine ite_eq_right ?_
    rintro ⟨k, hk⟩
    have h1 := Nat.one_le_two_pow (n := j)
    have hk' : start j + i + 2 = 2 ^ k := hk
    simp only [start] at hk'
    have h2 : 2 ^ j < 2 ^ k := by omega
    have h3 : 2 ^ k < 2 ^ (j + 1) := by rw [pow_succ]; omega
    have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega

theorem exists_stage (t : ℕ) : ∃ j i, i < 2 ^ j ∧ t = start j + i := by
  refine ⟨Nat.log 2 (t + 1), t + 1 - 2 ^ Nat.log 2 (t + 1), ?_, ?_⟩
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t + 1)
    rw [pow_succ] at this; omega
  · have := Nat.pow_log_le_self 2 (show t + 1 ≠ 0 by omega)
    have := Nat.one_le_two_pow (n := Nat.log 2 (t + 1))
    unfold start; omega

theorem base_subset (t : ℕ) : base ends O σ ε t ⊆ grown ends O σ ε t := by
  obtain ⟨j, i, hi, rfl⟩ := exists_stage t
  rw [base_eq j hi]
  exact grown_mono (Nat.le_add_right _ _)

omit [DecidableEq E] [Fintype E] in
theorem cluster_subset {X Y : Finset E} (h : X ⊆ Y) {u v : V} (hu : u ∈ cluster ends Y v) :
    cluster ends X u ⊆ cluster ends Y v :=
  cluster_eq_of_mem hu ▸ cluster_mono h u

/-- The vertex `a` lies in an active cluster at the beginning of all stages up to the time `t`. -/
def Persistent (ends : E → V × V) (O : V → Prop) (σ : V → F2) (ε : Finset E) (t : ℕ) (a : V) :
    Prop :=
  ∀ s ≤ t, IsActive O σ (cluster ends (base ends O σ ε s) a)

/-- Every active cluster contains a persistent vertex. -/
theorem exists_persistent (t : ℕ) {v : V}
    (hv : IsActive O σ (cluster ends (base ends O σ ε t) v)) :
    ∃ a ∈ cluster ends (base ends O σ ε t) v, Persistent ends O σ ε t a := by
  classical
  induction t generalizing v with
  | zero =>
    refine ⟨v, self_mem_cluster _ v, fun s hs => ?_⟩
    obtain rfl : s = 0 := by omega
    exact hv
  | succ t ih =>
    have hsub : base ends O σ ε t ⊆ base ends O σ ε (t + 1) := by
      change _ ⊆ (if (t + 2).isPowerOfTwo then grown ends O σ ε (t + 1) else base ends O σ ε t)
      split_ifs
      · exact (base_subset t).trans (grown_mono (Nat.le_succ t))
      · exact Subset.rfl
    -- some cluster at time `t` inside is active
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ cluster ends (base ends O σ ε (t + 1)) v,
        ∑ w ∈ cluster ends (base ends O σ ε t) u, σ w ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := hv.2
      rw [sum_eq_zero_of_clusters (fun u hu => cluster_subset hsub hu) h] at h1
      exact zero_ne_one h1
    have hact : IsActive O σ (cluster ends (base ends O σ ε t) u) :=
      ⟨fun w hw => hv.1 w (cluster_subset hsub hu hw), F2.eq_one_of_ne_zero hne⟩
    obtain ⟨a, ha, hpa⟩ := ih hact
    have ha' := cluster_subset hsub hu ha
    refine ⟨a, ha', fun s hs => ?_⟩
    rcases Nat.lt_or_eq_of_le hs with h | rfl
    · exact hpa s (by omega)
    · rwa [cluster_eq_of_mem ha']

/-- A new edge leaves a hot cluster. -/
theorem hot_of_new {t : ℕ} {e : E} (h1 : e ∈ grown ends O σ ε (t + 1))
    (h0 : e ∉ grown ends O σ ε t) :
    Hot ends O σ (base ends O σ ε t) (grown ends O σ ε t) (ends e).1 ∨
      Hot ends O σ (base ends O σ ε t) (grown ends O σ ε t) (ends e).2 := by
  simp only [grown_succ, expand, mem_union, mem_filter, mem_univ, true_and] at h1
  exact h1.resolve_left h0

omit [DecidableEq E] [Fintype E] in
theorem Hot.congr {X Y : Finset E} {u v : V} (h : u ∈ cluster ends Y v)
    (hu : Hot ends O σ X Y u) : Hot ends O σ X Y v := by
  obtain ⟨a, ha, h'⟩ := hu
  exact ⟨a, cluster_eq_of_mem h ▸ ha, h'⟩

/-- An edge that leaves a hot cluster is grown in the next round. -/
theorem mem_grown_of_crosses {t : ℕ} {e : E} {v : V}
    (hv : Hot ends O σ (base ends O σ ε t) (grown ends O σ ε t) v)
    (he : Crosses ends (cluster ends (grown ends O σ ε t) v) e) : e ∈ grown ends O σ ε (t + 1) := by
  simp only [grown_succ, expand, mem_union, mem_filter, mem_univ, true_and]
  refine Or.inr ?_
  unfold Crosses at he
  by_cases h1 : (ends e).1 ∈ cluster ends (grown ends O σ ε t) v
  · exact Or.inl (hv.congr (cluster_eq_of_mem h1 ▸ self_mem_cluster _ v))
  · have h2 : (ends e).2 ∈ cluster ends (grown ends O σ ε t) v := by tauto
    exact Or.inr (hv.congr (cluster_eq_of_mem h2 ▸ self_mem_cluster _ v))

/-! ### Pulled edges -/

section Pulled

variable [DecidableEq V] [DecidablePred O]

variable (ends O σ ε) in
/-- The **pulled edges**. The edge `f` leaves the cluster of `v` at `x` if it crosses every set of
vertices inside this cluster that contains `x`. -/
inductive Pulled (F : Finset E) (C p : E → F2) : E → Prop
  | corr {e : E} : C e ≠ 0 → Pulled F C p e
  | base {e : E} : p e ≠ 0 → Pulled F C p e
  | hook {e f g : E} {x y v : V} {t : ℕ} {q : E → F2} : Pulled F C p f → Pulled F C p g →
      x ∈ cluster ends (grown ends O σ ε t) v → y ∈ cluster ends (grown ends O σ ε t) v →
      (∀ N' ⊆ cluster ends (grown ends O σ ε t) v, x ∈ N' → Crosses ends N' f) →
      (∀ N' ⊆ cluster ends (grown ends O σ ε t) v, y ∈ N' → Crosses ends N' g) →
      q ∈ supp (F ∩ grown ends O σ ε t) → relBd ends O q = EndpointPairing.mark x y → q e ≠ 0 →
      Pulled F C p e
  | pull {e f : E} {x a v : V} {t : ℕ} {q : E → F2} : Pulled F C p f →
      x ∈ cluster ends (grown ends O σ ε t) v → a ∈ cluster ends (grown ends O σ ε t) v →
      (∀ N' ⊆ cluster ends (grown ends O σ ε t) v, x ∈ N' → Crosses ends N' f) →
      Persistent ends O σ ε t a →
      q ∈ supp (F ∩ grown ends O σ ε t) → relBd ends O q = EndpointPairing.mark x a → q e ≠ 0 →
      Pulled F C p e

variable {F : Finset E} {C p : E → F2}

theorem Pulled.mem_forest (hC : C ∈ supp F) (hp : p ∈ supp F) {e : E}
    (h : Pulled ends O σ ε F C p e) : e ∈ F := by
  by_contra hne
  cases h with
  | corr h => exact h (hC e hne)
  | base h => exact h (hp e hne)
  | hook _ _ _ _ _ _ hq _ h => exact h (hq e fun h' => hne (mem_inter.1 h').1)
  | pull _ _ _ _ _ hq _ h => exact h (hq e fun h' => hne (mem_inter.1 h').1)

/-- **No cold cluster is met by exactly one pulled edge.** -/
theorem Pulled.exists_ne (hO : ∀ v, ¬ O v) (hF : IsForest ends O F) {t : ℕ} {v : V}
    (hcold : ¬ Hot ends O σ (Doubling.base ends O σ ε t) (grown ends O σ ε t) v)
    (hCN : ∑ w ∈ cluster ends (grown ends O σ ε t) v, relBd ends O C w = 0)
    (hpN : ∑ w ∈ cluster ends (grown ends O σ ε t) v, relBd ends O p w = 0)
    {f : E} (hf : Pulled ends O σ ε F C p f)
    (hfN : Crosses ends (cluster ends (grown ends O σ ε t) v) f) :
    ∃ g ≠ f, Pulled ends O σ ε F C p g ∧
      Crosses ends (cluster ends (grown ends O σ ε t) v) g := by
  by_contra hno
  push Not at hno
  have hN : ∀ w ∈ cluster ends (grown ends O σ ε t) v, ¬ O w := fun w _ => hO w
  have key : ∀ c : E → F2, (∀ e, c e ≠ 0 → Pulled ends O σ ε F C p e) →
      ∑ w ∈ cluster ends (grown ends O σ ε t) v, relBd ends O c w = c f := by
    intro c hc
    rw [sum_relBd_eq hN, sum_eq_single_of_mem f (mem_filter.2 ⟨mem_univ _, hfN⟩)]
    intro g hg hgf
    by_contra h
    exact hno g hgf (hc g h) (mem_filter.1 hg).2
  -- an edge of a path inside a cluster at the time `s` that crosses this one: this one is inside
  have hinside : ∀ {s : ℕ} {u : V},
      (ends f).1 ∈ cluster ends (grown ends O σ ε s) u →
        (ends f).2 ∈ cluster ends (grown ends O σ ε s) u →
      t ≤ s ∧ cluster ends (grown ends O σ ε t) v ⊆ cluster ends (grown ends O σ ε s) u := by
    intro s u hi1 hi2
    obtain ⟨a, haN, ha⟩ : ∃ a ∈ cluster ends (grown ends O σ ε t) v,
        a ∈ cluster ends (grown ends O σ ε s) u := by
      obtain ⟨a, haN, ha | ha, -⟩ := exists_inner hfN
      · exact ⟨a, haN, ha ▸ hi1⟩
      · exact ⟨a, haN, ha ▸ hi2⟩
    have hts : t ≤ s := by
      by_contra hlt
      have hsub := cluster_mono (ends := ends) (grown_mono (ends := ends) (O := O) (σ := σ)
        (ε := ε) (le_of_not_ge hlt)) a
      rw [cluster_eq_of_mem haN, cluster_eq_of_mem ha] at hsub
      exact hfN (iff_of_true (hsub hi1) (hsub hi2))
    refine ⟨hts, ?_⟩
    have := cluster_mono (ends := ends) (grown_mono (ends := ends) (O := O) (σ := σ) (ε := ε)
      hts) a
    rwa [cluster_eq_of_mem haN, cluster_eq_of_mem ha] at this
  cases hf with
  | corr h => exact h ((key C fun _ => .corr).symm.trans hCN)
  | base h => exact h ((key p fun _ => .base).symm.trans hpN)
  | @hook _ f₁ f₂ x y u s q h₁ h₂ hx hy hf₁ hf₂ hq hrel hqf =>
    have hin := path_inside hF hx hy hq hrel hqf
    obtain ⟨-, hsub⟩ := hinside hin.1 hin.2
    have h1 := key q fun e he => .hook h₁ h₂ hx hy hf₁ hf₂ hq hrel he
    rw [hrel, sum_mark, F2.eq_one_of_ne_zero hqf] at h1
    by_cases hxN : x ∈ cluster ends (grown ends O σ ε t) v
    · refine hno f₁ ?_ h₁ (hf₁ _ hsub hxN)
      rintro rfl
      exact hf₁ _ Subset.rfl hx (iff_of_true hin.1 hin.2)
    · by_cases hyN : y ∈ cluster ends (grown ends O σ ε t) v
      · refine hno f₂ ?_ h₂ (hf₂ _ hsub hyN)
        rintro rfl
        exact hf₂ _ Subset.rfl hy (iff_of_true hin.1 hin.2)
      · simp [hxN, hyN] at h1
  | @pull _ f₁ x a u s q h₁ hx ha hf₁ hpa hq hrel hqf =>
    have hin := path_inside hF hx ha hq hrel hqf
    obtain ⟨hts, hsub⟩ := hinside hin.1 hin.2
    have h1 := key q fun e he => .pull h₁ hx ha hf₁ hpa hq hrel he
    rw [hrel, sum_mark, F2.eq_one_of_ne_zero hqf] at h1
    -- a persistent vertex would make the cluster hot
    have haN : a ∉ cluster ends (grown ends O σ ε t) v := fun h => hcold ⟨a, h, hpa t hts⟩
    by_cases hxN : x ∈ cluster ends (grown ends O σ ε t) v
    · refine hno f₁ ?_ h₁ (hf₁ _ hsub hxN)
      rintro rfl
      exact hf₁ _ Subset.rfl hx (iff_of_true hin.1 hin.2)
    · simp [hxN, haN] at h1

/-! ### Components -/

variable {P : E → Prop} {Z : Finset E}

/-- The pulled edges leaving a cluster lie in one component. -/
theorem mem_of_crosses (hO : ∀ v, ¬ O v)
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hZ : IsUnionOfComponents ends O P Z) (hP : ∀ e, Pulled ends O σ ε F C p e → P e) {t : ℕ}
    {v : V} {f g : E} (hf : Pulled ends O σ ε F C p f) (hg : Pulled ends O σ ε F C p g)
    (hfN : Crosses ends (cluster ends (grown ends O σ ε t) v) f)
    (hgN : Crosses ends (cluster ends (grown ends O σ ε t) v) g) (hfZ : f ∈ Z) : g ∈ Z := by
  obtain ⟨x, hx, hfx, hfx'⟩ := exists_inner hfN
  obtain ⟨y, hy, hgy, hgy'⟩ := exists_inner hgN
  obtain ⟨q, hq, hrel⟩ := exists_path hs (fun w _ => hO w) hx hy
  exact mem_component_of_path hZ (fun w _ => hO w) hx hy hq hrel
    (fun e he => hP e (.hook hf hg hx hy hfx' hgy' hq hrel he)) (hP f hf) (hP g hg) hfx hgy hfZ

/-- The cluster `S` is left by a pulled edge of `Z`. -/
def Met (ends : E → V × V) (O : V → Prop) [DecidablePred O] (σ : V → F2) (ε F : Finset E)
    (C p : E → F2) (Z : Finset E) (S : Finset V) : Prop :=
  ∃ f ∈ Z, Pulled ends O σ ε F C p f ∧ Crosses ends S f

/-- The syndrome of the part in `Z` on a cluster: that of the whole cluster if a pulled edge of `Z`
leaves it, and zero otherwise. -/
theorem sum_part (hO : ∀ v, ¬ O v)
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hZ : IsUnionOfComponents ends O P Z) (hP : ∀ e, Pulled ends O σ ε F C p e → P e) (t : ℕ)
    (v : V) :
    (Met ends O σ ε F C p Z (cluster ends (grown ends O σ ε t) v) →
      ∑ w ∈ cluster ends (grown ends O σ ε t) v, relBd ends O (Z.piecewise C 0) w =
        ∑ w ∈ cluster ends (grown ends O σ ε t) v, relBd ends O C w) ∧
    (¬ Met ends O σ ε F C p Z (cluster ends (grown ends O σ ε t) v) →
      ∑ w ∈ cluster ends (grown ends O σ ε t) v, relBd ends O (Z.piecewise C 0) w = 0) := by
  constructor
  · rintro ⟨f, hfZ, hf, hfN⟩
    rw [sum_relBd_eq fun w _ => hO w, sum_relBd_eq fun w _ => hO w]
    refine sum_congr rfl fun e he => ?_
    by_cases h : C e = 0
    · by_cases hZe : e ∈ Z <;> simp [hZe, h]
    · simp [mem_of_crosses hO hs hZ hP hf (.corr h) hfN (mem_filter.1 he).2 hfZ]
  · intro hno
    rw [sum_relBd_eq fun w _ => hO w]
    refine sum_eq_zero fun e he => ?_
    by_cases hZe : e ∈ Z
    · by_contra h
      exact hno ⟨e, hZe, .corr (by simpa [hZe] using h), (mem_filter.1 he).2⟩
    · simp [hZe]

/-- **A hot cluster left by a pulled edge of `Z` contains an active cluster of the beginning of the
stage that is left by a pulled edge of `Z`.** -/
theorem exists_met_active (hO : ∀ v, ¬ O v) (hF : IsForest ends O F)
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hZ : IsUnionOfComponents ends O P Z) (hP : ∀ e, Pulled ends O σ ε F C p e → P e) {t : ℕ}
    {v : V} (hhot : Hot ends O σ (Doubling.base ends O σ ε t) (grown ends O σ ε t) v)
    (hmet : Met ends O σ ε F C p Z (cluster ends (grown ends O σ ε t) v)) :
    ∃ a ∈ cluster ends (grown ends O σ ε t) v,
      IsActive O σ (cluster ends (Doubling.base ends O σ ε t) a) ∧
      Met ends O σ ε F C p Z (cluster ends (Doubling.base ends O σ ε t) a) := by
  obtain ⟨a₀, ha₀, hact₀⟩ := hhot
  obtain ⟨a, haB, hpa⟩ := exists_persistent t hact₀
  have hsub := cluster_subset (ends := ends) (base_subset (ends := ends) (O := O) (σ := σ)
    (ε := ε) t) ha₀
  have ha := hsub haB
  refine ⟨a, ha, hpa t le_rfl, ?_⟩
  obtain ⟨f, hfZ, hf, hfN⟩ := hmet
  obtain ⟨x, hx, hfx, hfx'⟩ := exists_inner hfN
  have hsubA : cluster ends (Doubling.base ends O σ ε t) a ⊆
      cluster ends (grown ends O σ ε t) v := cluster_subset (base_subset t) ha
  by_cases hxA : x ∈ cluster ends (Doubling.base ends O σ ε t) a
  · exact ⟨f, hfZ, hf, hfx' _ hsubA hxA⟩
  -- the path from `x` to `a` enters the active cluster
  obtain ⟨q, hq, hrel⟩ := exists_path hs (fun w _ => hO w) hx ha
  have hpull : ∀ e, q e ≠ 0 → Pulled ends O σ ε F C p e := fun e he =>
    .pull hf hx ha hfx' hpa hq hrel he
  have hne : x ≠ a := fun h => hxA (by rw [h]; exact self_mem_cluster _ a)
  -- the whole path lies in `Z`
  have hqZ : (Z.piecewise q 0 : E → F2) = q := by
    refine hF.eq_of_relBd_eq (fun e he => ?_) (supp_mono inter_subset_left hq) ?_
    · by_cases h : e ∈ Z <;> simp [h, hq e fun h' => he (mem_inter.1 h').1]
    · have hx1 : relBd ends O (Z.piecewise q 0) x = 1 := by
        rcases relBd_component hZ (fun e he => hP e (hpull e he)) (hO x) with ⟨-, h⟩ | ⟨h, -⟩
        · rw [h, hrel]; simp [EndpointPairing.mark, hne]
        · exact absurd hfx (h f hfZ (hP f hf))
      have hw0 : ∀ w, w ≠ x → w ≠ a → relBd ends O (Z.piecewise q 0) w = 0 := by
        intro w h1 h2
        rcases relBd_component hZ (fun e he => hP e (hpull e he)) (hO w) with ⟨-, h⟩ | ⟨-, h⟩
        · rw [h, hrel]; simp [EndpointPairing.mark, h1, h2]
        · exact h
      have hsum : ∑ w ∈ cluster ends (grown ends O σ ε t) v,
          relBd ends O (Z.piecewise q 0) w = 0 := by
        rw [sum_relBd_eq fun w _ => hO w]
        refine sum_eq_zero fun e he => ?_
        have h0 : q e = 0 := by
          by_contra h
          refine not_crosses_of_mem ?_ v (mem_filter.1 he).2
          by_contra h'
          exact h (hq e fun h'' => h' (mem_inter.1 h'').2)
        by_cases h : e ∈ Z <;> simp [h, h0]
      have ha1 : relBd ends O (Z.piecewise q 0) a = 1 := by
        rw [← sum_subset (s₁ := {x, a}) (fun w hw => by
          rcases mem_insert.1 hw with rfl | hw
          · exact hx
          · rw [mem_singleton.1 hw]; exact ha) fun w _ hw => by
            simp only [mem_insert, mem_singleton, not_or] at hw
            exact hw0 w hw.1 hw.2, sum_pair hne, hx1] at hsum
        revert hsum
        generalize relBd ends O (Z.piecewise q 0) a = b
        revert b; decide
      funext w
      rw [hrel]
      by_cases h1 : w = x
      · subst h1; rw [hx1]; simp [EndpointPairing.mark, hne]
      · by_cases h2 : w = a
        · subst h2; rw [ha1]; simp [EndpointPairing.mark, h1]
        · rw [hw0 w h1 h2]; simp [EndpointPairing.mark, h1, h2]
  have h1 := sum_relBd_eq (ends := ends) (O := O)
    (N := cluster ends (Doubling.base ends O σ ε t) a) (fun w _ => hO w) q
  rw [hrel, sum_mark] at h1
  simp only [hxA, self_mem_cluster, ite_true, ite_false, zero_add] at h1
  obtain ⟨e, he, hqe⟩ := exists_ne_zero_of_sum_ne_zero (h1.symm.trans_ne one_ne_zero)
  refine ⟨e, ?_, hpull e hqe, (mem_filter.1 he).2⟩
  by_contra h
  refine hqe ?_
  rw [← hqZ]
  simp [h]

/-! ### Counting active clusters -/

open Classical in
variable (ends O σ ε) in
/-- The active clusters at the beginning of the stage `j` that are left by a pulled edge of `Z`. -/
noncomputable def act (F : Finset E) (C p : E → F2) (Z : Finset E) (j : ℕ) : Finset (Finset V) :=
  (clusters ends (grown ends O σ ε (start j))).filter fun S =>
    IsActive O σ S ∧ Met ends O σ ε F C p Z S

theorem mem_act {j : ℕ} {S : Finset V} : S ∈ act ends O σ ε F C p Z j ↔
    (∃ v, cluster ends (grown ends O σ ε (start j)) v = S) ∧ IsActive O σ S ∧
      Met ends O σ ε F C p Z S := by simp [act, mem_clusters]

/-- The syndrome of the part in `Z` on a later cluster counts the active clusters inside. -/
theorem sum_part_eq_card (hO : ∀ v, ¬ O v)
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hZ : IsUnionOfComponents ends O P Z) (hP : ∀ e, Pulled ends O σ ε F C p e → P e)
    (hCσ : relBd ends O C = σ) {j t : ℕ} (ht : start j ≤ t) (v : V) :
    ∑ w ∈ cluster ends (grown ends O σ ε t) v, relBd ends O (Z.piecewise C 0) w =
      (#((act ends O σ ε F C p Z j).filter (· ⊆ cluster ends (grown ends O σ ε t) v)) : F2) := by
  classical
  set X := grown ends O σ ε (start j)
  set N := cluster ends (grown ends O σ ε t) v
  have hsub : ∀ u ∈ N, cluster ends X u ⊆ N := fun u hu => cluster_subset (grown_mono ht) hu
  rw [← sum_fiberwise_of_maps_to (g := cluster ends X) (t := N.image (cluster ends X))
    fun u hu => mem_image_of_mem _ hu, card_eq_sum_ones, Nat.cast_sum]
  have hfib : ∀ S ∈ N.image (cluster ends X),
      ∑ w ∈ N with cluster ends X w = S, relBd ends O (Z.piecewise C 0) w =
        if S ∈ act ends O σ ε F C p Z j then 1 else 0 := by
    intro S hS
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hS
    have h1 : N.filter (fun w => cluster ends X w = cluster ends X u) = cluster ends X u := by
      ext w
      rw [mem_filter, cluster_eq_iff]
      exact ⟨fun h => h.2, fun h => ⟨hsub u hu h, h⟩⟩
    rw [h1]
    obtain ⟨h2, h3⟩ := sum_part hO hs hZ hP (start j) u
    split_ifs with hact
    · obtain ⟨-, ha, hm⟩ := mem_act.1 hact
      rw [h2 hm, hCσ]; exact ha.2
    · by_cases hm : Met ends O σ ε F C p Z (cluster ends X u)
      · rw [h2 hm, hCσ]
        by_contra h
        exact hact (mem_act.2 ⟨⟨u, rfl⟩, ⟨fun w _ => hO w, F2.eq_one_of_ne_zero h⟩, hm⟩)
      · exact h3 hm
  rw [sum_congr rfl hfib, ← sum_filter]
  simp only [Nat.cast_one]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨h, hsub u hu⟩
  · rintro ⟨h, hSN⟩
    obtain ⟨⟨u, rfl⟩, -⟩ := mem_act.1 h
    exact ⟨⟨u, hSN (self_mem_cluster _ u), rfl⟩, h⟩

open Classical in
variable (ends O σ ε) in
/-- The active clusters after the stage `j` that contain only one from its beginning. -/
noncomputable def solo (F : Finset E) (C p : E → F2) (Z : Finset E) (j : ℕ) : Finset (Finset V) :=
  (act ends O σ ε F C p Z (j + 1)).filter fun N =>
    #((act ends O σ ε F C p Z j).filter (· ⊆ N)) = 1

/-- **Merging reduces the number of active clusters by a factor of three.** -/
theorem three_mul_card_act_le (hO : ∀ v, ¬ O v)
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hZ : IsUnionOfComponents ends O P Z) (hP : ∀ e, Pulled ends O σ ε F C p e → P e)
    (hCσ : relBd ends O C = σ) (j : ℕ) :
    3 * #(act ends O σ ε F C p Z (j + 1)) ≤
      #(act ends O σ ε F C p Z j) + 2 * #(solo ends O σ ε F C p Z j) := by
  classical
  set 𝒜 := act ends O σ ε F C p Z j with h𝒜
  set 𝒜' := act ends O σ ε F C p Z (j + 1) with h𝒜'
  have hle : start j ≤ start (j + 1) := by rw [start_succ]; exact Nat.le_add_right _ _
  have h1 : ∀ N ∈ 𝒜', 3 ≤ #(𝒜.filter (· ⊆ N)) +
      2 * if #(𝒜.filter (· ⊆ N)) = 1 then 1 else 0 := by
    intro N hN
    obtain ⟨⟨v, rfl⟩, ha, hm⟩ := mem_act.1 hN
    have h2 := sum_part_eq_card hO hs hZ hP hCσ hle v
    rw [(sum_part hO hs hZ hP (start (j + 1)) v).1 hm, hCσ, ha.2] at h2
    have h3 : #(𝒜.filter (· ⊆ cluster ends (grown ends O σ ε (start (j + 1))) v)) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one
        #(𝒜.filter (· ⊆ cluster ends (grown ends O σ ε (start (j + 1))) v)) with h | h
      · have h4 := (ZMod.natCast_eq_zero_iff _ 2).2 (Nat.dvd_of_mod_eq_zero h)
        exact absurd (h2.trans h4) one_ne_zero
      · exact h
    split_ifs <;> omega
  have h2 : ∑ N ∈ 𝒜', #(𝒜.filter (· ⊆ N)) ≤ #𝒜 := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun N _ => filter_subset _ _)
    · intro N hN N' hN' hne
      refine disjoint_left.2 fun S hS hS' => hne ?_
      obtain ⟨hS1, hSN⟩ := mem_filter.1 hS
      have hSN' := (mem_filter.1 hS').2
      obtain ⟨⟨u, rfl⟩, -⟩ := mem_act.1 hS1
      obtain ⟨⟨v, rfl⟩, -⟩ := mem_act.1 hN
      obtain ⟨⟨v', rfl⟩, -⟩ := mem_act.1 hN'
      rw [← cluster_eq_of_mem (hSN (self_mem_cluster _ u)),
        ← cluster_eq_of_mem (hSN' (self_mem_cluster _ u))]
  have h3 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← card_filter] at h3
  unfold solo
  rw [← h𝒜, ← h𝒜']
  omega

/-! ### Payments -/

variable {z : E → F2}

/-- The errors of `Z` in `Y` and not in `X`. -/
def newErrors (z : E → F2) (Z X Y : Finset E) : Finset E :=
  Z.filter fun e => z e ≠ 0 ∧ e ∈ Y ∧ e ∉ X

/-- Hot clusters with odd syndrome in `Z` are crossed by errors of `Z`, each by at most two. -/
theorem card_le_newErrors (hO : ∀ v, ¬ O v) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Pulled ends O σ ε F C p e → P e) (hPz : ∀ e, z e ≠ 0 → P e)
    (hCz : relBd ends O C = relBd ends O z) {t : ℕ} (T : Finset (Finset V))
    (hT : ∀ S ∈ T, ∃ v, cluster ends (grown ends O σ ε t) v = S ∧
      Hot ends O σ (Doubling.base ends O σ ε t) (grown ends O σ ε t) v ∧
      ∑ w ∈ S, relBd ends O (Z.piecewise C 0) w = 1) :
    #T ≤ 2 * #(newErrors z Z (grown ends O σ ε t) (grown ends O σ ε (t + 1))) := by
  classical
  set A := newErrors z Z (grown ends O σ ε t) (grown ends O σ ε (t + 1))
  have h1 : ∀ S ∈ T, 1 ≤ #(A.filter (Crosses ends S)) := by
    intro S hS
    obtain ⟨v, rfl, hhot, hsum⟩ := hT S hS
    rw [relBd_component_eq hZ (fun e he => hP e (.corr he)) hPz hCz,
      sum_relBd_eq fun w _ => hO w] at hsum
    obtain ⟨e, he, hne⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have hcr := (mem_filter.1 he).2
    have heZ : e ∈ Z := by by_contra h; exact hne (by simp [h])
    refine card_pos.2 ⟨e, mem_filter.2 ⟨mem_filter.2 ⟨heZ, ?_, mem_grown_of_crosses hhot hcr,
      fun h => not_crosses_of_mem h v hcr⟩, hcr⟩⟩
    simpa [heZ] using hne
  calc #T = ∑ _S ∈ T, 1 := by simp
    _ ≤ ∑ S ∈ T, #(A.filter (Crosses ends S)) := sum_le_sum h1
    _ = ∑ e ∈ A, #(T.filter fun S => Crosses ends S e) :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _e ∈ A, 2 := sum_le_sum fun e _ => by
        refine (card_le_card (t := {cluster ends (grown ends O σ ε t) (ends e).1,
          cluster ends (grown ends O σ ε t) (ends e).2}) fun S hS => ?_).trans card_le_two
        obtain ⟨hS, hcr⟩ := mem_filter.1 hS
        obtain ⟨v, rfl, -⟩ := hT S hS
        simpa using eq_of_crosses hcr
    _ = 2 * #A := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Each lonely active cluster is paid for in every round of the stage.** -/
theorem card_solo_le (hO : ∀ v, ¬ O v)
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hZ : IsUnionOfComponents ends O P Z) (hP : ∀ e, Pulled ends O σ ε F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) (hCσ : relBd ends O C = σ) (hzσ : relBd ends O z = σ) (j : ℕ)
    {i : ℕ} (hi : i < 2 ^ j) :
    #(solo ends O σ ε F C p Z j) ≤ 2 * #(newErrors z Z
      (grown ends O σ ε (start j + i)) (grown ends O σ ε (start j + i + 1))) := by
  classical
  set t := start j + i with ht
  have htj : start j ≤ t := Nat.le_add_right _ _
  have htj' : t ≤ start (j + 1) := by rw [start_succ]; omega
  -- the cluster at the time `t` around the only active cluster
  have hchoice : ∀ N ∈ solo ends O σ ε F C p Z j, ∃ a ∈ N,
      IsActive O σ (cluster ends (grown ends O σ ε (start j)) a) ∧
      cluster ends (grown ends O σ ε t) a ⊆ N ∧
      ∑ w ∈ cluster ends (grown ends O σ ε t) a, relBd ends O (Z.piecewise C 0) w = 1 := by
    intro N hN
    obtain ⟨hN', hcard⟩ := mem_filter.1 hN
    obtain ⟨⟨v, rfl⟩, -⟩ := mem_act.1 hN'
    obtain ⟨S, hS⟩ := card_eq_one.1 hcard
    have hSm : S ∈ (act ends O σ ε F C p Z j).filter
        (· ⊆ cluster ends (grown ends O σ ε (start (j + 1))) v) := by rw [hS]; simp
    obtain ⟨hSa, hSN⟩ := mem_filter.1 hSm
    obtain ⟨⟨a, rfl⟩, hact, -⟩ := mem_act.1 hSa
    have haN := hSN (self_mem_cluster _ a)
    have hsub : cluster ends (grown ends O σ ε t) a ⊆
        cluster ends (grown ends O σ ε (start (j + 1))) v := cluster_subset (grown_mono htj') haN
    refine ⟨a, haN, hact, hsub, ?_⟩
    rw [sum_part_eq_card hO hs hZ hP hCσ htj a]
    have h1 : (act ends O σ ε F C p Z j).filter (· ⊆ cluster ends (grown ends O σ ε t) a) =
        {cluster ends (grown ends O σ ε (start j)) a} := by
      ext S
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have : S ∈ (act ends O σ ε F C p Z j).filter
            (· ⊆ cluster ends (grown ends O σ ε (start (j + 1))) v) :=
          mem_filter.2 ⟨h1, h2.trans hsub⟩
        rw [hS] at this
        exact mem_singleton.1 this
      · rintro rfl
        exact ⟨hSa, cluster_mono (grown_mono htj) a⟩
    rw [h1, card_singleton, Nat.cast_one]
  rcases (solo ends O σ ε F C p Z j).eq_empty_or_nonempty with h0 | ⟨N₀, hN₀⟩
  · rw [h0]; simp
  have : Nonempty V := ⟨(hchoice N₀ hN₀).choose⟩
  choose! a haN hact hsub hsum using hchoice
  have hinj : Set.InjOn (fun N => cluster ends (grown ends O σ ε t) (a N))
      (solo ends O σ ε F C p Z j) := by
    intro N hN N' hN' h
    have h0 : cluster ends (grown ends O σ ε t) (a N) =
        cluster ends (grown ends O σ ε t) (a N') := h
    have h1 := hsub N' hN' (h0 ▸ self_mem_cluster _ (a N))
    obtain ⟨⟨v, rfl⟩, -⟩ := mem_act.1 (mem_filter.1 hN).1
    obtain ⟨⟨v', rfl⟩, -⟩ := mem_act.1 (mem_filter.1 hN').1
    rw [← cluster_eq_of_mem (haN _ hN), ← cluster_eq_of_mem h1]
  rw [← card_image_of_injOn hinj]
  refine card_le_newErrors hO hZ hP hPz (hCσ.trans hzσ.symm) _ fun S hS => ?_
  obtain ⟨N, hN, rfl⟩ := mem_image.1 hS
  refine ⟨a N, rfl, ⟨a N, self_mem_cluster _ _, ?_⟩, hsum N hN⟩
  rw [base_eq j hi]
  exact hact N hN

omit [DecidableEq V] [DecidablePred O] in
/-- The errors grown in different rounds are different, and none is erased. -/
theorem sum_newErrors_le (M : ℕ) : ∑ t ∈ range M, #(newErrors z Z
      (grown ends O σ ε t) (grown ends O σ ε (t + 1))) ≤ #(Z.filter (z · ≠ 0) \ ε) := by
  classical
  rw [← card_biUnion]
  · refine card_le_card (biUnion_subset.2 fun t _ e he => ?_)
    obtain ⟨heZ, hz, -, h⟩ := mem_filter.1 he
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨heZ, hz⟩, fun hε => h (grown_mono (Nat.zero_le t) hε)⟩
  · intro t _ t' _ hne
    refine disjoint_left.2 fun e he he' => hne ?_
    obtain ⟨-, -, h1, h2⟩ := mem_filter.1 he
    obtain ⟨-, -, h1', h2'⟩ := mem_filter.1 he'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact h2' (grown_mono (Nat.succ_le_of_lt h) h1)
    · exact h2 (grown_mono (Nat.succ_le_of_lt h) h1')

/-- **The stages are paid for by the errors nearby.** -/
theorem sum_stage_le (hO : ∀ v, ¬ O v)
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hZ : IsUnionOfComponents ends O P Z) (hP : ∀ e, Pulled ends O σ ε F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) (hCσ : relBd ends O C = σ) (hzσ : relBd ends O z = σ) (J : ℕ) :
    ∑ j ∈ range (J + 1), 2 ^ j * #(act ends O σ ε F C p Z j) ≤
      14 * #(Z.filter (z · ≠ 0) \ ε) := by
  classical
  set a := fun j => #(act ends O σ ε F C p Z j) with ha
  set u := fun j => #(solo ends O σ ε F C p Z j) with hu
  set r := fun t => #(newErrors z Z (grown ends O σ ε t) (grown ends O σ ε (t + 1)))
    with hr
  -- the first stage
  have h0 : a 0 ≤ 2 * r 0 := by
    refine card_le_newErrors hO hZ hP hPz (hCσ.trans hzσ.symm) _ fun S hS => ?_
    obtain ⟨⟨v, rfl⟩, hact, hm⟩ := mem_act.1 hS
    refine ⟨v, rfl, ⟨v, self_mem_cluster _ v, hact⟩, ?_⟩
    rw [(sum_part hO hs hZ hP (start 0) v).1 hm, hCσ]
    exact hact.2
  have hrec : ∀ J, ∑ j ∈ range (J + 1), 2 ^ j * a j + 2 * (2 ^ J * a J) ≤
      3 * a 0 + 4 * ∑ j ∈ range J, 2 ^ j * u j := by
    intro J
    induction J with
    | zero => simp; omega
    | succ J ih =>
      have h1 := three_mul_card_act_le hO hs hZ hP hCσ (j := J)
      have h2 : 2 ^ J * (3 * a (J + 1)) ≤ 2 ^ J * (a J + 2 * u J) := Nat.mul_le_mul_left _ h1
      rw [sum_range_succ, sum_range_succ (fun j => 2 ^ j * u j), pow_succ]
      nlinarith
  have hpay : ∀ J, ∑ j ∈ range J, 2 ^ j * u j ≤ 2 * ∑ t ∈ range (start J), r t := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ, start_succ, sum_range_add, mul_add]
      refine Nat.add_le_add ih ?_
      rw [mul_sum]
      calc 2 ^ J * u J = ∑ _i ∈ range (2 ^ J), u J := by rw [sum_const, card_range, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun i hi => card_solo_le hO hs hZ hP hPz hCσ hzσ J (mem_range.1 hi)
  have h1 := hrec J
  have h2 := hpay J
  have h3 : ∑ t ∈ range (start J), r t ≤ #(Z.filter (z · ≠ 0) \ ε) := sum_newErrors_le _
  have h4 : r 0 ≤ #(Z.filter (z · ≠ 0) \ ε) := by
    have := sum_newErrors_le (ends := ends) (O := O) (σ := σ) (ε := ε) (z := z) (Z := Z) 1
    simpa using this
  have h5 : ∑ j ∈ range (J + 1), 2 ^ j * a j ≤ 14 * #(Z.filter (z · ≠ 0) \ ε) := by omega
  exact h5

/-! ### The number of pulled edges -/

/-- One round, for any property `Q` of clusters: if every cluster of `X` without `Q` and without a
vertex of `B` that is left by an edge of `Y` is left by two, the clusters with `Q` are left by at
most `2 + |B|` edges of `Y` on average. This is `UnionFind.round_le` for `Q = IsActive`. -/
theorem round_le_of {Q : Finset V → Prop} [DecidablePred Q] {X Y : Finset E}
    (hF : IsForest ends O F) (hs : Spans ends O X (F ∩ X)) (hYF : Y ⊆ F)
    (hY : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1) (B : Finset V)
    (hdeg : ∀ S ∈ touched ends O X Y, ¬ Q S → (∀ b ∈ B, b ∉ S) →
      2 ≤ #(Y.filter (Crosses ends S))) :
    ∑ S ∈ (touched ends O X Y).filter Q, #(Y.filter (Crosses ends S)) ≤
      (2 + #B) * #((touched ends O X Y).filter Q) := by
  classical
  set 𝒮 := touched ends O X Y
  set 𝒜 := 𝒮.filter Q
  set ℐ := 𝒮.filter fun S => ¬ Q S
  have h1 : #𝒜 + #ℐ = #𝒮 := card_filter_add_card_filter_not _
  have h2 : ∑ S ∈ 𝒜, #(Y.filter (Crosses ends S)) + ∑ S ∈ ℐ, #(Y.filter (Crosses ends S)) =
      ∑ S ∈ 𝒮, #(Y.filter (Crosses ends S)) := sum_filter_add_sum_filter_not _ _ _
  have h3 : ∑ S ∈ 𝒮, #(Y.filter (Crosses ends S)) ≤ 2 * #Y := sum_degree_le X Y
  have h4 : #Y ≤ #𝒮 := card_le_card_touched hF hs hYF hY
  have h5 : 2 * #ℐ ≤ ∑ S ∈ ℐ, #(Y.filter (Crosses ends S)) + #B := by
    have h6 : #(ℐ.filter fun S => S ∈ B.image (cluster ends X)) ≤ #B :=
      (card_le_card fun S hS => (mem_filter.1 hS).2).trans card_image_le
    have h7 : 2 * #ℐ ≤ ∑ S ∈ ℐ, (#(Y.filter (Crosses ends S)) +
        if S ∈ B.image (cluster ends X) then 1 else 0) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun S hS => ?_
      obtain ⟨hS, hin⟩ := mem_filter.1 hS
      have hpos : 1 ≤ #(Y.filter (Crosses ends S)) := by
        obtain ⟨e, he, hcr⟩ := (mem_touched.1 hS).2.2
        exact card_pos.2 ⟨e, mem_filter.2 ⟨he, hcr⟩⟩
      split_ifs with hB
      · omega
      · refine hdeg S hS hin fun b hb hbS => hB ?_
        obtain ⟨⟨v, rfl⟩, -⟩ := mem_touched.1 hS
        exact mem_image.2 ⟨b, hb, cluster_eq_of_mem hbS⟩
    rw [sum_add_distrib, ← card_filter] at h7
    exact h7.trans (Nat.add_le_add_left h6 _)
  rcases 𝒜.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  · have h8 : #B ≤ #B * #𝒜 := Nat.le_mul_of_pos_right _ (card_pos.2 h0)
    have h9 : (2 + #B) * #𝒜 = 2 * #𝒜 + #B * #𝒜 := by ring
    omega

/-- In one round of the stage `j` at most `(2 + |B|) k j` pulled edges of `Z` are grown. -/
theorem card_new_pulled_le (hO : ∀ v, ¬ O v) (hF : IsForest ends O F)
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hC : C ∈ supp F) (hCσ : relBd ends O C = σ) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Pulled ends O σ ε F C p e → P e) (j : ℕ) {i : ℕ} (hi : i < 2 ^ j) {W : Finset E}
    (hW : ∀ e, e ∈ W ↔ e ∈ Z ∧ Pulled ends O σ ε F C p e) :
    #(W.filter fun e => e ∈ grown ends O σ ε (start j + i + 1) ∧
      e ∉ grown ends O σ ε (start j + i)) ≤ (2 + #B) * #(act ends O σ ε F C p Z j) := by
  classical
  set t := start j + i with ht
  set X := grown ends O σ ε t with hX
  have hbase : Doubling.base ends O σ ε t = grown ends O σ ε (start j) := base_eq j hi
  have hWF : ∀ e ∈ W, e ∈ F := fun e he => ((hW e).1 he).2.mem_forest hC hp
  set Y := W.filter (· ∉ X) with hYdef
  set Q : Finset V → Prop := fun S => ∃ a ∈ S,
    IsActive O σ (cluster ends (Doubling.base ends O σ ε t) a) with hQ
  have hYcr : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1 := fun e he =>
    notMem_cluster_of_forest hF (hs t) (hWF e (mem_filter.1 he).1) (mem_filter.1 he).2
  have hround := round_le_of (Q := Q) (X := X) (Y := Y) hF (hs t)
    (fun e he => hWF e (mem_filter.1 he).1) hYcr B fun S hS hcold hBS => ?_
  · -- every new edge leaves a hot cluster
    have h1 : #(W.filter fun e => e ∈ grown ends O σ ε (t + 1) ∧ e ∉ X) ≤
        ∑ S ∈ (touched ends O X Y).filter Q, #(Y.filter (Crosses ends S)) := by
      calc #(W.filter fun e => e ∈ grown ends O σ ε (t + 1) ∧ e ∉ X)
          = ∑ _e ∈ W.filter (fun e => e ∈ grown ends O σ ε (t + 1) ∧ e ∉ X), 1 := by simp
        _ ≤ ∑ e ∈ W.filter (fun e => e ∈ grown ends O σ ε (t + 1) ∧ e ∉ X),
              #(((touched ends O X Y).filter Q).filter fun S => Crosses ends S e) := by
            refine sum_le_sum fun e he => ?_
            obtain ⟨heW, he1, he0⟩ := mem_filter.1 he
            have heY : e ∈ Y := mem_filter.2 ⟨heW, he0⟩
            have hcr := hYcr e heY
            rcases hot_of_new he1 he0 with h | h
            · refine card_pos.2 ⟨cluster ends X (ends e).1, ?_⟩
              have h2 : Crosses ends (cluster ends X (ends e).1) e := fun h' =>
                hcr (h'.1 (self_mem_cluster _ _))
              exact mem_filter.2 ⟨mem_filter.2 ⟨mem_touched.2 ⟨⟨_, rfl⟩, fun v _ => hO v, e, heY,
                h2⟩, h⟩, h2⟩
            · refine card_pos.2 ⟨cluster ends X (ends e).2, ?_⟩
              have h2 : Crosses ends (cluster ends X (ends e).2) e := fun h' =>
                hcr (mem_cluster.2 (mem_cluster.1 (h'.2 (self_mem_cluster _ _))).symm)
              exact mem_filter.2 ⟨mem_filter.2 ⟨mem_touched.2 ⟨⟨_, rfl⟩, fun v _ => hO v, e, heY,
                h2⟩, h⟩, h2⟩
        _ ≤ ∑ e ∈ Y, #(((touched ends O X Y).filter Q).filter fun S => Crosses ends S e) :=
            sum_le_sum_of_subset fun e he => by
              obtain ⟨heW, -, he0⟩ := mem_filter.1 he
              exact mem_filter.2 ⟨heW, he0⟩
        _ = _ := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).symm
    refine h1.trans (hround.trans (Nat.mul_le_mul_left _ ?_))
    -- different hot clusters contain different active clusters of the beginning
    have hchoice : ∀ S ∈ (touched ends O X Y).filter Q, ∃ a ∈ S,
        cluster ends (grown ends O σ ε (start j)) a ∈ act ends O σ ε F C p Z j := by
      intro S hS
      obtain ⟨hSt, hSQ⟩ := mem_filter.1 hS
      obtain ⟨⟨v, rfl⟩, -, e, heY, hcr⟩ := mem_touched.1 hSt
      obtain ⟨heZ, hep⟩ := (hW e).1 (mem_filter.1 heY).1
      obtain ⟨a, ha, h1, h2⟩ := exists_met_active hO hF hs hZ hP hSQ ⟨e, heZ, hep, hcr⟩
      rw [hbase] at h1 h2
      exact ⟨a, ha, mem_act.2 ⟨⟨a, rfl⟩, h1, h2⟩⟩
    rcases ((touched ends O X Y).filter Q).eq_empty_or_nonempty with h0 | ⟨S₀, hS₀⟩
    · rw [h0]; simp
    have : Nonempty V := ⟨(hchoice S₀ hS₀).choose⟩
    choose! a haS haA using hchoice
    refine card_le_card_of_injOn (fun S => cluster ends (grown ends O σ ε (start j)) (a S))
      haA fun S hS S' hS' h => ?_
    obtain ⟨⟨v, rfl⟩, -⟩ := mem_touched.1 (mem_filter.1 (mem_coe.1 hS)).1
    obtain ⟨⟨v', rfl⟩, -⟩ := mem_touched.1 (mem_filter.1 (mem_coe.1 hS')).1
    have h1 : a (cluster ends X v) ∈
        cluster ends (grown ends O σ ε (start j)) (a (cluster ends X v')) := by
      have h0 : cluster ends (grown ends O σ ε (start j)) (a (cluster ends X v)) =
        cluster ends (grown ends O σ ε (start j)) (a (cluster ends X v')) := h
      rw [← h0]
      exact self_mem_cluster _ _
    have h2 := cluster_subset (grown_mono (Nat.le_add_right (start j) i))
      (haS _ (mem_coe.1 hS')) h1
    rw [← cluster_eq_of_mem (haS _ (mem_coe.1 hS)), ← cluster_eq_of_mem h2]
  · -- a cold cluster is left by two pulled edges
    obtain ⟨⟨v, rfl⟩, -, f, hf, hfN⟩ := mem_touched.1 hS
    obtain ⟨hfW, -⟩ := mem_filter.1 hf
    obtain ⟨hfZ, hfp⟩ := (hW f).1 hfW
    have h1 : ∑ w ∈ cluster ends X v, relBd ends O C w = 0 := by
      rw [hCσ]
      refine sum_eq_zero_of_clusters (X := Doubling.base ends O σ ε t)
        (fun u hu => cluster_subset (base_subset t) hu) fun u hu => ?_
      by_contra h
      exact hcold ⟨u, hu, fun w _ => hO w, F2.eq_one_of_ne_zero h⟩
    have h2 : ∑ w ∈ cluster ends X v, relBd ends O p w = 0 := by
      refine sum_eq_zero fun w hw => ?_
      by_contra h
      exact hBS w (hB w h) hw
    obtain ⟨g, hgf, hgl, hgN⟩ := hfp.exists_ne hO hF hcold h1 h2 hfN
    have hgZ := mem_of_crosses hO hs hZ hP hfp hgl hfN hgN hfZ
    refine one_lt_card.2 ⟨f, mem_filter.2 ⟨hf, hfN⟩, g, ?_, hgf.symm⟩
    exact mem_filter.2 ⟨mem_filter.2 ⟨(hW g).2 ⟨hgZ, hgl⟩,
      fun h => not_crosses_of_mem h v hgN⟩, hgN⟩

/-- **The primal–dual bound for doubling growth.** If the growth forest consists of edges grown
before the stage `J + 1`, the pulled edges of `Z` outside the erasure number at most `14 (2 + |B|)`
times the errors of `Z` outside the erasure. -/
theorem card_pulled_le (hO : ∀ v, ¬ O v) (hF : IsForest ends O F) {J : ℕ}
    (hFJ : F ⊆ grown ends O σ ε (start (J + 1)))
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t))
    (hC : C ∈ supp F) (hCσ : relBd ends O C = σ) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Pulled ends O σ ε F C p e → P e) (hPz : ∀ e, z e ≠ 0 → P e)
    (hzσ : relBd ends O z = σ) {W : Finset E}
    (hW : ∀ e, e ∈ W ↔ e ∈ Z ∧ Pulled ends O σ ε F C p e) :
    #(W \ ε) ≤ (2 + #B) * (14 * #(Z.filter (z · ≠ 0) \ ε)) := by
  classical
  set new := fun t => W.filter fun e => e ∈ grown ends O σ ε (t + 1) ∧ e ∉ grown ends O σ ε t
  have h1 : #(W \ ε) ≤ ∑ t ∈ range (start (J + 1)), #(new t) := by
    refine (card_le_card fun e he => ?_).trans card_biUnion_le
    obtain ⟨heW, heε⟩ := mem_sdiff.1 he
    have hein : ∃ t, e ∈ grown ends O σ ε t :=
      ⟨_, hFJ (((hW e).1 heW).2.mem_forest hC hp)⟩
    have h0 : Nat.find hein ≠ 0 := fun h => heε (by
      have := Nat.find_spec hein
      rwa [h] at this)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hle : Nat.find hein ≤ start (J + 1) :=
      Nat.find_min' hein (hFJ (((hW e).1 heW).2.mem_forest hC hp))
    refine mem_biUnion.2 ⟨t, mem_range.2 (by omega), mem_filter.2 ⟨heW, ?_, ?_⟩⟩
    · have := Nat.find_spec hein; rwa [ht] at this
    · exact Nat.find_min hein (by omega)
  have h2 : ∀ J, ∑ t ∈ range (start J), #(new t) ≤
      (2 + #B) * ∑ j ∈ range J, 2 ^ j * #(act ends O σ ε F C p Z j) := by
    intro J
    induction J with
    | zero => simp [start]
    | succ J ih =>
      rw [start_succ, sum_range_add, sum_range_succ, mul_add]
      refine Nat.add_le_add ih ?_
      calc ∑ i ∈ range (2 ^ J), #(new (start J + i))
          ≤ ∑ _i ∈ range (2 ^ J), (2 + #B) * #(act ends O σ ε F C p Z J) :=
            sum_le_sum fun i hi => card_new_pulled_le hO hF hs hC hCσ hp hB hZ hP J
              (mem_range.1 hi) hW
        _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring
  exact h1.trans ((h2 (J + 1)).trans
    (Nat.mul_le_mul_left _ (sum_stage_le hO hs hZ hP hPz hCσ hzσ J)))

end Pulled

end UnionFind.Doubling
