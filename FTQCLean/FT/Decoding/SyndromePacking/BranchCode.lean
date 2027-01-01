/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.CircuitPacking

/-!
# Binary codes from finite branching trees

A word of length `n` over an alphabet of size `b` selects one path.
The tree branches at its first `h` levels, followed by unary chains.
The bit at each nonterminal node must equal the parity of the child
bits. A path is therefore in the kernel, and every kernel word
containing the root has weight at least `n`.

The number of sites grows exponentially in the branching depth.
The objective here is recovery of a specified bit under local stochastic
noise, with fixed row and column bounds.
-/

open Finset Matrix

namespace SyndromePacking.BranchCode

variable {b n h : ℕ} [NeZero b]

/-- Only letters strictly before both the current level and the branching
cutoff matter. Later letters in a node label are zero. -/
abbrev Node (b n h : ℕ) [NeZero b] :=
  {x : Fin n × (Fin n → Fin b) // ∀ j : Fin n, min x.1.val h ≤ j.val → x.2 j = 0}

abbrev level (x : Node b n h) : Fin n := x.val.1

abbrev word (x : Node b n h) : Fin n → Fin b := x.val.2

/-- The prefix at a given level along a path. -/
def node (h : ℕ) (w : Fin n → Fin b) (i : Fin n) : Node b n h :=
  ⟨(i, fun j => if j.val < min i.val h then w j else 0),
    fun _ hj => ite_eq_right (not_lt_of_ge hj)⟩

@[simp]
theorem level_node (h : ℕ) (w : Fin n → Fin b) (i : Fin n) : level (node h w i) = i := rfl

theorem node_injective (h : ℕ) (w : Fin n → Fin b) : Function.Injective (node h w) :=
  fun _ _ he => congrArg level he

theorem word_node (w : Fin n → Fin b) (i j : Fin n) :
    word (node h w i) j = if j.val < min i.val h then w j else 0 := rfl

theorem node_eq_iff (x : Node b n h) (w : Fin n → Fin b) :
    node h w (level x) = x ↔ ∀ j : Fin n, j.val < min (level x).val h → w j = word x j := by
  constructor
  · intro he j hj
    have ht := congrArg (fun y => word y j) he
    simpa only [word_node, ite_eq_left hj] using ht
  · intro hw
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    change word (node h w (level x)) j = word x j
    rw [word_node]
    split
    · exact hw j ‹_›
    · exact (x.property j (le_of_not_gt ‹_›)).symm

/-- Child relation for both branching levels and unary tails. -/
def Child (x y : Node b n h) : Prop :=
  (level y).val = (level x).val + 1 ∧ node h (word y) (level x) = x

instance (x y : Node b n h) : Decidable (Child x y) := by unfold Child; infer_instance

def children (x : Node b n h) := univ.filter (Child x)

@[simp]
theorem mem_children {x y : Node b n h} : y ∈ children x ↔ Child x y := by simp [children]

theorem child_unique {x y z : Node b n h} (hy : Child x y) (hz : Child x z)
    (he : (level x).val < h → word y (level x) = word z (level x)) : y = z := by
  have h₁ := (node_eq_iff _ _).mp hy.2
  have h₂ := (node_eq_iff _ _).mp hz.2
  have hy' := hy.1
  have hz' := hz.1
  refine Subtype.ext (Prod.ext (show level y = level z from Fin.ext (hy'.trans hz'.symm))
    (funext fun j => ?_))
  change word y j = word z j
  by_cases hj : j.val < min (level x).val h
  · exact (h₁ j hj).trans (h₂ j hj).symm
  by_cases hj' : j = level x ∧ (level x).val < h
  · rw [hj'.1]
    exact he hj'.2
  have hn : j.val ≠ (level x).val ∨ h ≤ (level x).val :=
    or_iff_not_imp_left.mpr fun hs => le_of_not_gt fun hlt => hj' ⟨Fin.ext (not_ne_iff.mp hs), hlt⟩
  exact (y.property j (by change min (level y).val h ≤ _; omega)).trans
    (z.property j (by change min (level z).val h ≤ _; omega)).symm

theorem parent_unique {x y z : Node b n h} (hx : Child x z) (hy : Child y z) : x = y := by
  have he : level x = level y := Fin.ext (Nat.succ.inj (hx.1.symm.trans hy.1))
  exact hx.2.symm.trans (he ▸ hy.2 : node h (word z) (level x) = y)

theorem children_card (x : Node b n h) : #(children x) ≤ b := by
  have hin : Set.InjOn (fun y : Node b n h => word y (level x)) (children x : Set _) :=
    fun _ hy _ hz he => child_unique (mem_children.mp hy) (mem_children.mp hz) (fun _ => he)
  rw [← card_image_of_injOn hin]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Leaves have a zero row. -/
def row (x : Node b n h) :=
  if (level x).val + 1 < n then insert x (children x) else ∅

def H (b n h : ℕ) [NeZero b] : Matrix (Node b n h) (Node b n h) F2 :=
  Matrix.of fun x => F2.indicator (row x)

theorem check_eval (x : Node b n h) (f : Node b n h → F2) :
    (H b n h *ᵥ f) x = ∑ y ∈ row x, f y := by
  simp only [mulVec, dotProduct, H, of_apply, F2.indicator_apply, ite_mul, one_mul, zero_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem row_width : (H b n h).RowWeightLe (b + 1) := by
  intro x
  change hammingNorm (F2.indicator (row x)) ≤ _
  rw [F2.hammingNorm_indicator, row]
  split
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right (children_card x) 1)
  · simp

theorem column_width : (H b n h).ColWeightLe 2 := by
  intro y
  let A := univ.filter fun x => Child x y
  have hA : #A ≤ 1 := card_le_one.mpr fun _ hx _ hz =>
    parent_unique (mem_filter.mp hx).2 (mem_filter.mp hz).2
  rw [← F2.card_support]
  refine (card_le_card (t := insert y A) ?_).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right hA 1))
  intro x hx
  have hm : y ∈ row x := by
    have hn := F2.mem_support.mp hx
    change F2.indicator (row x) y ≠ 0 at hn
    simpa using hn
  unfold row at hm
  split at hm
  · rcases mem_insert.mp hm with rfl | hxy
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, mem_children.mp hxy⟩)
  · exact (notMem_empty _ hm).elim

/-- Select a set of levels on the given path. -/
def pattern (h : ℕ) (w : Fin n → Fin b) (T : Finset (Fin n)) := T.image (node h w)

def path (h : ℕ) (w : Fin n → Fin b) := pattern h w univ

theorem mem_pattern {x : Node b n h} {w : Fin n → Fin b} {T : Finset (Fin n)} :
    x ∈ pattern h w T ↔ level x ∈ T ∧ node h w (level x) = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨hi, rfl⟩
  · rintro ⟨hi, he⟩
    exact mem_image.mpr ⟨_, hi, he⟩

theorem mem_path {x : Node b n h} {w : Fin n → Fin b} :
    x ∈ path h w ↔ node h w (level x) = x := by
  rw [path, mem_pattern, and_iff_right (mem_univ _)]

@[simp]
theorem card_pattern (h : ℕ) (w : Fin n → Fin b) (T : Finset (Fin n)) :
    #(pattern h w T) = #T :=
  card_image_of_injective _ (node_injective h w)

@[simp]
theorem card_path (h : ℕ) (w : Fin n → Fin b) : #(path h w) = n := by simp [path]

theorem pattern_sdiff (h : ℕ) (w : Fin n → Fin b) (T : Finset (Fin n)) :
    pattern h w (univ \ T) = path h w \ pattern h w T := by
  ext x
  rw [mem_sdiff, mem_path, mem_pattern, mem_pattern, mem_sdiff]
  simp only [mem_univ, true_and]
  tauto

theorem node_word_node (w : Fin n → Fin b) {i j : Fin n} (hij : i ≤ j) :
    node h (word (node h w j)) i = node h w i := by
  apply (node_eq_iff (node h w i) _).mpr
  intro k hk
  rw [level_node] at hk
  rw [word_node, word_node, ite_eq_left hk, ite_eq_left]
  exact lt_of_lt_of_le hk (min_le_min_right _ hij)

theorem row_inter (x : Node b n h) (w : Fin n → Fin b) (hx : (level x).val + 1 < n) :
    children x ∩ path h w =
      if x ∈ path h w then {node h w ⟨(level x).val + 1, hx⟩} else ∅ := by
  let j : Fin n := ⟨(level x).val + 1, hx⟩
  have he : node h (word (node h w j)) (level x) = node h w (level x) :=
    node_word_node w (Nat.le_succ _)
  ext y
  constructor
  · intro hy
    obtain ⟨hc, hm⟩ := mem_inter.mp hy
    obtain ⟨hj, hp⟩ := mem_children.mp hc
    have hz : node h w j = y := (congrArg (node h w) (Fin.ext hj.symm)).trans (mem_path.mp hm)
    rw [← hz] at hp
    rw [he] at hp
    rw [ite_eq_left (mem_path.mpr hp)]
    exact mem_singleton.mpr hz.symm
  · intro hy
    split at hy
    next hm =>
      have hz : y = node h w j := mem_singleton.mp hy
      rw [hz]
      exact mem_inter.mpr ⟨mem_children.mpr ⟨rfl, he.trans (mem_path.mp hm)⟩, mem_path.mpr rfl⟩
    next => exact (notMem_empty y hy).elim

/-- Complete paths are undetectable. -/
theorem path_kernel (h : ℕ) (w : Fin n → Fin b) :
    fiber (H b n h) 0 (path h w) := by
  funext x
  rw [check_eval, row]
  split
  next hx =>
    have hn : x ∉ children x := fun hh => by have := (mem_children.mp hh).1; omega
    rw [sum_insert hn, F2.indicator_apply]
    simp only [F2.indicator_apply, sum_ite_mem, row_inter x w hx]
    split <;> simp [CharTwo.add_self_eq_zero]
  next => rw [sum_empty, Pi.zero_apply]

theorem exists_child {D : Finset (Node b n h)} (hD : fiber (H b n h) 0 D)
    {x : Node b n h} (hm : x ∈ D) (hx : (level x).val + 1 < n) :
    ∃ y ∈ D, Child x y := by
  have he := congrFun hD x
  have hn : x ∉ children x := fun hh => by have := (mem_children.mp hh).1; omega
  rw [check_eval, row, ite_eq_left hx, sum_insert hn, F2.indicator_apply, ite_eq_left hm,
    Pi.zero_apply] at he
  have hne : ∑ y ∈ children x, F2.indicator D y ≠ 0 := by
    intro hz
    rw [hz, add_zero] at he
    exact one_ne_zero he
  obtain ⟨y, hy, hy'⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact ⟨y, by simpa using hy', mem_children.mp hy⟩

theorem levels {D : Finset (Node b n h)} (hD : fiber (H b n h) 0 D) {x : Node b n h}
    (hm : x ∈ D) : Ici (level x) ⊆ D.image level := by
  intro i hi
  have hle := mem_Ici.mp hi
  suffices ∀ k : ℕ, ∀ hk : k < n, (level x).val ≤ k → (⟨k, hk⟩ : Fin n) ∈ D.image level from
    this _ i.isLt hle
  intro k
  induction k with
  | zero =>
    intro hk h
    exact mem_image.mpr ⟨x, hm, Fin.ext (Nat.eq_zero_of_le_zero h)⟩
  | succ k ih =>
    intro hk h
    rcases h.eq_or_lt with he | he
    · exact mem_image.mpr ⟨x, hm, Fin.ext he⟩
    obtain ⟨y, hy, hy'⟩ := mem_image.mp (ih (by omega) (Nat.le_of_lt_succ he))
    obtain ⟨z, hz, hzy⟩ := exists_child hD hy (by rw [hy']; exact hk)
    exact mem_image.mpr ⟨z, hz, Fin.ext (by rw [hzy.1, hy'])⟩

theorem depth_bound {D : Finset (Node b n h)} (hD : fiber (H b n h) 0 D)
    {x : Node b n h} (hm : x ∈ D) : n - (level x).val ≤ #D :=
  (Fin.card_Ici _).symm.le.trans ((card_le_card (levels hD hm)).trans card_image_le)

/-- On a unary tail, a selected node forces its parent. -/
theorem parent_of_tail {D : Finset (Node b n h)} (hD : fiber (H b n h) 0 D)
    {y : Node b n h} (hy : y ∈ D) (hl : h < (level y).val) :
    ∃ x ∈ D, (level x).val < (level y).val := by
  let i : Fin n := ⟨(level y).val - 1, by omega⟩
  let x := node h (word y) i
  have he : (level x).val = (level y).val - 1 := rfl
  have hc : Child x y := ⟨by omega, rfl⟩
  have heq : children x = {y} := by
    ext z
    rw [mem_children, mem_singleton]
    exact ⟨fun hz => child_unique hz hc (by intro; omega), fun hz => hz ▸ hc⟩
  have hnxy : x ∉ ({y} : Finset _) := by
    intro hh
    have := congrArg level (mem_singleton.mp hh)
    omega
  have hs := congrFun hD x
  rw [check_eval, row, ite_eq_left (by omega), heq, sum_insert hnxy,
    sum_singleton, F2.indicator_apply D y, ite_eq_left hy, Pi.zero_apply] at hs
  refine ⟨x, ?_, by omega⟩
  by_contra hn
  simp [hn] at hs

/-- Every nonzero kernel word has weight at least the length of the
unbranched tail, even if it avoids the root. -/
theorem tail_distance {D : Finset (Node b n h)} (hD : fiber (H b n h) 0 D)
    (hne : D.Nonempty) : n - h ≤ #D := by
  obtain ⟨x, hx, hm⟩ := exists_min_image D (fun x => (level x).val) hne
  have hle : (level x).val ≤ h := by
    by_contra! hn
    obtain ⟨y, hy, hl⟩ := parent_of_tail hD hx hn
    exact hl.not_ge (hm y hy)
  exact (Nat.sub_le_sub_left hle n).trans (depth_bound hD hx)

/-- The number of words whose path passes through a particular vertex. -/
theorem count_paths (x : Node b n h) :
    #{w : Fin n → Fin b | x ∈ path h w} = b ^ (n - min (level x).val h) := by
  let i : Fin n := ⟨min (level x).val h, by omega⟩
  have he : (univ.filter fun w : Fin n → Fin b => x ∈ path h w) =
      Fintype.piFinset fun j => if j < i then {word x j} else (univ : Finset (Fin b)) := by
    ext w
    rw [mem_filter, and_iff_right (mem_univ _), mem_path, node_eq_iff, Fintype.mem_piFinset]
    refine forall_congr' fun j => ?_
    by_cases hj : j < i
    · rw [ite_eq_left hj, mem_singleton]
      exact ⟨fun h => h hj, fun h _ => h⟩
    · rw [ite_eq_right hj]
      exact iff_of_true (fun h => (hj h).elim) (mem_univ _)
  rw [he, Fintype.card_piFinset]
  have hcard (j : Fin n) :
      #(if j < i then {word x j} else (univ : Finset (Fin b))) = if j < i then 1 else b := by
    split <;> simp
  simp_rw [hcard]
  rw [prod_ite, prod_const_one, one_mul, prod_const,
    show (univ.filter fun j => ¬j < i) = Ici i by ext; simp, Fin.card_Ici]

variable [NeZero n]

def root (b n h : ℕ) [NeZero b] [NeZero n] : Node b n h := node h 0 0

theorem root_mem (h : ℕ) (w : Fin n → Fin b) : root b n h ∈ path h w := by
  rw [mem_path, node_eq_iff]
  simp [root]

/-- The observed bit at the root has distance exactly the path length. -/
theorem root_distance {D : Finset (Node b n h)} (hD : fiber (H b n h) 0 D)
    (hm : root b n h ∈ D) : n ≤ #D := by
  simpa [root] using depth_bound hD hm

/-- An ordinary binary distance problem with one logical observable. -/
def problem (b n h : ℕ) [NeZero b] [NeZero n] : DistProblem (Node b n h) Unit (Node b n h) :=
  ⟨H b n h, Parity.check {root b n h}⟩

theorem logical_eval (f : Node b n h → F2) (x : Unit) :
    ((problem b n h).L *ᵥ f) x = f (root b n h) := by
  change (Parity.check {root b n h} *ᵥ f) x = _
  rw [Parity.check_eval, sum_singleton]

theorem distance : (problem b n h).DistGE n := by
  intro f hf
  rw [← F2.card_support]
  refine root_distance (by rw [fiber, F2.indicator_support]; exact hf.1) (F2.mem_support.mpr ?_)
  intro he
  exact hf.2 (funext fun x => (logical_eval f x).trans he)

omit [NeZero n] in
/-- The path and its two complementary fault patterns have the expected
additive relation over the binary field. -/
theorem pattern_add (h : ℕ) (w : Fin n → Fin b) (T : Finset (Fin n)) :
    F2.indicator (pattern h w T) + F2.indicator (pattern h w (univ \ T)) =
      F2.indicator (path h w) := by
  have hs : pattern h w T ⊆ path h w := image_subset_image (subset_univ _)
  rw [pattern_sdiff, indicator_sdiff hs, add_left_comm, F2.vec_add_self, add_zero]

/-- A syndrome-only prediction of the root bit must be wrong on one
member of every complementary pair. No consistency assumption is required. -/
theorem ambiguous (δ : (Node b n h → F2) → F2) (w : Fin n → Fin b) (T : Finset (Fin n)) :
    let bad := fun D => δ (H b n h *ᵥ F2.indicator D) ≠ F2.indicator D (root b n h)
    bad (pattern h w T) ∨ bad (pattern h w (univ \ T)) := by
  let A := F2.indicator (pattern h w T)
  let B := F2.indicator (pattern h w (univ \ T))
  have hk := path_kernel h w
  rw [fiber, ← pattern_add h w T, mulVec_add] at hk
  have he : H b n h *ᵥ A = H b n h *ᵥ B := by
    rw [← add_zero (H b n h *ᵥ A), ← F2.vec_add_self (H b n h *ᵥ B), ← add_assoc, hk,
      zero_add]
  have hne : A (root b n h) + B (root b n h) = 1 := by
    change (A + B) _ = 1
    rw [show A + B = _ from pattern_add h w T, F2.indicator_apply, ite_eq_left (root_mem _ _)]
  change δ (H b n h *ᵥ A) ≠ A _ ∨ δ (H b n h *ᵥ B) ≠ B _
  by_contra! hf
  rw [← hf.1, ← hf.2, he, CharTwo.add_self_eq_zero] at hne
  exact zero_ne_one hne

/-- A strict majority of faults along one path forces the wrong root
decision for every minimum-weight decoder. -/
theorem majority {dec : Decoder (problem b n h)} (hd : dec.IsMinWeight)
    (w : Fin n → Fin b) (T : Finset (Fin n)) (ht : n < 2 * #T) :
    root b n h ∈ residual dec (pattern h w T) := by
  let A := F2.indicator (pattern h w T)
  let B := F2.indicator (pattern h w (univ \ T))
  let G := (problem b n h).H
  let E := dec.decode (G *ᵥ A)
  have hk : G *ᵥ (A + B) = 0 := by rw [show A + B = _ from pattern_add h w T]; exact path_kernel h w
  have he : G *ᵥ B = G *ᵥ A := by
    rw [mulVec_add, add_comm] at hk
    rw [← add_zero (G *ᵥ B), ← F2.vec_add_self (G *ᵥ A), ← add_assoc, hk, zero_add]
  have hle : hammingNorm E ≤ hammingNorm B := hd.2 _ _ he
  have hb : hammingNorm B = n - #T := by
    rw [F2.hammingNorm_indicator, card_pattern, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
  have ht' : hammingNorm (B + E) < n := by
    have hT := card_le_univ T
    rw [Fintype.card_fin] at hT
    have := hammingNorm_add_le B E
    omega
  by_contra hn
  have hz : (A + E) (root b n h) = 0 := not_ne_iff.mp (fun hx => hn (F2.mem_support.mpr hx))
  have hp : (B + E) (root b n h) = 1 := by
    have hadd : (B + E) + (A + E) = F2.indicator (path h w) := by
      rw [add_add_add_comm, F2.vec_add_self, add_zero, add_comm]
      exact pattern_add h w T
    have hm := congrFun hadd (root b n h)
    rw [Pi.add_apply, hz, add_zero, F2.indicator_apply, ite_eq_left (root_mem _ _)] at hm
    exact hm
  have hclose : fiber G 0 (F2.support (B + E)) := by
    rw [fiber, F2.indicator_support, mulVec_add, he, show G *ᵥ E = G *ᵥ A from hd.1 A,
      F2.vec_add_self]
  exact ht'.not_ge (root_distance hclose (F2.mem_support_iff_eq_one.mpr hp))

end SyndromePacking.BranchCode
