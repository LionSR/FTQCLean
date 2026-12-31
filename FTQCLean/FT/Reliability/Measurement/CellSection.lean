/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Classical.ExpanderCodes
import Mathlib.Data.Finset.Max

/-!
# Consistent representatives for small cell syndromes

A binary matrix L takes a data error to the parities of its cells. Assume
expansion for supports of size at most eight times the allowed number d
of damaged cells. Then differences with small lifts define an equivalence
relation on cell errors of weight at most d. Choose a representative of
least weight in each class and lift all differences from this origin.

Neighbours, support and the column estimate use the
definitions and results on expander codes in FTQCLean.
-/

open Matrix Finset ExpanderCode

namespace Reliability.CellSection

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Matrix κ ι F2} {d : ℕ}

/-- Only the range through weight 8d is needed. -/
def Expands (L : Matrix κ ι F2) (d : ℕ) : Prop :=
  ∀ v, hammingNorm v ≤ 8 * d → hammingNorm v ≤ 2 * hammingNorm (L *ᵥ v)

/-- A possible change of cells caused by a small data change. -/
def Related (L : Matrix κ ι F2) (d : ℕ) (s t : κ → F2) : Prop :=
  ∃ v, hammingNorm v ≤ 4 * d ∧ L *ᵥ v = s + t

variable {s t u : κ → F2}

omit [Fintype κ] in
theorem Related.refl (L : Matrix κ ι F2) (d : ℕ) (s : κ → F2) : Related L d s s :=
  ⟨0, by simp, by simp [F2.vec_add_self]⟩

omit [Fintype κ] in
theorem Related.symm (h : Related L d s t) : Related L d t s := by
  simpa only [Related, add_comm] using h

theorem Expands.trans (h : Expands L d) (hs : hammingNorm s ≤ d)
    (hu : hammingNorm u ≤ d) (hst : Related L d s t) (htu : Related L d t u) :
    Related L d s u := by
  obtain ⟨v, hv, hl⟩ := hst
  obtain ⟨w, hw, hr⟩ := htu
  have he : L *ᵥ (v + w) = s + u := by
    rw [mulVec_add, hl, hr, ← add_assoc, F2.vec_add_add_cancel]
  refine ⟨v + w, ?_, he⟩
  have h₀ := hammingNorm_add_le v w
  have h₁ := h (v + w) (by omega)
  rw [he] at h₁
  have h₂ := hammingNorm_add_le s u
  omega

theorem Expands.unique (h : Expands L d) {v w : ι → F2}
    (hv : hammingNorm v ≤ 4 * d) (hw : hammingNorm w ≤ 4 * d)
    (he : L *ᵥ v = L *ᵥ w) : v = w := by
  have ht := hammingNorm_add_le v w
  have hy := h (v + w) (by omega)
  rw [mulVec_add, he, F2.vec_add_self, hammingNorm_zero] at hy
  exact F2.vec_add_eq_zero_iff.mp (hammingNorm_eq_zero.mp (by omega))

private def component (L : Matrix κ ι F2) (d : ℕ) (s : κ → F2) : Finset (κ → F2) := by
  classical
  exact univ.filter (fun t => hammingNorm t ≤ d ∧ Related L d s t)

private theorem mem_component :
    t ∈ component L d s ↔ hammingNorm t ≤ d ∧ Related L d s t := by
  classical
  simp [component]

private theorem same_component (h : Expands L d) (hs : hammingNorm s ≤ d)
    (ht : hammingNorm t ≤ d) (he : Related L d s t) :
    component L d s = component L d t := by
  ext u
  rw [mem_component, mem_component]
  exact ⟨fun ⟨hu, hr⟩ => ⟨hu, h.trans ht hu he.symm hr⟩,
    fun ⟨hu, hr⟩ => ⟨hu, h.trans hs hu he hr⟩⟩

private def smallest (S : Finset (κ → F2)) (h : S.Nonempty) : κ → F2 :=
  (S.exists_min_image hammingNorm h).choose

private theorem smallest_spec (S : Finset (κ → F2)) (h : S.Nonempty) :
    smallest S h ∈ S ∧ ∀ x ∈ S, hammingNorm (smallest S h) ≤ hammingNorm x :=
  (S.exists_min_image hammingNorm h).choose_spec

private theorem nonempty (L : Matrix κ ι F2) (hs : hammingNorm s ≤ d) :
    (component L d s).Nonempty :=
  ⟨s, mem_component.mpr ⟨hs, Related.refl _ _ _⟩⟩

/-- An origin is a cell error of least weight in its component. -/
def origin (L : Matrix κ ι F2) (hs : hammingNorm s ≤ d) : κ → F2 :=
  smallest (component L d s) (nonempty L hs)

theorem origin_min (hs : hammingNorm s ≤ d) (ht : hammingNorm t ≤ d)
    (he : Related L d s t) : hammingNorm (origin L hs) ≤ hammingNorm t :=
  (smallest_spec _ (nonempty L hs)).2 _ (mem_component.mpr ⟨ht, he⟩)

theorem origin_mem (L : Matrix κ ι F2) (hs : hammingNorm s ≤ d) :
    hammingNorm (origin L hs) ≤ d ∧ Related L d s (origin L hs) :=
  mem_component.mp (smallest_spec _ (nonempty L hs)).1

theorem Expands.same_origin (h : Expands L d) (hs : hammingNorm s ≤ d)
    (ht : hammingNorm t ≤ d) (he : Related L d s t) :
    origin L hs = origin L ht := by
  unfold origin
  congr 1
  exact same_component h hs ht he

/-- The unique small data word from the chosen origin. -/
def select (L : Matrix κ ι F2) (hs : hammingNorm s ≤ d) : ι → F2 :=
  (origin_mem L hs).2.choose

theorem select_spec (L : Matrix κ ι F2) (hs : hammingNorm s ≤ d) :
    hammingNorm (select L hs) ≤ 4 * d ∧ L *ᵥ select L hs = s + origin L hs :=
  (origin_mem L hs).2.choose_spec

theorem Expands.select_zero (h : Expands L d) (hz : hammingNorm (0 : κ → F2) ≤ d) :
    select L hz = 0 := by
  have ho : origin L hz = 0 := by
    apply hammingNorm_eq_zero.mp
    have hu := origin_min hz hz (Related.refl L _ _)
    rw [hammingNorm_zero] at hu
    omega
  apply h.unique (select_spec L hz).1 (by simp)
  rw [(select_spec L hz).2, ho, zero_add, mulVec_zero]

/-- Every small data change between permitted cell errors is the difference
of their selected words. In particular selection is consistent around all loops. -/
theorem Expands.integrate (h : Expands L d) (hs : hammingNorm s ≤ d)
    (ht : hammingNorm t ≤ d) {v : ι → F2} (hv : hammingNorm v ≤ 4 * d)
    (he : L *ᵥ v = s + t) : select L hs + select L ht = v := by
  obtain ⟨h₁, a⟩ := select_spec L hs
  obtain ⟨h₂, b⟩ := select_spec L ht
  have hc := h.same_origin hs ht ⟨v, hv, he⟩
  have heq : L *ᵥ (select L hs + select L ht) = s + t := by
    rw [mulVec_add, a, b, hc, add_add_add_comm, F2.vec_add_self, add_zero]
  have h₃ := hammingNorm_add_le (select L hs) (select L ht)
  have h₄ := h (_ + _) (by omega : hammingNorm (select L hs + select L ht) ≤ 8 * d)
  rw [heq] at h₄
  have h₅ := hammingNorm_add_le s t
  exact h.unique (by omega) hv (heq.trans he.symm)

variable {τ : Type*}

/-- The representative in the data and the first set of pivots. It has
no support on the other pivots. -/
def representative (L : Matrix κ ι F2) (U : Matrix τ κ F2) (hs : hammingNorm s ≤ d) :
    (ι → F2) × (τ → F2) := (select L hs, U *ᵥ origin L hs)

theorem syndrome (L : Matrix κ ι F2) (U : Matrix τ κ F2) (hs : hammingNorm s ≤ d) :
    U *ᵥ (L *ᵥ (representative L U hs).1) + (representative L U hs).2 = U *ᵥ s := by
  simp only [representative, (select_spec L hs).2, mulVec_add, F2.vec_add_add_cancel]

theorem Expands.change (h : Expands L d) (U : Matrix τ κ F2)
    (hs : hammingNorm s ≤ d) (ht : hammingNorm t ≤ d)
    {v : ι → F2} (hv : hammingNorm v ≤ 4 * d) (he : L *ᵥ v = s + t) :
    representative L U hs + representative L U ht = (v, 0) := by
  ext
  · exact congrFun (h.integrate hs ht hv he) _
  · simp only [representative, Prod.snd_add, h.same_origin hs ht ⟨v, hv, he⟩,
      F2.vec_add_self]

variable [DecidableEq ι]

omit [Fintype ι] in
private def bits (S : Finset ι) : ι → F2 := fun i => if i ∈ S then 1 else 0

private theorem supp_bits (S : Finset ι) : F2.support (bits S) = S := by
  ext i
  simp [bits, F2.support]

private theorem norm_bits (S : Finset ι) : hammingNorm (bits S) = S.card := by
  rw [← F2.card_support, supp_bits]

private theorem smaller_word (v : ι → F2) {S : Finset ι} (hS : S ⊆ F2.support v) :
    hammingNorm (v + bits S) ≤ hammingNorm v := by
  rw [← F2.card_support, ← F2.card_support]
  apply card_le_card
  intro i hi
  by_cases hv : i ∈ F2.support v
  · exact hv
  have hn : i ∉ S := fun h => hv (hS h)
  have hi' := (mem_filter.mp hi).2
  have hv' : v i = 0 := by
    by_contra x
    exact hv (mem_filter.mpr ⟨mem_univ _, x⟩)
  simp [bits, hn, hv'] at hi'

private theorem origin_toggle (L : Matrix κ ι F2) (hs : hammingNorm s ≤ d)
    {S : Finset ι} (hS : S ⊆ F2.support (select L hs)) :
    hammingNorm (origin L hs) ≤ hammingNorm (origin L hs + L *ᵥ bits S) := by
  by_cases h : hammingNorm (origin L hs + L *ᵥ bits S) ≤ d
  · refine origin_min hs h ⟨select L hs + bits S, ?_, ?_⟩
    · exact (smaller_word _ hS).trans (select_spec L hs).1
    rw [mulVec_add, (select_spec L hs).2, add_assoc]
  exact (origin_mem L hs).1.trans (le_of_not_ge h)

omit [Fintype ι] [DecidableEq ι] in
private theorem half_overlap (a b c : κ → F2) (hle : hammingNorm a ≤ hammingNorm (a + b))
    (hmatch : ∀ i, b i ≠ 0 → (a + b) i = c i) :
    hammingNorm b ≤ 2 * hammingNorm c := by
  have ht : hammingNorm b + hammingNorm (a + b) ≤ hammingNorm a + 2 * hammingNorm c := by
    simp only [hammingNorm, card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : b i = 0
    · simp [h]
    have hm := hmatch i h
    by_cases h₁ : (a + b) i = 0
    · have ha : a i ≠ 0 := by
        intro he
        rw [Pi.add_apply, he, zero_add] at h₁
        exact h h₁
      simp only [ne_eq, h, h₁, ha, not_true_eq_false, not_false_eq_true,
        ite_false, ite_true]
      omega
    have hc : c i ≠ 0 := hm ▸ h₁
    simp only [ne_eq, h, hc, h₁, not_false_eq_true, ite_true]
    omega
  omega

omit [Fintype κ] in
private theorem agrees (v : ι → F2) {S T : Finset ι} (hS : S ⊆ T)
    (hT : T ⊆ F2.support v) (i : κ)
    (hclose : ∀ j ∈ F2.support v, L i j ≠ 0 → j ∈ T) :
    (L *ᵥ v + L *ᵥ bits S) i = (L *ᵥ bits (T \ S)) i := by
  rw [← mulVec_add, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  apply sum_congr rfl
  intro j _
  by_cases hj : L i j = 0
  · simp [hj]
  by_cases ht : j ∈ T
  · have hm := hT ht
    have hv : v j = 1 := F2.eq_one_of_ne_zero (mem_filter.mp hm).2
    by_cases hs : j ∈ S
    · simp [bits, hs, hv, F2.add_self]
    simp [bits, ht, hs, hv]
  have hs : j ∉ S := fun x => ht (hS x)
  have hv : v j = 0 := by
    by_contra hn
    exact ht (hclose j (mem_filter.mpr ⟨mem_univ _, hn⟩) hj)
  simp [bits, ht, hs, hv]

omit [DecidableEq ι] in
/-- If the syndrome misses the neighbours of S, then any set T containing
its next layer inside the selected support is larger by a fixed factor. -/
theorem Expands.growth (h : Expands L d) {c : ℕ} (hcol : ∀ j, colDeg L j ≤ c)
    (hs : hammingNorm s ≤ d) {S T : Finset ι} (hS : S ⊆ T)
    (hT : T ⊆ F2.support (select L hs))
    (hclose : ∀ i ∈ nbr L S, ∀ j ∈ F2.support (select L hs), L i j ≠ 0 → j ∈ T)
    (haway : ∀ i ∈ nbr L S, s i = 0) :
    S.card ≤ 4 * (c * (T.card - S.card)) := by
  classical
  have he := origin_toggle L hs (hS.trans hT)
  have hc : hammingNorm (L *ᵥ bits S) ≤ 2 * hammingNorm (L *ᵥ bits (T \ S)) := by
    refine half_overlap _ _ _ he ?_
    intro i hi
    have hn := mem_nbr_of_mulVec_ne_zero L hi
    rw [supp_bits] at hn
    have hv : (L *ᵥ select L hs) i = origin L hs i := by
      rw [(select_spec L hs).2, Pi.add_apply, haway i hn, zero_add]
    simpa only [Pi.add_apply, hv] using agrees _ hS hT i (hclose i hn)
  have h₀ := hammingNorm_mulVec_le L hcol (bits (T \ S))
  rw [norm_bits, card_sdiff_of_subset hS] at h₀
  have h₁ : S.card ≤ 4 * d := by
    have h₂ := card_le_card (hS.trans hT)
    rw [F2.card_support] at h₂
    exact h₂.trans (select_spec L hs).1
  have hv := h (bits S) (by rw [norm_bits]; omega)
  rw [norm_bits] at hv
  omega


/-- Data sites at bipartite graph distance at most 2n from j. -/
def ball (L : Matrix κ ι F2) (j : ι) : ℕ → Finset ι
  | 0 => {j}
  | n + 1 => ball L j n ∪ nbr Lᵀ (nbr L (ball L j n))

omit [Fintype ι] [DecidableEq ι] in
private theorem nbr_iff {S : Finset ι} {i : κ} :
    i ∈ nbr L S ↔ ∃ j ∈ S, L i j ≠ 0 := by
  constructor
  · intro hm
    obtain ⟨j, hj⟩ := one_le_card.mp (mem_filter.mp hm).2
    exact ⟨j, mem_filter.mp hj⟩
  rintro ⟨j, hj⟩
  exact mem_filter.mpr ⟨mem_univ _, one_le_card.mpr ⟨j, mem_filter.mpr hj⟩⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem enlarge {S T : Finset ι} (h : S ⊆ T) : nbr L S ⊆ nbr L T := by
  intro i hi
  obtain ⟨j, hj, hl⟩ := nbr_iff.mp hi
  exact nbr_iff.mpr ⟨j, h hj, hl⟩

private theorem counting {a b c : ℕ} (h : a ≤ 4 * (c * (b - a))) :
    (4 * c + 1) * a ≤ 4 * c * b := by
  rw [add_mul, one_mul, mul_assoc]
  have hv : a ≤ 4 * c * (b - a) := by rwa [mul_assoc]
  rw [Nat.mul_sub] at hv
  by_cases ha : a = 0
  · simp [ha]
  rw [← mul_assoc]
  omega

private theorem grow_until (h : Expands L d) {c : ℕ} (hcol : ∀ j, colDeg L j ≤ c)
    (hs : hammingNorm s ≤ d) {j : ι} (hj : j ∈ F2.support (select L hs))
    (n : ℕ) (haway : ∀ i ∈ nbr L (ball L j n), s i = 0) :
    (4 * c + 1) ^ n ≤ (4 * c) ^ n * #(ball L j n ∩ F2.support (select L hs)) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    exact one_le_card.mpr ⟨j, mem_inter.mpr ⟨by simp [ball], hj⟩⟩
  | succ n ih =>
    let S := ball L j n ∩ F2.support (select L hs)
    let T := ball L j (n + 1) ∩ F2.support (select L hs)
    have h₀ : ball L j n ⊆ ball L j (n + 1) := by
      rw [ball]
      exact subset_union_left
    have h₁ : ∀ i ∈ nbr L (ball L j n), s i = 0 :=
      fun i hi => haway i (enlarge h₀ hi)
    have h₂ : nbr L S ⊆ nbr L (ball L j n) := enlarge inter_subset_left
    have h₃ : S ⊆ T :=
      fun _ hv => mem_inter.mpr ⟨h₀ (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
    have h₄ := h.growth hcol hs h₃ inter_subset_right (by
      intro i hi y hy hiy
      refine mem_inter.mpr ⟨?_, hy⟩
      rw [ball]
      exact mem_union_right _ (nbr_iff.mpr ⟨i, h₂ hi, hiy⟩))
      (fun i hi => h₁ i (h₂ hi))
    rw [pow_succ, pow_succ]
    calc
      _ ≤ ((4 * c) ^ n * S.card) * (4 * c + 1) :=
        Nat.mul_le_mul_right _ (ih h₁)
      _ = (4 * c) ^ n * ((4 * c + 1) * S.card) := by ac_rfl
      _ ≤ (4 * c) ^ n * (4 * c * T.card) := Nat.mul_le_mul_left _ (counting h₄)
      _ = _ := (mul_assoc _ _ _).symm

/-- A nonzero correction at j needs a nonzero cell at distance at most
2n + 1. The radius is logarithmic in d at fixed maximum column degree. -/
theorem Expands.localize (h : Expands L d) {c : ℕ} (hcol : ∀ j, colDeg L j ≤ c)
    (hs : hammingNorm s ≤ d) {j : ι} (hj : select L hs j ≠ 0)
    (n : ℕ) (hn : (4 * c) ^ n * (4 * d) < (4 * c + 1) ^ n) :
    ∃ i ∈ nbr L (ball L j n), s i ≠ 0 := by
  by_contra! haway
  have hm := grow_until h hcol hs (mem_filter.mpr ⟨mem_univ _, hj⟩) n haway
  have hc : #(ball L j n ∩ F2.support (select L hs)) ≤ 4 * d :=
    (card_le_card inter_subset_right).trans ((F2.card_support _).trans_le (select_spec L hs).1)
  exact (not_le_of_gt hn) (hm.trans (Nat.mul_le_mul_left _ hc))


omit [DecidableEq ι] in
/-- Having at least half as many unique neighbours as sites in each small
set is a sufficient condition for the expansion used here. -/
theorem of_unique (h : ∀ S : Finset ι, S.card ≤ 8 * d → S.card ≤ 2 * #(uniq L S)) :
    Expands L d := by
  intro v hv
  rw [← F2.card_support] at hv ⊢
  exact (h _ hv).trans (Nat.mul_le_mul_left _ (card_uniq_le L v))

/-- The assumptions include nonempty examples in all dimensions. -/
theorem identity_expands (d : ℕ) : Expands (1 : Matrix ι ι F2) d := by
  intro v _
  rw [one_mulVec]
  omega

omit [DecidableEq ι] in
/-- A comparison after a linear compression. Large words on the prescribed
list must have more than 2d nonzero cell parities. The matrix U is assumed
to avoid the single stated collision on a nonzero cell argument. -/
theorem Expands.compare (hex : Expands L d) (U : Matrix τ κ F2)
    (hs : hammingNorm s ≤ d) (ht : hammingNorm t ≤ d)
    (v : ι → F2) (b : τ → F2)
    (hbig : 8 * d < hammingNorm v → 2 * d < hammingNorm (L *ᵥ v))
    (hsep : L *ᵥ v + (s + t) ≠ 0 → U *ᵥ (L *ᵥ v + (s + t)) ≠ b)
    (he : U *ᵥ (L *ᵥ v) + b = U *ᵥ (s + t)) :
    representative L U hs + representative L U ht = (v, b) := by
  have hn : L *ᵥ v + (s + t) = 0 := by
    by_contra hm
    apply hsep hm
    rw [mulVec_add, ← he, ← add_assoc, F2.vec_add_self, zero_add]
  have hb : b = 0 := by
    rw [F2.vec_add_eq_zero_iff.mp hn] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  have hc : hammingNorm (L *ᵥ v) ≤ 2 * d := by
    rw [F2.vec_add_eq_zero_iff.mp hn]
    have := hammingNorm_add_le s t
    omega
  have hv := hex v (le_of_not_gt fun h => (not_lt_of_ge hc) (hbig h))
  rw [hb]
  exact hex.change U hs ht (by omega) (F2.vec_add_eq_zero_iff.mp hn)


end

end Reliability.CellSection
