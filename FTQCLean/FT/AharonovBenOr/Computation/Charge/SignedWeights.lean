/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Reduction

/-!
# Signed fault weights at spread two

A weight of one for a boundary symbol and two for an internal gate, its quadratic contraction
through one level of recursion, and signed estimates for decisions that read finitely many rows.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

/-!
## One unit for a boundary symbol and two units for an internal gate
-/

section

variable [DecidableEq J] {H : Finset J}

def mass (H F : Finset J) := F.card + (F ∩ H).card

theorem size_mass (H F : Finset J) : F.card ≤ mass H F := Nat.le_add_right _ _

theorem mass_size (H F : Finset J) : mass H F ≤ 2 * F.card := by
  rw [mass, two_mul]
  exact Nat.add_le_add_left (card_le_card inter_subset_left) _

theorem mass_mono {R T : Finset J} (h : R ⊆ T) : mass H R ≤ mass H T :=
  Nat.add_le_add (card_le_card h) (card_le_card (inter_subset_inter h (Subset.refl _)))

variable [Fintype J] [AddCommGroup N] {g : Gauge N} {W : Finset J → N}

def Weighted (g : Gauge N) (W : Finset J → N) (H : Finset J) (δ : ℝ) :=
  ∀ S : Finset J, g.size (∑ F with S ⊆ F, W F) ≤ δ ^ mass H S

theorem weigh (h : SignedClock.Bounded g W 1 (δ ^ 2)) (H : Finset J)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) : Weighted g W H δ := by
  intro T
  have hh := h T
  rw [mul_one, ← pow_mul] at hh
  exact hh.trans (pow_le_pow_of_le_one hδ h₁ (mass_size H T))

theorem Weighted.bound (h : Weighted g W H δ) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    SignedClock.Bounded g W 1 δ := by
  intro T
  rw [mul_one]
  exact (h T).trans (pow_le_pow_of_le_one hδ h₁ (size_mass H T))

theorem Weighted.exact (h : Weighted g W H δ) (C X : Finset J) :
    g.size (∑ F with F ∩ C = X, W F) ≤ ∑ Y ∈ Icc X C, δ ^ mass H Y := by
  rw [sum_inter_eq_eq_sum_Icc]
  refine (g.sum_le _ _).trans (sum_le_sum fun Y _ => ?_)
  refine (g.zsmul_le _ _).trans ?_
  simpa using h Y

end

/-!
## Signed estimates for a nonmonotone predicate on a physical neighborhood
-/

section

variable [DecidableEq J] [Fintype J] [AddCommGroup N]
    {H : Finset J} {g : Gauge N} {W : Finset J → N}

theorem Weighted.restricted (h : Weighted g W H δ) (hq : 0 ≤ δ)
    (hq1 : δ ≤ 1) (C : Finset J) (t : ℕ) (P : Finset J → Prop) [DecidablePred P]
    (hP : ∀ F, P F ↔ P (F ∩ C)) (ht : ∀ F, P F → t ≤ mass H F) :
    g.size (∑ F with P F, W F) ≤ 4 ^ C.card * δ ^ t := by
  have he : (∑ X ∈ C.powerset with P X, ∑ F with F ∩ C = X, W F) =
      ∑ F with P F, W F := by
    rw [sum_fiberwise_eq_sum_filter]
    congr 1
    ext F
    simp [← hP F]
  have hc : ((C.powerset.filter P).card : ℝ) ≤ (2 : ℝ) ^ C.card := by
    exact_mod_cast (card_filter_le C.powerset P).trans (card_powerset C).le
  rw [← he]
  refine (g.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _X ∈ C.powerset with P _X, 2 ^ C.card * δ ^ t := by
      apply sum_le_sum
      intro X hx
      apply (h.exact C X).trans
      have hY : ((Icc X C).card : ℝ) ≤ (2 : ℝ) ^ C.card := by
        have hsub : Icc X C ⊆ C.powerset := fun Y hy => mem_powerset.mpr (mem_Icc.mp hy).2
        exact_mod_cast (card_le_card hsub).trans (card_powerset C).le
      calc
        _ ≤ ∑ _Y ∈ Icc X C, δ ^ t := sum_le_sum fun Y hy =>
          pow_le_pow_of_le_one hq hq1
            ((ht X (mem_filter.mp hx).2).trans (mass_mono (mem_Icc.mp hy).1))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hY (by positivity)
    _ ≤ (2 : ℝ) ^ C.card * (2 ^ C.card * δ ^ t) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end

/-!
## Restricting to the rows actually read by the queried logical decisions
-/

section

variable [DecidableEq J] {z : J → Rule J m w}

def bits (F : Finset J) (i : J) : Bool := decide (i ∈ F)

def window (z : J → Rule J m w) (T : Finset J) : Finset (J × Fin m) :=
  (T.biUnion fun j => (z j).rows) ×ˢ univ

theorem window_card (z : J → Rule J m w) (T : Finset J) :
    (window z T).card ≤ w * m * T.card := by
  rw [window, card_product, card_univ, Fintype.card_fin, mul_right_comm]
  apply Nat.mul_le_mul_right
  refine card_biUnion_le.trans ?_
  simpa [Nat.mul_comm] using sum_le_sum (s := T)
    (f := fun i => (z i).rows.card) (g := fun _ => w) (fun i _ => (z i).bound)

variable [Fintype J]

def select (z : J → Rule J m w) (F : Finset (J × Fin m)) :=
  univ.filter (fun i => (z i).run (bits F))

theorem mem_select (z : J → Rule J m w) (F : Finset (J × Fin m)) (i : J) :
    i ∈ select z F ↔ (z i).run (bits F) = true := by simp [select]

theorem selected (z : J → Rule J m w) (F : Finset (J × Fin m)) :
    bits (select z F) = flags z (bits F) := by
  funext i
  simp [bits, mem_select, flags]

theorem restrict_window (z : J → Rule J m w) (T : Finset J) (F : Finset (J × Fin m)) :
    T ⊆ select z F ↔ T ⊆ select z (F ∩ window z T) := by
  have he (j) (hj : j ∈ T) : (z j).run (bits F) = (z j).run (bits (F ∩ window z T)) := by
    refine (z j).localizes _ _ fun i hi => ?_
    funext l
    have hh : (i, l) ∈ window z T :=
      mem_product.mpr ⟨mem_biUnion.mpr ⟨j, hj, hi⟩, mem_univ _⟩
    simp [slot, bits, hh]
  constructor <;> intro h j hj <;> simpa only [mem_select, he j hj] using h hj

end

/-!
## A weighted quadratic contraction for the same signed histories
-/

section

variable [DecidableEq J] [Fintype J]

def Gain (z : J → Rule J m w) (H : Finset J) (K : Finset (J × Fin m)) :=
  ∀ F, 2 * mass H (select z F) ≤ mass K F

variable [AddCommGroup N] {g : Gauge N} {W : Finset (J × Fin m) → N}
    {H : Finset J} {K : Finset (J × Fin m)} {z : J → Rule J m w}

theorem Weighted.push (h : Weighted g W K δ) (hg : Gain z H K)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    Weighted g (SignedClock.push (select z) W) H (4 ^ (w * m) * δ ^ 2) := by
  intro T
  rw [push_sum]
  apply (h.restricted hδ h₁ (window z T) (2 * mass H T) (fun F => T ⊆ select z F)
    (restrict_window z T) (fun F hF => (Nat.mul_le_mul_left 2 (mass_mono hF)).trans (hg F))).trans
  rw [mul_pow, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    ((window_card z T).trans (Nat.mul_le_mul_left _ (size_mass H T)))) (by positivity)

end

/-!
## The relation between the weighted set and the actual row counts
-/

section

variable [DecidableEq J]

theorem paid_bits (F T : Finset J) : paid (bits F) T = (F ∩ T).card := by
  rw [paid, inter_comm]
  simp [bits, Bool.toNat]

theorem split_mass [Fintype J] (H F : Finset J) :
    mass H F = paid (bits F) univ + paid (bits F) H := by
  simp [mass, paid_bits]

theorem split_paid (z : J → Bool) {L M : Finset J} (hd : Disjoint L M) :
    paid z (L ∪ M) = paid z L + paid z M :=
  sum_union hd

omit [DecidableEq J] in
theorem paid_mono (z : J → Bool) {L M : Finset J} (h : L ⊆ M) : paid z L ≤ paid z M :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq J] in
theorem strikes_rows (a : Record J m) (T : Finset J) :
    strikes a T = paid a (T ×ˢ univ) := by
  rw [strikes, paid, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [tally_eq_filter_card]
  simp [Bool.toNat, slot]
  rfl

omit [DecidableEq J] in
theorem paid_injection (z : J → Bool) (e : A ↪ J) :
    paid z (univ.map e) = ∑ i, (z (e i)).toNat :=
  sum_map _ e _

omit [DecidableEq J] in
theorem strikes_injection (a : Record J m) (e : A ↪ J) :
    strikes a (univ.map e) = ∑ i, tally (slot a (e i)) :=
  sum_map _ e _

end

/-!
## The external symbols are distinct from the gate slots at every depth
-/

section

variable [DecidableEq J] [Fintype J]

def gates (e : A ↪ J) : Finset J := (univ.map e)ᶜ

theorem gates_iff (e : A ↪ J) (i : J) : i ∈ gates e ↔ ∀ j, e j ≠ i := by
  simp [gates]

theorem gates_le {e : A ↪ J} {U : Finset J} (h : ∀ i, e i ∉ U) : U ⊆ gates e :=
  fun _ hi => (gates_iff _ _).mpr fun j he => h j (he.symm ▸ hi)

theorem whole (e : A ↪ J) (z : J → Bool) :
    paid z univ = paid z (gates e) + ∑ i, (z (e i)).toNat := by
  rw [← paid_injection]
  exact (sum_compl_add_sum _ _).symm

theorem mass_eq (e : A ↪ J) (F : Finset J) :
    mass (gates e) F = 2 * paid (bits F) (gates e) + ∑ i, (bits F (e i)).toNat := by
  rw [split_mass, whole e]
  omega

omit [DecidableEq J] [Fintype J] in
theorem lower_sum (e : A ↪ J) (R : Reader G S m) (a : Record J m) :
    (∑ i, (a (R.below e i)).toNat) = ∑ j, (R.damaged (slot a (e j))).card := by
  change (∑ i : A × S, (a (e i.1, R.last i.2)).toNat) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp [Reader.damaged, slot, Bool.toNat]
  rfl

theorem whole_strikes (e : A ↪ J) (a : Record J m) :
    paid a univ = strikes a (gates e) + ∑ i, tally (slot a (e i)) := by
  rw [← strikes_injection, strikes_rows, strikes_rows, ← split_paid]
  · rw [← union_product, gates, union_comm, union_compl, univ_product_univ]
  exact disjoint_product.mpr (.inl disjoint_compl_left)

theorem mass_below (e : A ↪ J) (R : Reader G S m) (F : Finset (J × Fin m)) :
    mass (gates (R.below e)) F + (∑ i, (R.damaged (slot (bits F) (e i))).card) =
      2 * strikes (bits F) (gates e) + 2 * ∑ i, tally (slot (bits F) (e i)) := by
  have hh := whole (R.below e) (bits F)
  rw [lower_sum, whole_strikes e] at hh
  rw [split_mass, whole_strikes e]
  omega

end

/-!
## Combining gate decisions and boundary decisions before any physical draw
-/

section

def cover [DecidableEq J] (e : A ↪ J) (U : Finset J) (g : J → Rule J m w)
    (b : A → Rule J m w) (i : J) : Rule J m w :=
  Function.extend e b (fun j => if j ∈ U then g j else Rule.zero) i

variable [DecidableEq J] {e : A ↪ J} {U : Finset J} {g : J → Rule J m w}
    {b : A → Rule J m w}

theorem cover_at (i : A) : cover e U g b (e i) = b i :=
  e.injective.extend_apply _ _ i

theorem cover_on (h : ∀ i, e i ∉ U) {i : J} (hi : i ∈ U) :
    cover e U g b i = g i := by
  have hn : ¬∃ j, e j = i := fun ⟨j, he⟩ => h j (he.symm ▸ hi)
  simp [cover, Function.extend, hn, hi]

variable [Fintype J]

theorem paid_cover (h : ∀ i, e i ∉ U) (a : Record J m) :
    paid (flags (cover e U g b) a) (gates e) = paid (flags g a) U := by
  rw [paid, ← sum_subset (gates_le h)]
  · exact sum_congr rfl fun i hi => by rw [flags, cover_on h hi]; rfl
  intro i hi hu
  have hn : ¬∃ j, e j = i := fun ⟨j, he⟩ => (gates_iff _ _).mp hi j he
  simp [flags, cover, Function.extend, hn, hu, Rule.zero]

theorem mass_cover (h : ∀ i, e i ∉ U) (F : Finset (J × Fin m)) :
    mass (gates e) (select (cover e U g b) F) =
      2 * paid (flags g (bits F)) U + ∑ i, ((b i).run (bits F)).toNat := by
  rw [mass_eq, selected, paid_cover h]
  simp [flags, cover_at]

omit [DecidableEq J] [Fintype J] in
theorem strikes_mono (a : Record J m) {T : Finset J} (h : U ⊆ T) :
    strikes a U ≤ strikes a T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

end

/-!
## Paying for a noisy input or terminal row without spending a pulse twice
-/

section

variable [DecidableEq J] [Fintype J] {e : A ↪ J} {U : Finset J} {g : J → Rule J m w}
    {b : A → Rule J m w} {R : Reader G S m} {f : A → Rule J m 1}

theorem gain_cover (he : ∀ i, e i ∉ U)
    (hu : ∀ a, 2 * paid (flags g a) U + heat f a ≤ strikes a U)
    (hr : ∀ i a, 2 * ((b i).run a).toNat + (R.damaged (slot a (e i))).card ≤
      2 * ((f i).run a).toNat + 2 * tally (slot a (e i))) :
    Gain (cover e U g b) (gates e) (gates (R.below e)) := by
  intro F
  rw [mass_cover he]
  have hs := sum_le_sum (s := univ) (fun i _ => hr i (bits F))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  have hh := (hu (bits F)).trans (strikes_mono (bits F) (gates_le he))
  unfold heat at hh
  have hm := mass_below e R F
  omega

def endpoint (j : J) (r : Rule J m 1) (hw : 2 ≤ w) :
    Rule J m w where
  run a := r.run a || decide (1 < tally (slot a j))
  rows := insert j r.rows
  bound := (card_insert_le _ _).trans ((Nat.add_le_add_right r.bound _).trans hw)
  localizes a b h := by
    rw [r.localizes a b (fun _ hc => h _ (mem_insert_of_mem hc)), h j (mem_insert_self _ _)]

omit [Fintype J] in
theorem endpoint_allowance (j : J) (r : Rule J m 1) (hw : 2 ≤ w) (a : Record J m)
    (R : Reader G S m) :
    2 * ((endpoint j r hw).run a).toNat + (R.damaged (slot a j)).card ≤
      2 * (r.run a).toNat + 2 * tally (slot a j) := by
  have := R.shared (slot a j)
  by_cases hn : 1 < tally (slot a j) <;> cases he : r.run a <;>
    simp [endpoint, he, hn] <;> omega

end

section

variable [DecidableEq J] [Fintype J] {H : Finset J} {K : Finset (J × Fin m)}
    {z : J → Rule J m w}

/-!
## Nested local contractions on the actual finite address types
-/

theorem Gain.zero (hg : Gain z H K) : select z ∅ = ∅ := by
  have hh := hg ∅
  have hs := size_mass H (select z ∅)
  have he : mass K ∅ = 0 := by simp [mass]
  exact card_eq_zero.mp (by omega)

structure Chain (m w r : ℕ) (H : Finset J) where
  project : Finset (J × Address m r) → Finset J
  zero : project ∅ = ∅
  bound : ∀ {N : Type} [AddCommGroup N] (g : Gauge N)
    (W : Finset (J × Address m r) → N) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → 4 ^ (w * m) * δ ^ 1 ≤ 1 →
    SignedClock.Bounded g W 1 (δ ^ 2) →
    Weighted g (SignedClock.push project W) H (rate (w * m) 1 δ r)

def leaf (m w : ℕ) (H : Finset J) : Chain m w 0 H where
  project := pull (fun j => some (j, ()))
  zero := by ext; simp [mem_pull]
  bound := by
    intro N _ g W δ hδ h₁ _ hb
    have hm : ReuseLE (fun j : J => some ((j, ()) : J × Address m 0)) 1 := by
      exact reuseLE_one _ fun _ _ _ hx hy => congrArg Prod.fst (Option.some.inj (hx.trans hy.symm))
    apply weigh _ _ hδ h₁
    exact SignedClock.Bounded.pull _ hm zero_le_one (sq_nonneg δ)
      (pow_le_one₀ hδ h₁) (by rwa [pow_one])

def join (hg : Gain z H K) (c : Chain m w r K) : Chain m w (r + 1) H where
  project F := select z (c.project (pull (SignedClock.regroup J m r) F))
  zero := by
    have he : pull (SignedClock.regroup J m r) ∅ = ∅ := by ext; simp [mem_pull]
    rw [he, c.zero, hg.zero]
  bound := by
    intro N _ g W δ hδ h₁ hw hb
    have ht := SignedClock.Bounded.pull (SignedClock.regroup J m r) (regroup_reuse J m r)
      (b := 1) zero_le_one (sq_nonneg δ) (pow_le_one₀ hδ h₁) (W := W) (g := g)
      (by rwa [pow_one])
    have hc := c.bound g _ δ hδ h₁ hw ht
    have hs := rate_bounds hδ h₁ hw r
    have hp := hc.push hg hs.1 hs.2
    rw [push_comp, push_comp] at hp
    rw [rate, Function.iterate_succ_apply']
    exact hp

/-!
## Reading the same records before and after peeling a child address
-/

section

theorem leaf_flags (H : Finset J) (F : Finset (J × Address m 0)) :
    bits ((leaf m w H).project F) = marks F := by
  funext j
  change decide (j ∈ pull (fun j => some ((j, ()) : J × Address m 0)) F) =
    decide (((j, ()) : J × Address m 0) ∈ F)
  simp [mem_pull]

theorem regroup_marks (F : Finset (J × Address m (r + 1))) :
    marks (pull (SignedClock.regroup J m r) F) = descendants (marks F) := by
  funext x
  change Address.label (fun a =>
    decide ((x, a) ∈ pull (SignedClock.regroup J m r) F)) =
      Address.label (fun a => decide (((x.1, (x.2, a)) : J × Address m (r + 1)) ∈ F))
  congr 1
  funext a
  simp [mem_pull, SignedClock.regroup]

theorem join_flags (h : Gain z H K) (c : Chain m w r K)
    (F : Finset (J × Address m (r + 1))) :
    bits ((join h c).project F) = flags z (bits (c.project (pull (SignedClock.regroup J m r) F))) :=
  selected _ _

variable [DecidableEq I]

def Chain.coarse (c : Chain m w r H) (wire : J × Address m r → Option I) (F : Finset I) :=
  c.project (pull wire F)

theorem Chain.coarse_empty (c : Chain m w r H) (wire : J × Address m r → Option I) :
    c.coarse wire ∅ = ∅ := by
  have he : pull wire ∅ = ∅ := by ext; simp [mem_pull]
  rw [coarse, he, c.zero]

end

end

/-!
## Unused rows never become logical events
-/

section

variable [DecidableEq J] {z : J → Rule J m w} {U : Finset J}

def confine (U : Finset J) (z : J → Rule J m w) (i : J) :=
  if i ∈ U then z i else Rule.zero

theorem confine_on {i : J} (hi : i ∈ U) : confine U z i = z i := ite_eq_left hi

variable [Fintype J]

theorem paid_confine (U : Finset J) (z : J → Rule J m w) (a : Record J m) :
    paid (flags (confine U z) a) univ = paid (flags z a) U := by
  rw [paid, ← sum_subset (subset_univ U)]
  · exact sum_congr rfl fun i hi => by rw [flags, confine_on hi]; rfl
  intro i _ hi
  simp [confine, flags, hi, Rule.zero]

theorem mass_univ (F : Finset J) : mass univ F = 2 * paid (bits F) univ := by
  rw [split_mass, two_mul]

theorem gain_internal (h : ∀ a, 2 * paid (flags z a) U ≤ strikes a U) :
    Gain (confine U z) univ univ := by
  intro F
  rw [mass_univ, mass_univ, selected, paid_confine]
  have hh := (h (bits F)).trans (strikes_mono (bits F) (subset_univ U))
  rw [strikes_rows, univ_product_univ] at hh
  omega

variable {P : Book G S m} {c : Code Q S} {u : Net G J A B}

theorem Trace.gain (t : Trace P c ℓ w u (fun _ => Rule.zero)) :
    Gain (confine u.events.toFinset t.marks) univ univ :=
  gain_internal fun a => (Nat.le_add_right _ _).trans (t.calm a)

end

/-!
## Recursively reducing a circuit with charges on the joining wires
-/

section

variable [DecidableEq J] [Fintype J] {P : Book G S m} {c : Code Q S} {v : Script H S S}

def Reduces (c : Code Q S) (v : Script H S S) (P : Book G S m)
    (u : Net G J A B) (d : Chain m w r (univ : Finset J)) :=
  ∀ F, ∀ M ∈ (P.compile r u).path (flatten m r (marks F)), ∀ i j,
    (repeatedRead c v r B).op i * M * (repeatedEncode c r A).op j ∈ u.path (bits (d.project F))

theorem recursion (hc : Corrects c q v) (hl : 1 < ℓ) (hk : ℓ ≤ q) (x : Q)
    (hp : Holds P c ℓ) (hs : P.Schedule d b) (hw : Bounded G w)
    (r : ℕ) (u : Net G J A B) (hd : u.events.Nodup) :
    ∃ t : Chain m w r univ, Reduces c v P u t := by
  induction r generalizing J A B with
  | zero =>
    refine ⟨leaf _ _ _, ?_⟩
    intro F M hm i j
    rw [leaf_flags]
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * (1 : Act Q A A) ∈ _
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hm
  | succ r ih =>
    let t := trace x hl hp hw u hd (fun _ => Rule.zero)
    obtain ⟨a, ha⟩ := ih (P.grow u) (hs.once_grow u hd)
    refine ⟨join t.gain a, ?_⟩
    intro F M hm i j
    rw [join_flags]
    have hi := ha (pull (SignedClock.regroup J m r) F)
    rw [regroup_marks] at hi
    have hu := t.reduce hc hl.le hk _
      (flags (confine u.events.toFinset t.marks) _) (fun j hj => by
        rw [flags, confine_on (List.mem_toFinset.mpr hj)]) (hi M hm i.2 j.1) i.1
    exact nested_cut _ _ _ _ _ hu

end

/-!
## The signed estimate on occupied physical locations including padding
-/

section

variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I]
    {H : Finset J} [AddCommGroup N] {g : Gauge N} {W : Finset I → N}

def strength (m w : ℕ) := limit (w * m) ^ 2

def amount (m w r v : ℕ) := (1 + rate (w * m) 1 (limit (w * m)) r) ^ v - 1

theorem strength_pos (m w : ℕ) : 0 < strength m w := pow_pos (limit_pos _) _

theorem strength_le (m w : ℕ) : strength m w ≤ 1 :=
  pow_le_one₀ (limit_pos _).le (limit_le _)

theorem Chain.estimate (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) (h : SignedClock.Bounded g W 1 (strength m w)) :
    g.size (∑ F with (c.coarse wire F).Nonempty, W F) ≤ amount m w r (Fintype.card J) := by
  have hδ := (limit_pos (w * m)).le
  have h₁ := limit_le (w * m)
  have ht := SignedClock.Bounded.pull wire hw zero_le_one
    (strength_pos m w).le (strength_le _ _) (g := g) (W := W) (by rwa [pow_one])
  have hg : 4 ^ (w * m) * limit (w * m) ^ 1 ≤ 1 :=
    (limit_gain _ (show 0 < 1 by decide)).trans (by norm_num)
  have hp := c.bound g _ _ hδ h₁ hg ht
  have hr := rate_bounds hδ h₁ hg r
  have hh := (hp.bound hr.1 hr.2).nonempty
  rw [push_sum, push_sum, mul_one] at hh
  exact hh

end

/-!
## Applying the inclusive estimate to a marginal with arbitrary classical records
-/

section

def absolute : Gauge ℝ where
  size := abs
  nonneg := abs_nonneg
  zero := abs_zero
  add_le := abs_add_le
  zsmul_le z x := by simp [zsmul_eq_mul, abs_mul]

variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] {Ω : Type} [Fintype Ω]

theorem marginal_bound (law : FaultRecordLaw I Ω) (h : ∀ i, law.rates i ≤ δ) :
    SignedClock.Bounded absolute (fun F => ∑ o, law.joint F o) 1 δ := by
  intro T
  have hh := (law.stochastic.mono h).sum_superset_le T
  rw [prod_const] at hh
  change |∑ F with T ⊆ F, ∑ o, law.joint F o| ≤ _
  rw [abs_of_nonneg (sum_nonneg fun _ _ => law.stochastic.nonneg _), mul_one]
  exact hh

variable {H : Finset J}

theorem Chain.failure (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) (law : FaultRecordLaw I Ω) (h : ∀ i, law.rates i ≤ strength m w) :
    (∑ x : Finset I × Ω with (c.coarse wire x.1).Nonempty, law.joint x.1 x.2) ≤
      amount m w r (Fintype.card J) := by
  have hh := c.estimate wire hw (marginal_bound law h)
  rw [sum_filter, Fintype.sum_prod_type]
  refine le_trans ?_ ((le_abs_self _).trans hh)
  rw [sum_filter]
  refine le_of_eq (sum_congr rfl fun F _ => ?_)
  by_cases hF : (c.coarse wire F).Nonempty <;> simp [hF]

theorem Chain.failures {K : Finset J} (c : Chain m w r H) (d : Chain m w r K)
    (wire : J × Address m r → Option I) (hw : ReuseLE wire 1)
    (law : FaultRecordLaw I Ω) (h : ∀ i, law.rates i ≤ strength m w) :
    (∑ x : Finset I × Ω with (c.coarse wire x.1).Nonempty ∨ (d.coarse wire x.1).Nonempty,
      law.joint x.1 x.2) ≤ 2 * amount m w r (Fintype.card J) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (c.failure wire hw law h) (d.failure wire hw law h))
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := law.joint_nonneg x.1 x.2
  split_ifs <;> first | linarith | tauto

end

/-!
## Canceling coefficients on passing windows without monotonicity of the decisions
-/

section

variable [DecidableEq I] [Fintype I] [AddCommGroup N]

def active (I : Type) : I → Mode := fun _ => .actual

theorem cancellation (T U : (I → Mode) → N) (bad : Finset I → Prop) [DecidablePred bad]
    (he : ∀ F, ¬bad F → ∀ E ⊆ F, T (mask (active I) E) = U (mask (active I) E)) :
    T (active I) - U (active I) =
      (∑ F with bad F, paths T (active I) F) - (∑ F with bad F, paths U (active I) F) := by
  have ht (T : (I → Mode) → N) : (∑ F, paths T (active I) F) = T (active I) := by
    simpa [inclusive] using total T (active I)
  have hc : (∑ F with ¬bad F, paths T (active I) F) =
      ∑ F with ¬bad F, paths U (active I) F :=
    sum_congr rfl fun F hF => coefficients_congr (he F (mem_filter.mp hF).2)
  rw [← ht T, ← ht U, ← sum_filter_add_sum_filter_not univ bad,
    ← sum_filter_add_sum_filter_not univ bad (paths U (active I)), hc, add_sub_add_right_eq_sub]

variable [DecidableEq J] [Fintype J] {H : Finset J} [Fintype O]

theorem Chain.distance (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) (T U : (I → Mode) → O → ℝ)
    (ht : SignedClock.Bounded (variation O) (paths T (active I)) 1 (strength m w))
    (hu : SignedClock.Bounded (variation O) (paths U (active I)) 1 (strength m w))
    (he : ∀ F, c.coarse wire F = ∅ →
      ∀ E ⊆ F, T (mask (active I) E) = U (mask (active I) E)) :
    totalVariationDistance (T (active I)) (U (active I)) ≤ amount m w r (Fintype.card J) := by
  rw [totalVariationDistance_eq_half_mul]
  change 1 / 2 * (variation O).size (T (active I) - U (active I)) ≤ _
  rw [cancellation T U (fun F => (c.coarse wire F).Nonempty)
    (fun F hF => he F (not_nonempty_iff_eq_empty.mp hF))]
  have hh (X Y : O → ℝ) :
      (variation O).size (X - Y) ≤ (variation O).size X + (variation O).size Y := by
    simpa using variation_le 1 X Y zero_le_one
  have hh' := (hh _ _).trans (add_le_add (c.estimate wire hw ht) (c.estimate wire hw hu))
  exact (mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

end

/-!
## Uniform physical book and recursive signed control at the two-spread bound
-/

section

open Target

variable {W : SetUp Q}

/-- This circuit has an ideal comparison at each end. The physical reader
and repeated input require the distinct boundary charges. -/
theorem nested (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) :
    ∃ (m d p w : ℕ) (P : Book (alphabet W).clocked S m),
      0 < m ∧ 0 < d ∧ 0 < p ∧ 0 < strength m w ∧
        P.Schedule d p ∧ P.Aligned (counterpart W) ∧
      ∀ (J : Type) [DecidableEq J] [Fintype J] (A B : Ports)
        (u : Net (alphabet W).clocked J A B), u.events.Nodup →
        ∀ r, ∃ t : Chain m w r (univ : Finset J),
          Reduces h.code h.recovery P u t ∧
          ∀ (I : Type) [DecidableEq I] [Fintype I] (wire : J × Address m r → Option I),
            ReuseLE wire 1 →
            ∀ (N : Type) [AddCommGroup N] (g : Gauge N) (V : Finset I → N),
            SignedClock.Bounded g V 1 (strength m w) →
            g.size (∑ F with (t.coarse wire F).Nonempty, V F) ≤
              amount m w r (Fintype.card J) := by
  let _ := h.sites
  let _ := clockedFinite hf
  let L := prepared h hf hl hq
  let m := L.count + 1
  have hm : L.count ≤ m := Nat.le_succ _
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  refine ⟨m, L.time, L.width, w, L.matched hm, Nat.succ_pos _, L.time_pos, L.width_pos,
    strength_pos _ _, L.schedule hm h.ports, L.aligned hm, ?_⟩
  intro J _ _ A B u hn r
  obtain ⟨t, ht⟩ := recursion h.corrects hl (by omega) W.blank (prepared_holds h hl hq hf hm)
    (L.schedule hm h.ports) hw r u hn
  exact ⟨t, ht, fun _ _ _ wire ho _ _ _ _ => t.estimate wire ho⟩

end

end Seam

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
