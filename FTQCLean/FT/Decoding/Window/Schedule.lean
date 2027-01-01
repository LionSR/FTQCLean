/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Window.Noise
import FTQCLean.ForMathlib.Combinatorics.Graphs.GreedyColoring
import FTQCLean.Stabilizer.Convolutional.WindowChecks

/-!
# Synchronizing linked paths with independent data on every block

Each check gets a layer where its wires must show identical register
values. Each wire also needs a private label visible at every layer
of each of its blocks. Assign distinct positions inside the shared
window, then recover the space spent on synchronization by leaving
one bit unused in each later block. The register length depends on
the block size and row weight only. The number of blocks per color
grows linearly in the bit length of the alphabet.
-/

open Finset Matrix

namespace WindowCode.Linked

variable {V X : Type*} {A : Matrix X V F2} {q r c k L h : ℕ}

/-- A color for each check and distinct ports on its incident wires. -/
structure Layout (A : Matrix X V F2) (r q : ℕ) where
  color : X → Fin q
  port : V → Fin q → Fin r
  unique : ∀ v x y, A x v ≠ 0 → A y v ≠ 0 → color x = color y → x = y
  apart : ∀ x v w, A x v ≠ 0 → A x w ≠ 0 → port v (color x) = port w (color x) → v = w

namespace Layout

/-- Greedy coloring suffices. Each support meets at most
`r * (c - 1)` other supports. -/
theorem exists_layout [Fintype V] [Fintype X] [NeZero r]
    (hr : A.RowWeightLe r) (hc : A.ColWeightLe c) :
    Nonempty (Layout A r (r * (c - 1) + 1)) := by
  classical
  let N (x : X) := univ.filter fun v => A x v ≠ 0
  let C (v : V) := univ.filter fun x => A x v ≠ 0
  have hb (x : X) : #{y | y ≠ x ∧ (N x ∩ N y).Nonempty} ≤ r * (c - 1) := by
    refine (card_le_card (t := (N x).biUnion fun v => (C v).erase x) ?_).trans
      ((card_biUnion_le_card_mul _ _ (c - 1) ?_).trans (Nat.mul_le_mul_right _ (hr x)))
    · intro y hy
      obtain ⟨_, hne, v, hv⟩ := mem_filter.mp hy
      obtain ⟨hvx, hvy⟩ := mem_inter.mp hv
      exact mem_biUnion.mpr ⟨v, hvx, mem_erase.mpr ⟨hne, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hvy).2⟩⟩⟩
    · intro v hv
      have he : x ∈ C v := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
      rw [card_erase_of_mem he]
      exact Nat.sub_le_sub_right (hc v) _
  obtain ⟨f, hf⟩ := univ.exists_disjoint_coloring_of_card_filter_le N (fun x _ => hb x)
  have hu (v : V) (x y : X) (hx : A x v ≠ 0) (hy : A y v ≠ 0) (he : f x = f y) : x = y := by
    by_contra hne
    exact disjoint_left.mp (hf x (mem_univ _) y (mem_univ _) hne he)
      (mem_filter.mpr ⟨mem_univ _, hx⟩) (mem_filter.mpr ⟨mem_univ _, hy⟩)
  have ht (x : X) : Nonempty (↥(N x) ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hr x
  let g (x : X) := Classical.choice (ht x)
  have hp (v : V) (j : Fin (r * (c - 1) + 1)) :
      ∃ a : Fin r, ∀ x (hx : v ∈ N x), f x = j → a = g x ⟨v, hx⟩ := by
    by_cases hh : ∃ x, v ∈ N x ∧ f x = j
    · obtain ⟨x, hx, rfl⟩ := hh
      refine ⟨g x ⟨v, hx⟩, fun y hy he => ?_⟩
      obtain rfl := hu v y x (mem_filter.mp hy).2 (mem_filter.mp hx).2 he
      rfl
    · exact ⟨0, fun x hx he => (hh ⟨x, hx, he⟩).elim⟩
  choose p hp using hp
  refine ⟨f, p, hu, fun x v w hv hw he => ?_⟩
  rw [hp v _ x (mem_filter.mpr ⟨mem_univ _, hv⟩) rfl,
      hp w _ x (mem_filter.mpr ⟨mem_univ _, hw⟩) rfl] at he
  exact congrArg Subtype.val ((g x).injective he)

/-- The register length in alphabet symbols. -/
abbrev width (r L : ℕ) := (2 * r + 2) * L

/-- Number of blocks between consecutive anchors, with `T` bits per block. -/
abbrev batch (r T : ℕ) := 2 * r * T + 2

abbrev layers (r q k L : ℕ) := q * batch r (k * L) * L

abbrev Block (r q k L : ℕ) := Fin q × Fin (batch r (k * L))

def layer (r q k L : ℕ) : Block r q k L × Fin L ≃ Fin (layers r q k L) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem layer_val (i : Fin q) (j : Fin (batch r (k * L))) (d : Fin L) :
    (layer r q k L ((i, j), d)).val = (i.val * batch r (k * L) + j.val) * L + d.val := by
  change d.val + L * (j.val + batch r (k * L) * i.val) = _
  ring

/-- Start each anchor at the boundary of the first two blocks. -/
def anchor (r k L : ℕ) [NeZero L] (i : Fin q) : Fin (layers r q k L) :=
  layer r q k L ((i, ⟨1, by unfold batch; omega⟩), 0)

theorem anchor_val [NeZero L] (i : Fin q) :
    (anchor r k L i).val = (i.val * batch r (k * L) + 1) * L := by
  simp [anchor, layer_val]

/-! ## Packing inside a color interval -/

section Arithmetic

variable {T : ℕ}

/-- Binary slots relative to an anchor. The first two blocks use the
private part of their shared window. Later blocks advance by `T-1`,
one slot less than the shift of their windows. -/
def offset (a : Fin r) (j : Fin (batch r T)) (d : Fin (T - 1)) : ℕ :=
  if j.val < 2 then T + (2 * a.val + j.val) * T + d.val
  else width r T + (j.val - 2) * (T - 1) + d.val

theorem offset_lt (a : Fin r) (j : Fin (batch r T)) (d : Fin (T - 1)) :
    offset a j d < width r T ↔ j.val < 2 := by
  unfold offset width
  split
  · rename_i hj
    have hh := Nat.mul_le_mul_right T (show 2 * a.val + j.val + 2 ≤ 2 * r + 2 by omega)
    rw [Nat.add_mul (2 * a.val + j.val) 2] at hh
    omega
  · omega

theorem width_le (r T : ℕ) : width r T ≤ batch r T * T := by
  unfold width batch
  have hh : 2 * r ≤ 2 * r * T ∨ T = 0 := by
    rcases eq_or_ne T 0 with h | h
    · exact .inr h
    · exact .inl (Nat.le_mul_of_pos_right _ (by omega))
  rcases hh with he | rfl
  · exact Nat.mul_le_mul_right T (by omega)
  · simp

theorem offset_range (a : Fin r) (j : Fin (batch r T)) (d : Fin (T - 1)) :
    offset a j d < batch r T * T := by
  by_cases hj : j.val < 2
  · exact lt_of_lt_of_le ((offset_lt _ _ _).mpr hj) (width_le _ _)
  rw [offset, ite_eq_right hj]
  have hh := Nat.mul_le_mul_right (T - 1) (show j.val - 2 + 1 ≤ 2 * r * T by
    have := j.isLt; unfold batch at this; omega)
  rw [Nat.succ_mul] at hh
  unfold width batch
  rw [Nat.add_mul, Nat.add_mul (2 * r * T) 2]
  have hp : 2 * r * T * (T - 1) + 2 * r * T = 2 * r * T * T := by
    rw [← Nat.mul_succ, show (T - 1).succ = T by have := d.isLt; omega]
  omega

theorem offset_visible (a : Fin r) (j : Fin (batch r T)) (d : Fin (T - 1)) :
    j.val * T ≤ offset a j d ∧ offset a j d + T < j.val * T + width r T := by
  by_cases hj : j.val < 2
  · have hx := Nat.mul_le_mul_right T (show 2 * a.val + 3 ≤ 2 * r + 2 by omega)
    rw [Nat.add_mul (2 * a.val) 3] at hx
    unfold width
    rw [offset, ite_eq_left hj, Nat.add_mul (2 * a.val) j.val]
    omega
  rw [offset, ite_eq_right hj]
  have hb : j.val - 2 ≤ 2 * r * T := by
    have := j.isLt
    unfold batch at this
    omega
  have he : (j.val - 2) * (T - 1) + (j.val - 2) + 2 * T = j.val * T := by
    rw [← Nat.mul_succ, show (T - 1).succ = T by have := d.isLt; omega,
       ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  unfold width
  rw [Nat.add_mul]
  omega

private theorem unflatten {x y u v T : ℕ} (hu : u < T) (hv : v < T)
    (he : x * T + u = y * T + v) : x = y ∧ u = v := by
  have hx : (x * T + u) / T = x :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have hy : (y * T + v) / T = y :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  rw [he, hy] at hx
  subst x
  exact ⟨rfl, Nat.add_left_cancel he⟩

theorem offset_unique {a a' : Fin r} {j j' : Fin (batch r T)} {d d' : Fin (T - 1)}
    (he : offset a j d = offset a' j' d') :
    j = j' ∧ d = d' ∧ (j.val < 2 → a = a') := by
  have hh : j.val < 2 ↔ j'.val < 2 := by rw [← offset_lt a j d, he, offset_lt]
  by_cases hj : j.val < 2
  · rw [offset, offset, ite_eq_left hj, ite_eq_left (hh.mp hj), add_assoc, add_assoc] at he
    have hj' := hh.mp hj
    obtain ⟨ha, hd⟩ := unflatten (by omega : d.val < T) (by omega : d'.val < T)
      (Nat.add_left_cancel he)
    exact ⟨Fin.ext (by omega), Fin.ext hd, fun _ => Fin.ext (by omega)⟩
  · rw [offset, offset, ite_eq_right hj, ite_eq_right (mt hh.mpr hj), add_assoc,
      add_assoc] at he
    have hj' := mt hh.mpr hj
    obtain ⟨ha, hd⟩ := unflatten d.isLt d'.isLt (Nat.add_left_cancel he)
    exact ⟨Fin.ext (by omega), Fin.ext hd, fun h => (hj h).elim⟩

end Arithmetic

section Assign

variable {T z : ℕ} (P : Layout A r q)

def base (r T : ℕ) (i : Fin q) := (i.val * batch r T + 1) * T

def region (r T : ℕ) (i : Fin q) (z : ℕ) :=
  base r T i ≤ z ∧ z < base r T i + batch r T * T

theorem region_unique {i i' : Fin q} (h : region r T i z) (h' : region r T i' z) :
    i = i' := by
  unfold region base at *
  rw [Nat.add_mul, Nat.mul_assoc, one_mul] at h h'
  apply Fin.ext
  exact (unflatten (show z - (i.val * (batch r T * T) + T) < batch r T * T by omega)
    (show z - (i'.val * (batch r T * T) + T) < batch r T * T by omega)
    (x := i.val) (y := i'.val) (by omega)).1

def shared (T : ℕ) (v : V) (z : ℕ) (x : X) :=
  A x v ≠ 0 ∧ base r T (P.color x) ≤ z ∧ z < base r T (P.color x) + width r T

theorem shared_region {v : V} {x : X} (h : P.shared T v z x) :
    region r T (P.color x) z :=
  ⟨h.2.1, lt_of_lt_of_le h.2.2 (Nat.add_le_add_left (width_le _ _) _)⟩

theorem shared_unique {v : V} {x y : X} (h : P.shared T v z x) (h' : P.shared T v z y) :
    x = y :=
  P.unique v x y h.1 h'.1 (region_unique (P.shared_region h) (P.shared_region h'))

open Classical in
/-- At a shared position use the identity of the check. Elsewhere each
wire has its own storage. -/
noncomputable def cell (T : ℕ) (v : V) (z : ℕ) : X ⊕ V :=
  if h : ∃ x, P.shared T v z x then .inl h.choose else .inr v

theorem cell_of_shared {v : V} {x : X} (h : P.shared T v z x) :
    P.cell T v z = .inl x := by
  unfold cell
  split
  · rename_i hx
    rw [P.shared_unique hx.choose_spec h]
  · exact (‹¬ ∃ y, _› ⟨x, h⟩).elim

theorem cell_eq {v w : V} (h : P.cell T v z = P.cell T w z) :
    v = w ∨ ∃ x, P.shared T v z x ∧ P.shared T w z x := by
  unfold cell at h
  split at h <;> split at h
  · rename_i hv hw
    exact .inr ⟨hv.choose, hv.choose_spec, (Sum.inl.inj h).symm ▸ hw.choose_spec⟩
  · contradiction
  · contradiction
  · exact .inl (Sum.inr.inj h)

abbrev Request (V : Type*) (r q T : ℕ) := (V × Fin q × Fin (batch r T)) × Fin (T - 1)

def slot (a : Request V r q T) :=
  base r T a.1.2.1 + offset (P.port a.1.1 a.1.2.1) a.1.2.2 a.2

theorem slot_region (a : Request V r q T) : region r T a.1.2.1 (P.slot a) :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (offset_range _ _ _) _⟩

noncomputable def key (a : Request V r q T) : ℕ × (X ⊕ V) :=
  (P.slot a, P.cell T a.1.1 (P.slot a))

/-- No two requests address the same stored bit, even after identifying
the visible positions of all wires of a check. -/
theorem key_injective : Function.Injective (P.key (T := T)) := by
  rintro ⟨⟨v, i, j⟩, d⟩ ⟨⟨w, i', j'⟩, d'⟩ he
  obtain ⟨hs, hc⟩ := Prod.mk.inj he
  have hi : i = i' := region_unique
    (P.slot_region ((v, i, j), d)) (hs.symm ▸ P.slot_region ((w, i', j'), d'))
  subst i'
  have ho : offset (P.port v i) j d = offset (P.port w i) j' d' := Nat.add_left_cancel hs
  obtain ⟨rfl, rfl, hp⟩ := offset_unique ho
  rw [← hs] at hc
  suffices v = w by rw [this]
  rcases P.cell_eq hc with h | ⟨x, hv, hw⟩
  · exact h
  have hx : i = P.color x := region_unique (P.slot_region ((v, i, j), d)) (P.shared_region hv)
  subst i
  exact P.apart x v w hv.1 hw.1 (hp ((offset_lt _ _ _).mp (Nat.lt_of_add_lt_add_left hv.2.2)))

end Assign

section Visibility

variable [NeZero L] (P : Layout A r q)

def time (k L : ℕ) [NeZero L] (x : X) := anchor r k L (P.color x)

theorem base_time (x : X) : k * (P.time k L x).val = base r (k * L) (P.color x) := by
  rw [time, anchor_val, base]; ring

omit [NeZero L] in
theorem width_mul (r k L : ℕ) : k * width r L = width r (k * L) := by
  unfold width
  ring

theorem shared_of_visible {v : V} {x : X} {p : ℕ}
    (h : A x v ≠ 0) (lo : (P.time k L x).val ≤ p) (hi : p < (P.time k L x).val + width r L)
    (d : Fin k) : P.shared (k * L) v (k * p + d.val) x := by
  have hl := Nat.mul_le_mul_left k lo
  have hh := Nat.mul_le_mul_left k (show p + 1 ≤ (P.time k L x).val + width r L from hi)
  rw [P.base_time] at hl
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, P.base_time, width_mul] at hh
  exact ⟨h, by omega, by omega⟩

theorem separated [NeZero k] : Separated (width r L) A (P.time k L) := by
  intro v z x y hx hy
  exact P.shared_unique (P.shared_of_visible hx.1 hx.2.1 hx.2.2 0)
    (P.shared_of_visible hy.1 hy.2.1 hy.2.2 0)

omit [NeZero L] in
/-- Every layer in a block sees all its private data. -/
theorem slot_visible (v : V) (a : Block r q k L) (l : Fin L) (d : Fin (k * L - 1)) :
    k * (layer r q k L (a, l)).val ≤ P.slot ((v, a), d) ∧
    P.slot ((v, a), d) < k * ((layer r q k L (a, l)).val + width r L) := by
  obtain ⟨i, j⟩ := a
  rw [Nat.mul_add k _ (width r L), width_mul]
  have ht : k * (layer r q k L ((i, j), l)).val =
      (i.val * batch r (k * L)) * (k * L) + j.val * (k * L) + k * l.val := by
    rw [layer_val]; ring
  rw [ht]
  change _ ≤ base r (k * L) i + offset (P.port v i) j d ∧
    base r (k * L) i + offset (P.port v i) j d < _
  rw [base, Nat.add_mul, one_mul]
  have hh := offset_visible (P.port v i) j d
  have := Nat.mul_le_mul_left k l.isLt.le
  omega

end Visibility

/-! ## Alphabet symbols and word recovery -/

/-- One symbol carries `k` bits and one of `h` auxiliary values.
The auxiliary value lets one tune the alphabet size between powers of two. -/
abbrev alphabet (k h : ℕ) := 2 ^ k * h

abbrev Label (k h L : ℕ) := (Fin (k * L - 1) → Bool) × (Fin (L - 1) → Fin h)

abbrev Labels (V : Type*) (r q k h L : ℕ) := V × Block r q k L → Label k h L

theorem label_card (k h L : ℕ) [NeZero k] [NeZero L] :
    Fintype.card (Label k h L) * (2 * h) = alphabet k h ^ L := by
  simp only [Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [mul_mul_mul_comm, ← pow_succ, ← pow_succ,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne _)),
    Nat.sub_add_cancel (NeZero.pos L), alphabet, mul_pow, pow_mul]

variable [NeZero h]

/-- The same auxiliary value is offered in a whole group of `k`
consecutive slots. Exactly one of them starts an alphabet symbol. -/
def entry (u : Label k h L) (d : Fin (k * L - 1)) : Bool × Fin h :=
  (u.1 d, if i : d.val / k < L - 1 then u.2 ⟨_, i⟩ else 0)

noncomputable def pack (k h : ℕ) [NeZero h] : ((Fin k → Bool) × Fin h) ≃ ZMod (alphabet k h) :=
  Fintype.equivOfCardEq (by simp [alphabet, ZMod.card])

variable (P : Layout A r q)

/-- Extend the assigned bits to the unused positions arbitrarily. -/
noncomputable def data (u : Labels V r q k h L) (v : V) (z : ℕ) : Bool × Fin h :=
  Function.extend P.key (fun a : Request V r q (k * L) => entry (u a.1) a.2)
    (fun _ => (false, 0)) (z, P.cell (k * L) v z)

theorem data_slot (u : Labels V r q k h L) (w : V × Block r q k L) (d : Fin (k * L - 1)) :
    P.data u w.1 (P.slot (w, d)) = entry (u w) d :=
  P.key_injective.extend_apply (fun a => entry (u a.1) a.2) (fun _ => (false, 0)) (w, d)

noncomputable def source (u : Labels V r q k h L) (v : V) (p : ℕ) : ZMod (alphabet k h) :=
  pack k h (fun d => (P.data u v (k * p + d.val)).1, (P.data u v (k * p)).2)

noncomputable def paths (u : Labels V r q k h L) (v : V) :=
  windows (width r L) (layers r q k L) (P.source u v)

variable [NeZero L]

theorem route (u : Labels V r q k h L) (v : V) : Route (P.paths u v) :=
  windows_route _

theorem synced [NeZero k] (u : Labels V r q k h L) :
    Synced A (P.time k L) (P.paths u) := by
  intro x v w hv hw
  funext d
  let p := index (P.time k L x).val d
  obtain ⟨hl, hh⟩ := index_range (P.time k L x).val d
  have he (a : Fin k) : P.data u v (k * p + a.val) = P.data u w (k * p + a.val) := by
    rw [data, data, P.cell_of_shared (P.shared_of_visible hv hl hh a),
      P.cell_of_shared (P.shared_of_visible hw hl hh a)]
  have hz : P.data u v (k * p) = P.data u w (k * p) := he 0
  change P.source u v p = P.source u w p
  unfold source
  simp_rw [he, hz]

theorem source_eq [NeZero k] {u u' : Labels V r q k h L} {v : V}
    {a : Block r q k L} {l : Fin L}
    (he : P.paths u v (layer r q k L (a, l)) = P.paths u' v (layer r q k L (a, l)))
    (d : Fin (k * L - 1)) :
    P.source u v (P.slot ((v, a), d) / k) = P.source u' v (P.slot ((v, a), d) / k) := by
  let p := P.slot ((v, a), d) / k
  let i := layer r q k L (a, l)
  obtain ⟨hl, hh⟩ := P.slot_visible v a l d
  have hlo : i.val ≤ p := (Nat.le_div_iff_mul_le (NeZero.pos k)).mpr
    (by rw [mul_comm]; exact hl)
  have hhi : p < i.val + width r L := (Nat.div_lt_iff_lt_mul (NeZero.pos k)).mpr
    (by rw [mul_comm (i.val + width r L) k]; exact hh)
  have hc := congrFun he (digit (width r L) p)
  rwa [paths, paths, windows, windows, index_digit hlo hhi] at hc

omit [NeZero L] [NeZero h] in
theorem slot_aux [NeZero k] (w : V × Block r q k L) (i : Fin (L - 1)) :
    ∃ d : Fin (k * L - 1), d.val / k = i.val ∧ P.slot (w, d) % k = 0 := by
  let a := base r (k * L) w.2.1 + if w.2.2.val < 2 then
      k * L + (2 * (P.port w.1 w.2.1).val + w.2.2.val) * (k * L)
    else width r (k * L) + (w.2.2.val - 2) * (k * L - 1)
  have ha (d : Fin (k * L - 1)) : P.slot (w, d) = a + d.val := by
    unfold slot offset a
    split <;> exact (add_assoc _ _ _).symm
  let z := index (a + i.val * k) (0 : Fin k)
  have hr : a + i.val * k ≤ z ∧ z < a + i.val * k + k := index_range _ _
  have hi := Nat.mul_le_mul_right k (show i.val + 2 ≤ L by omega)
  rw [Nat.add_mul, mul_comm L] at hi
  have := NeZero.pos k
  let d : Fin (k * L - 1) := ⟨z - a, by omega⟩
  have hd : a + d.val = z := by unfold d; simp; omega
  refine ⟨d, Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega), ?_⟩
  rw [ha, hd]
  exact congrArg Fin.val (digit_index (a + i.val * k) (0 : Fin k))

/-- Equality at one site forces equality of the entire private label
at that block. There is no condition on the other labels. -/
theorem determined [NeZero k] {u u' : Labels V r q k h L} {v : V}
    {a : Block r q k L} {l : Fin L}
    (he : P.paths u v (layer r q k L (a, l)) = P.paths u' v (layer r q k L (a, l))) :
    u (v, a) = u' (v, a) := by
  apply Prod.ext
  · funext d
    let z := P.slot ((v, a), d)
    have ht := congrFun (Prod.mk.inj ((pack k h).injective (P.source_eq he d))).1 (digit k z)
    have hz : k * (z / k) + (digit k z).val = z := (add_comm _ _).trans (Nat.mod_add_div z k)
    change (P.data u v (k * (z / k) + (digit k z).val)).1 =
      (P.data u' v (k * (z / k) + (digit k z).val)).1 at ht
    rw [hz] at ht
    unfold z at ht
    rw [P.data_slot u (v, a), P.data_slot u' (v, a)] at ht
    exact ht
  · funext i
    obtain ⟨d, hi, hd⟩ := P.slot_aux (v, a) i
    have ht := (Prod.mk.inj ((pack k h).injective (P.source_eq he d))).2
    have hz := Nat.mod_add_div (P.slot ((v, a), d)) k
    rw [hd, zero_add] at hz
    rw [hz, P.data_slot u (v, a), P.data_slot u' (v, a)] at ht
    simpa [entry, hi, i.isLt] using ht

end Layout

end WindowCode.Linked
