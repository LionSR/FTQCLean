/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RG.ToricCode

/-!
# The renormalization group decoder with faulty syndrome measurements

The memory experiment of the toric code with `T` rounds of noisy measurement of the vertex checks,
followed by a perfect readout, decoded by the decoder of Bravyi and Haah on the space-time history.
The space-time sites are `(x, y, t)` in `(ℤ / L) ^ 3`; the rounds are `t = 0, …, T`, and the
times `t > T` carry no detector and harmless dummy faults, so that time is not periodic.

* Faults: `(0, (x, y, t))`, `(1, (x, y, t))` are `Z` errors on the horizontal and vertical edges at
  `(x, y)` just before round `t ≤ T`; `(2, (x, y, t))` is a wrong outcome of the check at `(x, y)`
  in round `t < T` (round `T` is the perfect readout).
* Detectors: `H3 y (v, t)` is the change of the outcome at `v` between rounds `t - 1` and `t`.
* Harmless faults (`S3`): no detector fires and the net data error over all rounds is a product of
  face operators. These are exactly the faults after which the perfect readout recovers the logical
  state.

* `spaceTimeData`: this is a topological code in the sense of Bravyi and Haah (arXiv:1112.3252,
  Definition 1) on `(ℤ / L) ^ 3`, at the scale `L / 3`, if `T + L / 3 + 2 ≤ L`.
* `spaceTime_prob_fail_le`: so under local stochastic noise of rate `p` on the space-time sites
  (each holds two data faults and one measurement fault), the decoder fails with probability at most
  `L ^ 3 (16384000 p) ^ (((L / 3 - 2) / 6) ^ log_6 3)`: the exponent `log_6 3` of perfect syndromes.
-/

open Finset

namespace RGDecoder

namespace SpaceTime

open Toric

variable {L : ℕ} [NeZero L] (T : ℕ)

/-- The space-time sites `(x, y, t)`. -/
abbrev V3 (L : ℕ) : Type := ZMod L × ZMod L × ZMod L

/-- The faults: a kind and a site. -/
abbrev E3 (L : ℕ) : Type := Fin 3 × V3 L

/-- The wrong outcomes of the measurement rounds `t < T`. -/
def mm (y : E3 L → F2) (z : V3 L) : F2 := if z.2.2.val < T then y (2, z) else 0

/-- The detectors: the change of the outcome of the check at `v` from round `t - 1` to round `t`,
for `t ≤ T`. -/
def H3 : (E3 L → F2) →ₗ[F2] (V3 L → F2) where
  toFun y c := if c.2.2.val ≤ T then y (0, c) + y (1, c) + y (0, (c.1 - 1, c.2.1, c.2.2)) +
    y (1, (c.1, c.2.1 - 1, c.2.2)) + mm T y c + mm T y (c.1, c.2.1, c.2.2 - 1) else 0
  map_add' a b := by
    funext c
    simp only [Pi.add_apply, mm]
    split_ifs <;> ring
  map_smul' r a := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mm]
    split_ifs <;> ring

omit [NeZero L] in
theorem H3_apply (y : E3 L → F2) (c : V3 L) : H3 T y c = if c.2.2.val ≤ T then
    y (0, c) + y (1, c) + y (0, (c.1 - 1, c.2.1, c.2.2)) + y (1, (c.1, c.2.1 - 1, c.2.2)) +
      mm T y c + mm T y (c.1, c.2.1, c.2.2 - 1) else 0 := rfl

/-- The data errors of the layer `t`, as `Z` errors of the toric code. -/
def layer (y : E3 L → F2) (t : ZMod L) : Toric.Edge L → F2 :=
  fun e => y (Fin.castSucc e.1, (e.2.1, e.2.2, t))

/-- The net data error over the rounds `0, …, T`. -/
def proj : (E3 L → F2) →ₗ[F2] (Toric.Edge L → F2) where
  toFun y := ∑ k ∈ range (T + 1), layer y k
  map_add' a b := by
    rw [← sum_add_distrib]
    rfl
  map_smul' r a := by
    rw [smul_sum]
    rfl

omit [NeZero L] in
theorem proj_apply (y : E3 L → F2) (e : Toric.Edge L) :
    proj T y e = ∑ k ∈ range (T + 1), y (Fin.castSucc e.1, (e.2.1, e.2.2, (k : ZMod L))) := by
  simp [proj, layer, Finset.sum_apply]

omit [NeZero L] in
theorem H3_active (y : E3 L → F2) (v : Toric.Vert L) {t : ZMod L} (ht : t.val ≤ T) :
    H3 T y (v.1, v.2, t) = Toric.H (layer y t) v + mm T y (v.1, v.2, t) +
      mm T y (v.1, v.2, t - 1) := by
  rw [H3_apply]
  dsimp only
  simp only [ht, ↓reduceIte]
  rw [Toric.H_apply]
  rfl

/-- **The data errors of all rounds have the syndrome of the sum of the detectors.** -/
theorem H_proj (hT : T + 1 < L) (y : E3 L → F2) (v : Toric.Vert L) :
    Toric.H (proj T y) v = ∑ k ∈ range (T + 1), H3 T y (v.1, v.2, (k : ZMod L)) := by
  have hval : ∀ k ∈ range (T + 1), ((k : ℕ) : ZMod L).val ≤ T := fun k hk => by
    rw [ZMod.val_cast_of_lt (by have := mem_range.1 hk; omega)]
    exact Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [sum_congr rfl fun k hk => H3_active T y v (hval k hk)]
  simp only [sum_add_distrib]
  have h1 : Toric.H (proj T y) v = ∑ k ∈ range (T + 1), Toric.H (layer y k) v := by
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
  have hm1 : mm T y (v.1, v.2, (T : ZMod L)) = 0 := by
    simp [mm, ZMod.val_cast_of_lt (show T < L by omega)]
  have hm2 : mm T y (v.1, v.2, ((0 : ℕ) : ZMod L) - 1) = 0 := by
    have : ((((0 : ℕ) : ZMod L) - 1).val) = L - 1 := by
      have := val_neg_one_add_one (L := L)
      simp only [Nat.cast_zero, zero_sub]
      omega
    have h' : ¬ (L - 1 < T) := by omega
    simp only [mm, this, h', ↓reduceIte]
  have e1 : ∑ k ∈ range (T + 1), mm T y (v.1, v.2, (k : ZMod L)) =
      ∑ k ∈ range T, mm T y (v.1, v.2, (k : ZMod L)) := by
    rw [sum_range_succ, hm1, add_zero]
  have e2 : ∑ k ∈ range (T + 1), mm T y (v.1, v.2, (k : ZMod L) - 1) =
      ∑ k ∈ range T, mm T y (v.1, v.2, (k : ZMod L)) := by
    rw [sum_range_succ', hm2, add_zero]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring_nf
  rw [h1, e1, e2]
  have := F2.add_self (∑ k ∈ range T, mm T y (v.1, v.2, (k : ZMod L)))
  linear_combination (exp := 1) -this

/-! ### Parity -/

omit [NeZero L] in
theorem sum_H_eq_zero (z : Toric.Edge L → F2) [NeZero L] : ∑ v, Toric.H z v = 0 := by
  simp only [Toric.H_apply, sum_add_distrib]
  have e1 : ∑ v : Toric.Vert L, z (0, (v.1 - 1, v.2)) = ∑ v, z (0, v) :=
    Fintype.sum_equiv ((Equiv.subRight 1).prodCongr (Equiv.refl _)) _ _ fun _ => rfl
  have e2 : ∑ v : Toric.Vert L, z (1, (v.1, v.2 - 1)) = ∑ v, z (1, v) :=
    Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subRight 1)) _ _ fun _ => rfl
  rw [e1, e2]
  have h2 := F2.add_self (∑ v, z (0, v))
  have h3 := F2.add_self (∑ v, z (1, v))
  linear_combination (exp := 1) h2 + h3

theorem sum_time (hT : T < L) (f : ZMod L → F2) :
    ∑ t, (if t.val ≤ T then f t else 0) = ∑ k ∈ range (T + 1), f k := by
  rw [← sum_filter]
  refine sum_bij' (fun t _ => t.val) (fun k _ => (k : ZMod L)) (fun t ht => ?_) (fun k hk => ?_)
    (fun t _ => ZMod.natCast_zmod_val t) (fun k hk => ?_) (fun t _ => ?_)
  · exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 ht).2)
  · have := mem_range.1 hk
    exact mem_filter.2 ⟨mem_univ _, by rw [ZMod.val_cast_of_lt (by omega)]; omega⟩
  · have := mem_range.1 hk
    exact ZMod.val_cast_of_lt (by omega)
  · rw [ZMod.natCast_zmod_val]

/-- Every fault flips an even number of detectors. -/
theorem card_defects_eq_zero (hT : T + 1 < L) (y : E3 L → F2) :
    ((univ.filter (H3 T y · ≠ 0)).card : F2) = 0 := by
  have h1 : ∑ c, H3 T y c = ((univ.filter (H3 T y · ≠ 0)).card : F2) := by
    rw [← sum_filter_ne_zero, cast_card]
    exact sum_congr rfl fun v hv => F2.eq_one_of_ne_zero (mem_filter.1 hv).2
  rw [← h1, Fintype.sum_prod_type]
  have h2 : ∀ x : ZMod L, ∑ q : ZMod L × ZMod L, H3 T y (x, q) =
      ∑ w : ZMod L, Toric.H (proj T y) (x, w) := by
    intro x
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    rw [H_proj T hT, ← sum_time T (by omega) (fun t => H3 T y (x, w, t))]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · rw [H3_apply]
      dsimp only
      simp only [ht, ↓reduceIte]
  rw [sum_congr rfl fun x _ => h2 x, ← Fintype.sum_prod_type']
  exact sum_H_eq_zero _

/-! ### Single faults and paths -/

theorem fin3_ne : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide

omit [NeZero L] in
theorem H3_single_zero {u : V3 L} (hu : u.2.2.val ≤ T) :
    H3 T (Pi.single ((0 : Fin 3), u) 1) =
      Pi.single u 1 + Pi.single (u.1 + 1, u.2.1, u.2.2) 1 := by
  obtain ⟨u1, u2, u3⟩ := u
  funext c
  obtain ⟨c1, c2, c3⟩ := c
  rw [H3_apply]
  simp only [mm, Pi.single_apply, Prod.mk.injEq, fin3_ne, false_and, ite_false, ite_self,
    add_zero, Pi.add_apply, true_and, sub_eq_iff_eq_add]
  split_ifs <;> simp_all

omit [NeZero L] in
theorem H3_single_one {u : V3 L} (hu : u.2.2.val ≤ T) :
    H3 T (Pi.single ((1 : Fin 3), u) 1) =
      Pi.single u 1 + Pi.single (u.1, u.2.1 + 1, u.2.2) 1 := by
  obtain ⟨u1, u2, u3⟩ := u
  funext c
  obtain ⟨c1, c2, c3⟩ := c
  rw [H3_apply]
  simp only [mm, Pi.single_apply, Prod.mk.injEq, fin3_ne.2.2, false_and, ite_false,
    ite_self, add_zero, Pi.add_apply, true_and, sub_eq_iff_eq_add]
  split_ifs <;> simp_all

omit [NeZero L] in
theorem H3_single_two (hT : T + 1 < L) {u : V3 L} (hu : u.2.2.val < T) :
    H3 T (Pi.single ((2 : Fin 3), u) 1) =
      Pi.single u 1 + Pi.single (u.1, u.2.1, u.2.2 + 1) 1 := by
  obtain ⟨u1, u2, u3⟩ := u
  simp only at hu
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have hv : (u3 + 1).val = u3.val + 1 := by
    rw [ZMod.val_add_of_lt (by rw [h1]; omega), h1]
  have hm : ∀ z : V3 L, mm T (Pi.single ((2 : Fin 3), (u1, u2, u3)) 1) z =
      if z = (u1, u2, u3) then 1 else 0 := by
    intro z
    unfold mm
    by_cases hz : z = (u1, u2, u3)
    · subst hz
      simp [hu]
    · have : ((2 : Fin 3), z) ≠ (2, (u1, u2, u3)) := fun h => hz (Prod.ext_iff.1 h).2
      simp [hz]
  have hd : ∀ (k : Fin 3) (z : V3 L), k ≠ 2 →
      (Pi.single ((2 : Fin 3), (u1, u2, u3)) (1 : F2) : E3 L → F2) (k, z) = 0 :=
    fun k z hk => Pi.single_eq_of_ne (fun h => hk (Prod.ext_iff.1 h).1) _
  have hne : u3 ≠ u3 + 1 := by
    intro h
    have := congrArg ZMod.val h
    omega
  funext c
  obtain ⟨c1, c2, c3⟩ := c
  rw [H3_apply]
  dsimp only
  rw [hd 0 _ (by decide), hd 1 _ (by decide), hd 0 _ (by decide), hd 1 _ (by decide), hm, hm]
  simp only [Pi.add_apply, Pi.single_apply, zero_add]
  have e1 : ((c1, c2, c3 - 1) = (u1, u2, u3)) ↔ ((c1, c2, c3) = (u1, u2, u3 + 1)) := by
    simp only [Prod.mk.injEq, sub_eq_iff_eq_add]
  simp only [e1]
  by_cases hc : c3.val ≤ T
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    have h1 : (c1, c2, c3) ≠ (u1, u2, u3) := fun h => by
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      rw [h.2.2] at hc
      omega
    have h2 : (c1, c2, c3) ≠ (u1, u2, u3 + 1) := fun h => by
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      rw [h.2.2, hv] at hc
      omega
    simp [h1, h2]

omit [NeZero L] in
theorem H3_path (s : ℕ → E3 L → F2) (f : ℕ → V3 L) (n : ℕ)
    (h : ∀ k < n, H3 T (s k) = Pi.single (f k) 1 + Pi.single (f (k + 1)) 1) :
    H3 T (∑ k ∈ range n, s k) = Pi.single (f 0) 1 + Pi.single (f n) 1 := by
  induction n with
  | zero => simp [F2.vec_add_self]
  | succ n ih =>
    rw [sum_range_succ, map_add, ih fun k hk => h k (by omega), h n (by omega)]
    have := F2.vec_add_self (Pi.single (f n) (1 : F2))
    linear_combination (exp := 1) this

/-- The path of `n` steps in the direction `x` from `p`. -/
def xpath (p : V3 L) (n : ℕ) : E3 L → F2 :=
  ∑ k ∈ range n, Pi.single ((0 : Fin 3), (p.1 + (k : ZMod L), p.2.1, p.2.2)) 1

/-- The path of `n` steps in the direction `y` from `p`. -/
def ypath (p : V3 L) (n : ℕ) : E3 L → F2 :=
  ∑ k ∈ range n, Pi.single ((1 : Fin 3), (p.1, p.2.1 + (k : ZMod L), p.2.2)) 1

/-- The path of `n` steps in time from `p`: wrong outcomes at the vertex of `p`. -/
def tpath (p : V3 L) (n : ℕ) : E3 L → F2 :=
  ∑ k ∈ range n, Pi.single ((2 : Fin 3), (p.1, p.2.1, p.2.2 + (k : ZMod L))) 1

omit [NeZero L] in
theorem sum_single_ne {f : ℕ → E3 L} {n : ℕ} {e : E3 L}
    (h : (∑ k ∈ range n, Pi.single (f k) (1 : F2) : E3 L → F2) e ≠ 0) : ∃ k < n, e = f k := by
  rw [Finset.sum_apply] at h
  obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨k, mem_range.1 hk, ?_⟩
  by_contra h'
  exact hne (Pi.single_eq_of_ne h' _)

omit [NeZero L] in
theorem H3_xpath {p : V3 L} (hp : p.2.2.val ≤ T) (n : ℕ) :
    H3 T (xpath p n) = Pi.single p 1 + Pi.single (p.1 + n, p.2.1, p.2.2) 1 := by
  have := H3_path T (fun k => Pi.single ((0 : Fin 3), (p.1 + (k : ZMod L), p.2.1, p.2.2)) 1)
    (fun k => (p.1 + (k : ZMod L), p.2.1, p.2.2)) n fun k _ => by
      rw [H3_single_zero T (u := (p.1 + (k : ZMod L), p.2.1, p.2.2)) hp]
      push_cast
      ring_nf
  simpa [xpath] using this

omit [NeZero L] in
theorem H3_ypath {p : V3 L} (hp : p.2.2.val ≤ T) (n : ℕ) :
    H3 T (ypath p n) = Pi.single p 1 + Pi.single (p.1, p.2.1 + n, p.2.2) 1 := by
  have := H3_path T (fun k => Pi.single ((1 : Fin 3), (p.1, p.2.1 + (k : ZMod L), p.2.2)) 1)
    (fun k => (p.1, p.2.1 + (k : ZMod L), p.2.2)) n fun k _ => by
      rw [H3_single_one T (u := (p.1, p.2.1 + (k : ZMod L), p.2.2)) hp]
      push_cast
      ring_nf
  simpa [ypath] using this

omit [NeZero L] in
theorem H3_tpath (hT : T + 1 < L) {p : V3 L} {n : ℕ}
    (hp : ∀ k < n, (p.2.2 + (k : ZMod L)).val < T) :
    H3 T (tpath p n) = Pi.single p 1 + Pi.single (p.1, p.2.1, p.2.2 + n) 1 := by
  have := H3_path T (fun k => Pi.single ((2 : Fin 3), (p.1, p.2.1, p.2.2 + (k : ZMod L))) 1)
    (fun k => (p.1, p.2.1, p.2.2 + (k : ZMod L))) n fun k hk => by
      rw [H3_single_two T hT (u := (p.1, p.2.1, p.2.2 + (k : ZMod L))) (hp k hk)]
      push_cast
      ring_nf
  simpa [tpath] using this

omit [NeZero L] in
theorem val_add_nat {z : ZMod L} {k : ℕ} (h : z.val + k < L) : (z + k).val = z.val + k := by
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt (by omega)]
  exact h

/-! ### The topological order -/

/-- The site of a fault. -/
def site3 (u : V3 L) : LatticeSite L 3 := ![u.1, u.2.1, u.2.2]

/-- The elementary cube of a detector: the vertices are the sites of its faults. -/
def cube3 (c : V3 L) : LatticeSite L 3 := ![c.1 - 1, c.2.1 - 1, c.2.2 - 1]

theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

omit [NeZero L] in
theorem cube3_eq (c : V3 L) (j : Fin 3) : cube3 c j = site3 c j - 1 := by
  rcases fin3_cases j with rfl | rfl | rfl <;> rfl

omit [NeZero L] in
/-- A detector that fires has a fault at a site of its cube. -/
theorem H3_ne {y : E3 L → F2} {c : V3 L} (h : H3 T y c ≠ 0) : c.2.2.val ≤ T ∧
    ∃ i, y i ≠ 0 ∧ ∀ j, site3 i.2 j = site3 c j ∨ site3 i.2 j + 1 = site3 c j := by
  rw [H3_apply] at h
  split_ifs at h with hc
  · refine ⟨hc, ?_⟩
    obtain ⟨c1, c2, c3⟩ := c
    by_cases h1 : y (0, (c1, c2, c3)) ≠ 0
    · exact ⟨_, h1, fun j => Or.inl rfl⟩
    by_cases h2 : y (1, (c1, c2, c3)) ≠ 0
    · exact ⟨_, h2, fun j => Or.inl rfl⟩
    by_cases h3 : y (0, (c1 - 1, c2, c3)) ≠ 0
    · refine ⟨_, h3, fun j => ?_⟩
      rcases fin3_cases j with rfl | rfl | rfl
      · right; simp [site3]
      · left; rfl
      · left; rfl
    by_cases h4 : y (1, (c1, c2 - 1, c3)) ≠ 0
    · refine ⟨_, h4, fun j => ?_⟩
      rcases fin3_cases j with rfl | rfl | rfl
      · left; rfl
      · right; simp [site3]
      · left; rfl
    by_cases h5 : y (2, (c1, c2, c3)) ≠ 0
    · exact ⟨_, h5, fun j => Or.inl rfl⟩
    by_cases h6 : y (2, (c1, c2, c3 - 1)) ≠ 0
    · refine ⟨_, h6, fun j => ?_⟩
      rcases fin3_cases j with rfl | rfl | rfl
      · left; rfl
      · left; rfl
      · right; simp [site3]
    push Not at h1 h2 h3 h4 h5 h6
    exact absurd (by simp [mm, h1, h2, h3, h4, h5, h6]) h
  · exact absurd rfl h

/-- An operator near a cube with lowest corner `a`. -/
def Near3 (Lt : ℕ) (a : LatticeSite L 3) (y : E3 L → F2) : Prop :=
  ∀ e, y e ≠ 0 → ∀ j, ∃ n ≤ Lt, site3 e.2 j = a j + (n : ℕ)

omit [NeZero L] in
theorem defect_near3 {Lt : ℕ} (hL : Lt + 1 < L) {a : LatticeSite L 3} {y : E3 L → F2}
    (hy : Near3 Lt a y) {c : V3 L} (hc : H3 T y c ≠ 0) (j : Fin 3) :
    (site3 c j - a j).val ≤ Lt + 1 := by
  obtain ⟨-, i, hi, hrel⟩ := H3_ne T hc
  obtain ⟨n, hn, e⟩ := hy i hi j
  rcases hrel j with h | h
  · rw [val_eq_of_eq_add (n := n) (by rw [← h, e]) (by omega)]; omega
  · rw [val_eq_of_eq_add (n := n + 1) (by rw [← h, e]; push_cast; ring) (by omega)]; omega

/-- **The harmless faults**: no detector fires and the net data error is a product of faces. -/
def S3 : Submodule F2 (E3 L → F2) :=
  LinearMap.ker (H3 T) ⊓ (LinearMap.range Toric.face).comap (proj T)

omit [NeZero L] in
theorem mem_S3 {y : E3 L → F2} : y ∈ S3 T ↔ H3 T y = 0 ∧ proj T y ∈ LinearMap.range Toric.face :=
  Iff.rfl

/-- The net data error of faults near a small cube is a sum of faces, if no detector fires. -/
theorem proj_mem {Lt : ℕ} (hL1 : Lt + 1 < L) (hT : T + 1 < L) {a : LatticeSite L 3}
    {y : E3 L → F2} (h0 : H3 T y = 0)
    (hcol : ∀ k : ℕ, ∀ j, y (0, (a 0 - 1, j, (k : ZMod L))) = 0)
    (hrow : ∀ k : ℕ, ∀ x, y (1, (x, a 1 - 1, (k : ZMod L))) = 0) :
    proj T y ∈ LinearMap.range Toric.face := by
  refine mem_range_face (by omega) (funext fun v => ?_) (a 0 - 1) (fun j => ?_) (a 1 - 1)
    (fun x => ?_)
  · rw [H_proj T hT]
    simp [h0]
  · rw [proj_apply]
    exact sum_eq_zero fun k _ => hcol k j
  · rw [proj_apply]
    exact sum_eq_zero fun k _ => hrow k x

/-- **Condition (1)** in space-time. -/
theorem tqo_one3 {Lt : ℕ} (hL1 : Lt + 1 < L) (hT : T + 1 < L) {a : LatticeSite L 3}
    {y : E3 L → F2} (hy : Near3 Lt a y) (h0 : H3 T y = 0) : y ∈ S3 T := by
  refine ⟨h0, proj_mem T hL1 hT (a := a) h0 (fun k j => ?_) (fun k x => ?_)⟩
  · by_contra h
    exact not_near_left hL1 (hy _ h 0) rfl
  · by_contra h
    exact not_near_left hL1 (hy _ h 1) rfl

end SpaceTime

end RGDecoder
