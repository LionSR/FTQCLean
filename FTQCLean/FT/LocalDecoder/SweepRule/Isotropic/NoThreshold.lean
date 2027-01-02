/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.BalancedNoThreshold
import FTQCLean.FT.LocalDecoder.SweepRule.Isotropic.Seeds

/-!
# The isotropic rule has no threshold for local stochastic noise

E. Dennis, A. Kitaev, A. Landahl and J. Preskill, arXiv:quant-ph/0110143, Section X.B, propose an
isotropic local rule with coins for the four-dimensional toric code and argue for a threshold by a
comparison with a heat bath. `no_threshold`: for every rate `0 < p < 1`, every `ε > 0` and every
window `w` there is a time `T₀`, independent of the size of the lattice, such that for all large
lattices and every `T ≥ T₀` some local stochastic noise of the rate `p`, with correct syndromes, has
destroyed the memory after `T` steps with probability at least `1 - ε`.

*Hypothesis on the schedule.* The classes of faces are fixed in advance, faces of one class have no
common edge, and every face occurs in every window of `w` steps. The source leaves the schedule
open. `exists_schedule` in `Schedule.lean`: such schedules exist for `w = 21` and every `L`.

`SweepRule.Dim.threshold_toomRule` is a threshold theorem for Toom's rule in the same code and every
local stochastic noise. So the anisotropy of Toom's rule matters. The two models differ in the order
of noise and correction in a round, and in the final decoder: there it is `L` more rounds without
noise, here it is decoding with minimum weight.

*Not proved here.* Nothing is said about independent noise, or about other final decoders. The
constants are very bad. That a symmetric two-state rule is unstable for biased noise is no surprise:
see P. Gács, arXiv:2306.13226, Section 3, for the heat bath with a field. The rule in the plane has
coins, so the theorem of Toom for deterministic rules does not apply to it.
-/

open Finset

namespace SweepRule.Isotropic

-- `SweepRule` has the same names for the three-dimensional lattice
export SweepRule.Dim (Cell Vertex Loc e boundary IsChain boundary_add IsChain.boundary)

variable {L T : ℕ}

/-! ### The process as a list of updates -/

/-- The edges of a face. -/
def edges {d : ℕ} (c : Cell d L) : Finset (Cell d L) :=
  c.2.biUnion fun i => {(c.1, c.2.erase i), (c.1 + e i, c.2.erase i)}

/-- Neighbours in the plane have a common edge. -/
theorem not_disjoint_of_adj {x y : Site L} (h : Adj x y) :
    ¬ Disjoint (edges (face x)) (edges (face y)) := by
  have e1 : ({0, 1} : Finset (Fin 4)).erase 0 = {1} := by decide
  have e2 : ({0, 1} : Finset (Fin 4)).erase 1 = {0} := by decide
  have m : ∀ z : Site L, edges (face z) = {((face z).1, {1}), ((face (z.1 + 1, z.2)).1, {1}),
      ((face z).1, {0}), ((face (z.1, z.2 + 1)).1, {0})} := fun z => by
    have p0 : (face z).1 + e 0 = (face (z.1 + 1, z.2)).1 := by
      funext k; fin_cases k <;> simp [face, e]
    have p1 : (face z).1 + e 1 = (face (z.1, z.2 + 1)).1 := by
      funext k; fin_cases k <;> simp [face, e]
    rw [edges, show (face z).2 = {0, 1} from rfl, biUnion_insert, singleton_biUnion, e1, e2, p0, p1,
      insert_union, singleton_union]
  rw [m, m, not_disjoint_iff]
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨((face (x.1 + 1, x.2)).1, {1}), by simp, by simp⟩
  · exact ⟨((face x).1, {1}), by simp, by simp⟩
  · exact ⟨((face (x.1, x.2 + 1)).1, {0}), by simp, by simp⟩
  · exact ⟨((face x).1, {0}), by simp, by simp⟩

/-- The position in the plane. -/
def pos (l : Loc T 4 L) : Site L := (l.2.1 0, l.2.1 1)

variable [NeZero L]

/-- The locations of the first `t` steps in the plane. -/
noncomputable def upds (F : ℕ → Finset (Cell 4 L)) (T : ℕ) : ℕ → List (Loc T 4 L)
  | 0 => []
  | t + 1 => upds F T t ++
      if h : t < T then (cls F t).toList.map fun x => (⟨t, h⟩, face x) else []

theorem lt_of_mem_upds {F : ℕ → Finset (Cell 4 L)} {t : ℕ} {l : Loc T 4 L} (h : l ∈ upds F T t) :
    l.1.val < t := by
  induction t with
  | zero => simp [upds] at h
  | succ t ih =>
    rcases List.mem_append.1 h with h | h
    · exact (ih h).trans (Nat.lt_succ_self t)
    · split_ifs at h
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
        exact Nat.lt_succ_self t
      · simp at h

theorem nodup_upds (F : ℕ → Finset (Cell 4 L)) (t : ℕ) : (upds F T t).Nodup := by
  induction t with
  | zero => exact List.nodup_nil
  | succ t ih =>
    refine List.nodup_append.2 ⟨ih, ?_, fun a ha b hb hab => ?_⟩
    · split_ifs
      · exact (nodup_toList _).map fun x y h => face_injective (congrArg Prod.snd h)
      · exact List.nodup_nil
    · split_ifs at hb
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
        exact absurd (lt_of_mem_upds ha) (by rw [hab]; exact lt_irrefl t)
      · simp at hb

theorem map_pos_upds (F : ℕ → Finset (Cell 4 L)) {t : ℕ} (ht : t ≤ T) :
    (upds F T t).map pos = sched (cls F) 0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [upds, List.map_append, ih (by omega), sched_add, dite_eq_left (by omega), List.map_map,
      zero_add]
    congr 1
    simp only [sched, List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.map_id _

theorem run_eq_fold {F : ℕ → Finset (Cell 4 L)}
    (hF : ∀ t, ∀ x ∈ cls F t, ∀ y ∈ cls F t, ¬ Adj x y) (Γ H : Finset (Loc T 4 L)) {t : ℕ}
    (ht : t ≤ T) : run F Γ H t = fold pos Γ H (upds F T t) ∅ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : t < T := ht
    rw [run, step_eq_foldl (hF t), ih h.le, upds, fold, fold, List.foldl_append, dite_eq_left h,
      List.foldl_map]
    have : ∀ (Φ : Finset (Loc T 4 L)) x, At Φ t (face x) = ((⟨t, h⟩, face x) ∈ Φ) :=
      fun Φ x => propext ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩
    simp only [this]
    rfl

/-! ### The mean number of faces without an error -/

section Ev

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem iidExpect_sum {κ : Type*} (s : Finset κ) (p : ℝ) (f : κ → Finset ι → ℝ) :
    iidExpect p (fun Φ => ∑ v ∈ s, f v Φ) = ∑ v ∈ s, iidExpect p (f v) := by
  simp only [iidExpect, mul_sum]
  exact sum_comm

theorem iidExpect_lin (p a b : ℝ) (f : Finset ι → ℝ) :
    iidExpect p (fun Φ => a + b * f Φ) = a + b * iidExpect p f := by
  have h := iidExpect_const (ι := ι) p a
  simp only [iidExpect, mul_add, sum_add_distrib, mul_sum] at h ⊢
  rw [h]
  exact congrArg _ (sum_congr rfl fun _ _ => by ring)

end Ev

/-- Every face is in `R ^ 2` boxes. -/
theorem sum_card_box {R : ℕ} (hR : R ≤ L) (A : Finset (Site L)) :
    ∑ v, (#(A ∩ box R v) : ℝ) = R ^ 2 * #A := by
  classical
  have h : ∀ v, (#(A ∩ box R v) : ℝ) = ∑ i ∈ range R ×ˢ range R,
      if v + ((i.1 : ZMod L), (i.2 : ZMod L)) ∈ A then 1 else 0 := fun v => by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum, box,
      sum_image (box_injOn hR v)]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp only [h]
  rw [sum_comm]
  have h2 : ∀ a : Site L, ∑ v, (if v + a ∈ A then (1 : ℝ) else 0) = #A := fun a => by
    have := Equiv.sum_comp (Equiv.addRight a) fun v => if v ∈ A then (1 : ℝ) else 0
    refine (sum_congr rfl fun v _ => ?_).trans (this.trans (by simp))
    exact if_congr Iff.rfl rfl rfl
  rw [sum_congr rfl fun i _ => h2 _, sum_const, card_product, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The mean number of faces of the plane without an error** is a small part of the plane. -/
theorem mean_missing_le {p l δ : ℝ} {R w K r : ℕ} (hL : 2 ≤ L) (hR : R < L) (hR0 : 0 < R)
    (hp : 0 < p) (hp1 : p < 1) (h0 : 0 < l) (h1 : l ≤ 1) (hl : (1 + p) * l ^ 2 ≤ p)
    (hd : 2 * l + 4 * Real.log l⁻¹ / R ≤ δ * Real.log ((1 + p) / (1 - p)))
    (hK : (1 - p ^ (w * R ^ 2)) ^ K ≤ δ) (hT : T = w * K + r) {F : ℕ → Finset (Cell 4 L)}
    (hF : ∀ t, ∀ x ∈ cls F t, ∀ y ∈ cls F t, ¬ Adj x y)
    (hc : ∀ s x, ∃ t, s ≤ t ∧ t < s + w ∧ x ∈ cls F t) :
    iidExpect (1 / 2) (fun Γ : Finset (Loc T 4 L) => iidExpect p fun H
        => (L ^ 2 - #(run F Γ H T) : ℝ)) ≤
      2 * δ * L ^ 2 := by
  have hq : 0 < 1 - p := by linarith
  set u := (1 + p) / (1 - p) with hu
  have hu1 : 1 < u := (one_lt_div hq).2 (by linarith)
  have hRr : (0 : ℝ) < R := Nat.cast_pos.2 hR0
  -- one box
  have hbox : ∀ v : Site L, (1 - 2 * δ) * R ^ 2 ≤ iidExpect (1 / 2) fun Γ : Finset (Loc T 4 L) =>
      iidExpect p fun H => (#(run F Γ H T ∩ box R v) : ℝ) := by
    intro v
    have h2 := le_op_windows hL hp hp1 h0 h1 hl hu (B := box R v) (fun s x _ => hc s x) K r 0 ∅
    have h3 := iidExpect_foldl (pos := pos) p (fun A => (#(A ∩ box R v) : ℝ)) (upds F T T)
      (nodup_upds F T) ∅
    rw [map_pos_upds F le_rfl] at h3
    rw [← hT, ← h3] at h2
    simp only [run_eq_fold hF _ _ le_rfl]
    refine le_trans ?_ h2
    have h4 := density hu1 h0 h1 (box_escape hR v)
    set Z := ∑ A ∈ (box R v).powerset, wt u l A
    set M := ∑ A ∈ (box R v).powerset, wt u l A * (#A : ℝ) with hM
    have hZ : 0 < Z := sum_pos (fun A _ => wt_pos (one_pos.trans hu1) h0 A)
      ⟨_, mem_powerset_self _⟩
    have hM0 : 0 ≤ M := sum_nonneg fun A _ =>
      mul_nonneg (wt_pos (one_pos.trans hu1) h0 A).le (Nat.cast_nonneg _)
    have h5 : ∑ A ∈ (box R v).powerset, wt u l A * (#(box R v) - #A : ℝ) = R ^ 2 * Z - M := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, card_box hR.le v, Z, M]
      push_cast
      ring
    rw [h5, card_box hR.le v] at h4
    have hlog : 0 ≤ Real.log l⁻¹ := Real.log_nonneg ((one_le_inv₀ h0).2 h1)
    have hcut : (cut (box R v) : ℝ) ≤ 4 * R := by exact_mod_cast cut_box_le R v
    have h6 : 2 * ((R ^ 2 : ℕ) : ℝ) * l + cut (box R v) * Real.log l⁻¹ ≤
        R ^ 2 * (δ * Real.log u) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sq_nonneg (R : ℝ)))
      have : (R : ℝ) ^ 2 * (2 * l + 4 * Real.log l⁻¹ / R) =
          2 * R ^ 2 * l + 4 * R * Real.log l⁻¹ := by field_simp
      rw [this]
      push_cast
      linarith [mul_le_mul_of_nonneg_right hcut hlog]
    have h7 : R ^ 2 * Z - M ≤ R ^ 2 * δ * Z := by
      refine le_of_mul_le_mul_left ?_ (Real.log_pos hu1)
      linarith [mul_le_mul_of_nonneg_right h6 hZ.le]
    have h8 : (1 - δ) * R ^ 2 ≤ M / Z := by
      rw [le_div_iff₀ hZ]
      linarith
    have h9 : M / Z ≤ R ^ 2 := by
      rw [div_le_iff₀ hZ, hM, mul_sum]
      refine sum_le_sum fun A hA => ?_
      have : (#A : ℝ) ≤ R ^ 2 := by
        exact_mod_cast (card_le_card (mem_powerset.1 hA)).trans_eq (card_box hR.le v)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right this (wt_pos (one_pos.trans hu1) h0 A).le
    rw [card_box hR.le v]
    have h10 := mul_le_mul_of_nonneg_right hK (div_nonneg hM0 hZ.le)
    have h11 : 0 ≤ δ := le_trans (pow_nonneg (sub_nonneg.2 (pow_le_one₀ hp.le hp1.le)) K) hK
    nlinarith [mul_le_mul_of_nonneg_left h9 h11]
  -- all boxes
  have h2 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Site L))) => hbox v
  rw [← iidExpect_sum] at h2
  simp only [← iidExpect_sum, sum_card_box hR.le, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_prod, ZMod.card] at h2
  have e1 : ∀ (q : ℝ) (f : Finset (Loc T 4 L) → ℝ), iidExpect q (fun Φ => (R : ℝ) ^ 2 * f Φ) =
      R ^ 2 * iidExpect q f := fun q f => by simpa using iidExpect_lin q 0 (R ^ 2) f
  have e2 : ∀ (q : ℝ) (f : Finset (Loc T 4 L) → ℝ), iidExpect q (fun Φ => (L : ℝ) ^ 2 - f Φ) =
      L ^ 2 - iidExpect q f := fun q f => by
    simpa [sub_eq_add_neg] using iidExpect_lin q (L ^ 2) (-1) f
  simp only [e1] at h2
  simp only [e2]
  push_cast at h2
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hR2
  linarith

/-! ### Decoding with minimum weight -/

/-- The parity of the faces with the directions of the plane over the position `x`. -/
def over (C : Cell 4 L → F2) (x : Site L) : F2 := ∑ z, ∑ w, C (![x.1, x.2, z, w], {0, 1})

open Classical in
/-- The number of faces of a chain. -/
noncomputable def weight (E : Cell 4 L → F2) : ℕ := #{c | E c ≠ 0}

/-- `weight` is the Hamming weight `hammingNorm`. -/
theorem weight_eq_hammingNorm (E : Cell 4 L → F2) : weight E = hammingNorm E := by
  unfold weight hammingNorm
  congr 1

/-- `C` has the syndrome of `E`, and no set of faces with this syndrome is smaller. -/
def IsMinCorrection (E C : Cell 4 L → F2) : Prop :=
  (IsChain 2 C ∧ boundary C = boundary E) ∧
    ∀ C', IsChain 2 C' ∧ boundary C' = boundary E → weight C ≤ weight C'

/-- **Decoding with minimum weight fails**: more than half as many faces as in a plane have errors,
and for every correction `C` of minimum weight (there is one) `E + C` is a **logical error**:

* it has no syndrome, and it is not a stabilizer, that is, not a boundary of 3-cells;
* it is in a class that contains the plane an odd number of times: for *every* position `x` of the
  plane it has an odd number of faces with the directions of the plane over `x`. So it anticommutes
  with the logical operator on the dual sheet at `x`, which consists of these `L ^ 2` faces. The
  classes for the other five pairs of directions are not determined here. -/
def Fails (E : Cell 4 L → F2) : Prop :=
  L ^ 2 < 2 * weight E ∧ (∃ C, IsMinCorrection E C) ∧ ∀ C, IsMinCorrection E C →
    boundary (E + C) = 0 ∧ (¬ ∃ D, IsChain 3 D ∧ boundary D = E + C) ∧ ∀ x, over (E + C) x = 1

theorem over_boundary (D : Cell 4 L → F2) (x : Site L) : over (boundary D) x = 0 := by
  have hc : ({0, 1}ᶜ : Finset (Fin 4)) = {2, 3} := by decide
  have m2 : ∀ z w : ZMod L, (![x.1, x.2, z, w] : Vertex 4 L) - e 2 = ![x.1, x.2, z - 1, w] :=
    fun z w => by funext k; fin_cases k <;> simp [e]
  have m3 : ∀ z w : ZMod L, (![x.1, x.2, z, w] : Vertex 4 L) - e 3 = ![x.1, x.2, z, w - 1] :=
    fun z w => by funext k; fin_cases k <;> simp [e]
  simp only [over, boundary, hc, sum_pair (by decide : (2 : Fin 4) ≠ 3), m2, m3, sum_add_distrib]
  have h' : ∑ z, ∑ w, D (![x.1, x.2, z - 1, w], insert 2 {0, 1}) =
      ∑ z, ∑ w, D (![x.1, x.2, z, w], insert 2 {0, 1}) :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun z =>
      ∑ w, D (![x.1, x.2, z, w], insert 2 {0, 1})
  have h : ∀ z, ∑ w, D (![x.1, x.2, z, w - 1], insert 3 {0, 1}) =
      ∑ w, D (![x.1, x.2, z, w], insert 3 {0, 1}) := fun z =>
    Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun w => D (![x.1, x.2, z, w], insert 3 {0, 1})
  simp only [h, h', F2.add_self, add_zero]

/-- For a cycle the parity is the same at all positions. -/
theorem over_const {C : Cell 4 L → F2} (hC : boundary C = 0) (x y : Site L) :
    over C x = over C y := by
  have c1 : ({1}ᶜ : Finset (Fin 4)) = {0, 2, 3} := by decide
  have c0 : ({0}ᶜ : Finset (Fin 4)) = {1, 2, 3} := by decide
  have h10 : (insert 1 {0} : Finset (Fin 4)) = {0, 1} := by decide
  have m : ∀ (a b z w : ZMod L), (![a, b, z, w] : Vertex 4 L) - e 0 = ![a - 1, b, z, w] ∧
      (![a, b, z, w] : Vertex 4 L) - e 1 = ![a, b - 1, z, w] ∧
      (![a, b, z, w] : Vertex 4 L) - e 2 = ![a, b, z - 1, w] ∧
      (![a, b, z, w] : Vertex 4 L) - e 3 = ![a, b, z, w - 1] := fun a b z w => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> simp [e]
  -- the sum over all positions does not see a shift
  have s2 : ∀ (a b : ZMod L) S, ∑ z, ∑ w, C (![a, b, z - 1, w], S) =
      ∑ z, ∑ w, C (![a, b, z, w], S) := fun a b S =>
    Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun z => ∑ w, C (![a, b, z, w], S)
  have s3 : ∀ (a b : ZMod L) S, ∑ z, ∑ w, C (![a, b, z, w - 1], S) =
      ∑ z, ∑ w, C (![a, b, z, w], S) := fun a b S => sum_congr rfl fun z _ =>
    Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun w => C (![a, b, z, w], S)
  have k0 : ∀ a b, over C (a, b) = over C (a - 1, b) := fun a b => by
    have h : ∑ z, ∑ w, boundary C (![a, b, z, w], {1}) = 0 := by simp [hC]
    simp only [boundary, c1, sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      sum_pair (by decide : (2 : Fin 4) ≠ 3), m, sum_add_distrib, s2, s3, F2.add_self,
      add_zero] at h
    exact CharTwo.add_eq_zero.1 h
  have k1 : ∀ a b, over C (a, b) = over C (a, b - 1) := fun a b => by
    have h : ∑ z, ∑ w, boundary C (![a, b, z, w], {0}) = 0 := by simp [hC]
    simp only [boundary, c0, sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      sum_pair (by decide : (2 : Fin 4) ≠ 3), m, sum_add_distrib, s2, s3, F2.add_self,
      add_zero, h10] at h
    exact CharTwo.add_eq_zero.1 h
  have key : ∀ x : Site L, over C x = over C (0, 0) := by
    have n0 : ∀ (n : ℕ) b, over C ((n : ZMod L), b) = over C (0, b) := fun n b => by
      induction n with
      | zero => simp
      | succ n ih => rw [k0, Nat.cast_succ, add_sub_cancel_right, ih]
    have n1 : ∀ (n : ℕ) a, over C (a, (n : ZMod L)) = over C (a, 0) := fun n a => by
      induction n with
      | zero => simp
      | succ n ih => rw [k1, Nat.cast_succ, add_sub_cancel_right, ih]
    rintro ⟨a, b⟩
    rw [← ZMod.natCast_zmod_val a, n0, ← ZMod.natCast_zmod_val b, n1]
  rw [key, key y]

theorem weight_chain (A : Finset (Site L)) : weight (chain A) = #A := by
  classical
  rw [weight, ← card_image_of_injective A face_injective]
  congr 1
  refine Finset.ext fun c => ?_
  simp [chain]

omit [NeZero L] in
theorem isChain_chain (A : Finset (Site L)) : IsChain 2 (chain A) := fun c hc => by
  by_contra h
  exact hc (chain_of_dirs A fun h' => h (by rw [h']; rfl))

theorem boundary_univ : boundary (chain (univ : Finset (Site L))) = 0 := by
  have h : ∀ (v : Vertex 4 L) (j : Fin 4), (j = 0 ∨ j = 1) →
      chain univ (v, {0, 1}) + chain univ (v - e j, {0, 1}) = 0 := fun v j hj => by
    have h1 : ∀ v : Vertex 4 L, chain univ (v, {0, 1}) = if v 2 = 0 ∧ v 3 = 0 then 1 else 0 := by
      intro v
      refine if_congr ⟨fun ⟨x, _, hx⟩ => ?_, fun h => ⟨(v 0, v 1), mem_univ _, ?_⟩⟩ rfl rfl
      · obtain rfl : (face x).1 = v := congrArg Prod.fst hx
        exact ⟨rfl, rfl⟩
      · exact Prod.ext (funext fun k => by
          fin_cases k
          exacts [rfl, rfl, h.1.symm, h.2.symm]) rfl
    rw [h1, h1]
    rcases hj with rfl | rfl <;> simp [e, F2.add_self]
  funext ⟨v, S⟩
  by_cases hS : ∃ i, S = {i}
  · obtain ⟨i, rfl⟩ := hS
    obtain ⟨h0, h1, h2, h3⟩ := boundary_chain univ v
    fin_cases i
    exacts [h0.trans (h v 1 (.inr rfl)), h1.trans (h v 0 (.inl rfl)), h2, h3]
  · by_contra h1
    exact hS (card_eq_one.1 ((isChain_chain univ).boundary _ h1))

/-- **More than half of a plane cannot be corrected with minimum weight.** -/
theorem fails_chain {A : Finset (Site L)} (hA : L ^ 2 < 2 * #A) : Fails (chain A) := by
  classical
  refine ⟨by rwa [weight_chain], ?_, fun C hC => ?_⟩
  · obtain ⟨C, hC, h⟩ := exists_min_image
      (univ.filter fun C : Cell 4 L → F2 => IsChain 2 C ∧ boundary C = boundary (chain A)) weight
      ⟨chain A, mem_filter.2 ⟨mem_univ _, isChain_chain A, rfl⟩⟩
    exact ⟨C, (mem_filter.1 hC).2, fun C' h' => h C' (mem_filter.2 ⟨mem_univ _, h'⟩)⟩
  · have hcyc : boundary (chain A + C) = 0 := by
      rw [boundary_add, hC.1.2]
      funext c
      exact F2.add_self _
    have hcard : #A + #Aᶜ = L ^ 2 := by
      rw [card_add_card_compl, Fintype.card_prod, ZMod.card, sq]
    -- the complement in the plane has the same syndrome
    have h1 : chain A + chain Aᶜ = chain univ := by
      funext c
      by_cases hc : ∃ x, face x = c
      · obtain ⟨x, rfl⟩ := hc
        rw [Pi.add_apply, chain_face, chain_face, chain_face]
        by_cases hx : x ∈ A <;> simp [hx]
      · have h0 : ∀ A, chain A c = 0 := fun A => ite_eq_right fun ⟨x, _, h⟩ => hc ⟨x, h⟩
        rw [Pi.add_apply, h0, h0, h0, add_zero]
    have h2 : boundary (chain Aᶜ) = boundary (chain A) := by
      have h3 := boundary_add (chain A) (chain Aᶜ)
      rw [h1, boundary_univ] at h3
      funext c
      exact (CharTwo.add_eq_zero.1 (congrFun h3 c).symm).symm
    have hw := hC.2 _ ⟨isChain_chain _, h2⟩
    rw [weight_chain] at hw
    -- a position with an error and without a face of the correction
    let S : Finset (Site L) := ({c | C c ≠ 0} : Finset (Cell 4 L)).image fun c => (c.1 0, c.1 1)
    have hS : #S ≤ weight C := card_image_le
    obtain ⟨x, -, hx⟩ : ∃ x ∈ A, x ∈ A ∧ x ∉ S := by
      by_contra h
      push Not at h
      have : #A ≤ #S := card_le_card fun x hx => h x hx hx
      omega
    have hC0 : ∀ z w, C (![x.1, x.2, z, w], {0, 1}) = 0 := fun z w => by
      by_contra h
      exact hx.2 (mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    have h4 : over (chain A + C) x = 1 := by
      simp only [over, Pi.add_apply, hC0, add_zero]
      rw [sum_eq_single 0, sum_eq_single 0]
      · exact (chain_face A x).trans (ite_eq_left hx.1)
      · exact fun w _ hw => chain_of_pos A fun h => hw h.2
      · exact fun h => absurd (mem_univ _) h
      · exact fun z _ hz => sum_eq_zero fun w _ => chain_of_pos A fun h => hz h.1
      · exact fun h => absurd (mem_univ _) h
    refine ⟨hcyc, fun ⟨D, _, hD⟩ => ?_, fun y => (over_const hcyc y x).trans h4⟩
    rw [← hD, over_boundary] at h4
    exact absurd h4 (by decide)

/-! ### The theorem -/

open Classical in
/-- **The isotropic rule of Dennis, Kitaev, Landahl and Preskill has no threshold for local
stochastic noise.** For all `0 < p < 1`, `ε > 0` and `w` there are `L₀` and `T₀` such that for
every `L ≥ L₀` and every `T ≥ T₀` there is a noise with the following property.

* *Code and rule:* the toric code on `(ℤ/L)^4`, qubits on the faces. In the step `t` the rule is
  applied to the faces of `F t`, no two of which have a common edge: flip for 3 or 4 marked edges,
  flip with probability 1/2 for 2, do not flip otherwise. The syndrome is always correct. The coins
  are the fair and independent set `Γ`.
* *Schedule:* any sequence `F`, fixed in advance, in which every face occurs in every window of `w`
  steps. This is an assumption of the theorem; the source leaves the schedule open.
  The window `w` does not depend on `L`; `exists_schedule` gives such an `F` for `w = 21`.
* *Noise:* for all values of the coins the faults have a distribution `P Γ` that is local stochastic
  with the rate `p`: `P(S ⊆ Φ) ≤ p ^ #S`. A fault flips a qubit after a step. **`P` depends on the
  schedule `F`**, on `L`, `T`, `p` and on the coins: the adversary sees the fixed schedule and the
  errors, as local stochastic noise allows. It is given by `used`: independent hits, of which only
  those are used that create an error in a fixed plane.
* *Conclusion:* after `T` steps, with probability at least `1 - ε`, every correction of minimum
  weight gives a logical error, in the sense of `Fails`: it contains the plane an odd number of
  times, up to stabilizers and the other classes.

`L₀` and `T₀` do not depend on `L`, so the memory time does not grow with the lattice.

*Source of the rule:* arXiv:quant-ph/0110143, Section X.B. The proof on paper is in
`docs/research/surface-memory/dklp_no_threshold.md`. -/
theorem no_threshold {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (w : ℕ) :
    ∃ L₀ T₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ F : ℕ → Finset (Cell 4 L),
      (∀ t, ∀ c ∈ F t, ∀ c' ∈ F t, c ≠ c' → Disjoint (edges c) (edges c')) →
      (∀ s c, #c.2 = 2 → ∃ t, s ≤ t ∧ t < s + w ∧ c ∈ F t) → ∀ T ≥ T₀,
      ∃ P : Finset (Loc T 4 L) → Finset (Loc T 4 L) → ℝ,
        (∀ Γ, IsLocalStochastic (P Γ) fun _ => p) ∧
        ∑ Γ, faultWeight (fun _ => 1 / 2) Γ *
          ∑ Φ with ¬ Fails (errors F Γ Φ T), P Γ Φ ≤ ε := by
  have hq : 0 < 1 - p := by linarith
  have hlog : 0 < Real.log ((1 + p) / (1 - p)) :=
    Real.log_pos ((one_lt_div hq).2 (by linarith))
  set a := Real.log ((1 + p) / (1 - p))
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set l := min (p / 2) (δ * a / 4) with hl
  have h0 : 0 < l := lt_min (by linarith) (by positivity)
  have hlp : l ≤ p / 2 := min_le_left _ _
  have hld : l ≤ δ * a / 4 := min_le_right _ _
  obtain ⟨R, hR⟩ := exists_nat_gt (8 * Real.log l⁻¹ / (δ * a))
  have hlog' : 0 ≤ Real.log l⁻¹ := Real.log_nonneg ((one_le_inv₀ h0).2 (by linarith))
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ0
    (sub_lt_self 1 (pow_pos hp (w * R ^ 2)) : 1 - p ^ (w * R ^ 2) < 1)
  refine ⟨R + 2, w * K, fun L _ hL F hF hc T hT => ?_⟩
  refine ⟨fun Γ Φ => ∑ H with used F Γ H = Φ, faultWeight (fun _ => p) H, fun Γ =>
    Balanced.isLocalStochastic_of_subset
      (isLocalStochastic_faultWeight (fun _ => hp.le) fun _ => hp1.le) (used_subset F Γ), ?_⟩
  have hL2 : 2 ≤ L := by omega
  have hLr : (0 : ℝ) < L ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hmem : ∀ t (x : Site L), x ∈ cls F t ↔ face x ∈ F t := fun t x => by simp [cls]
  have hmean := mean_missing_le (T := T) (R := R) (w := w) (K := K)
    (r := T - w * K) hL2 (by omega : R < L) (by exact_mod_cast hR0) hp
    hp1 h0 (by linarith) (by nlinarith) (δ := δ) (by
      rw [div_lt_iff₀ (by positivity)] at hR
      have : 4 * Real.log l⁻¹ / R ≤ δ * a / 2 := by
        rw [div_le_iff₀ hR0]
        linarith
      linarith) hK.le (by omega) (F := F)
    (fun t x hx y hy hxy => not_disjoint_of_adj hxy (hF t _ ((hmem t x).1 hx) _ ((hmem t y).1 hy)
      fun h => not_adj_self hL2 x (by
        obtain rfl := face_injective h
        exact hxy)))
    (fun s x => by
      obtain ⟨t, h1, h2, h3⟩ := hc s (face x) rfl
      exact ⟨t, h1, h2, (hmem t x).2 h3⟩)
  -- Markov's inequality
  have hbad : ∀ Γ : Finset (Loc T 4 L), ∑ Φ with ¬ Fails (errors F Γ Φ T),
      ∑ H with used F Γ H = Φ, faultWeight (fun _ => p) H ≤
        2 / L ^ 2 * iidExpect p fun H => (L ^ 2 - #(run F Γ H T) : ℝ) := by
    intro Γ
    have h1 := Balanced.sum_fiberwise_filter (faultWeight fun _ : Loc T 4 L => p) (used F Γ)
      fun Φ => ¬ Fails (errors F Γ Φ T)
    have h2 : ∑ Φ with ¬ Fails (errors F Γ Φ T), ∑ H with used F Γ H = Φ,
        faultWeight (fun _ => p) H =
          ∑ H with ¬ Fails (errors F Γ (used F Γ H) T), faultWeight (fun _ => p) H := by
      convert h1
    refine h2.trans_le ?_
    rw [iidExpect, mul_sum, sum_filter]
    refine sum_le_sum fun H _ => ?_
    have hw := faultWeight_nonneg (fun _ => hp.le) (fun _ => hp1.le) H
    have hcard : (#(run F Γ H T) : ℝ) ≤ L ^ 2 := by
      have := card_le_univ (run F Γ H T)
      rw [Fintype.card_prod, ZMod.card, ← sq] at this
      exact_mod_cast this
    split_ifs with h
    · have := sub_nonneg.2 hcard
      exact mul_nonneg (by positivity) (mul_nonneg hw this)
    · rw [errors_used hL2] at h
      have h2 : (2 * #(run F Γ H T) : ℝ) ≤ L ^ 2 := by
        exact_mod_cast not_lt.1 fun h3 => h (fails_chain h3)
      have h3 : 1 ≤ 2 / (L : ℝ) ^ 2 * (L ^ 2 - #(run F Γ H T)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hLr]
        linarith
      nlinarith
  calc _ ≤ iidExpect (1 / 2) fun Γ => 2 / (L : ℝ) ^ 2 *
          iidExpect p fun H => (L ^ 2 - #(run F Γ H T) : ℝ) :=
        sum_le_sum fun Γ _ => mul_le_mul_of_nonneg_left (hbad Γ)
          (faultWeight_nonneg (fun _ => by norm_num) (fun _ => by norm_num) Γ)
    _ = 2 / (L : ℝ) ^ 2 * iidExpect (1 / 2) fun Γ =>
          iidExpect p fun H => (L ^ 2 - #(run F Γ H T) : ℝ) := by
        simpa using iidExpect_lin (1 / 2) 0 (2 / (L : ℝ) ^ 2) fun Γ : Finset (Loc T 4 L) =>
          iidExpect p fun H => (L ^ 2 - #(run F Γ H T) : ℝ)
    _ ≤ 2 / (L : ℝ) ^ 2 * (2 * δ * L ^ 2) := mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = ε := by
        rw [hδ]
        field_simp
        ring

end SweepRule.Isotropic
