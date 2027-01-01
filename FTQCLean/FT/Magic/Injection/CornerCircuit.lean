/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Threshold
import FTQCLean.FT.Magic.Injection.LocalDistance

/-!
# Corner injection into the surface code: the decoding problem and its failure probability

A raw magic state on the corner qubit `h 0 0` is turned into a logical state of the surface code of
distance `d = m + 1` by a single run of Fowler's circuit (`1206.0800v2`, Fig. 2), as in the scheme
of Li, arXiv:1410.7808, with the magic state in a corner. The other data qubits are prepared in
`|0⟩` on one side of the diagonal and in `|+⟩` on the other side. Then all checks of the code of
distance `d` are measured for `T + 1` rounds. So the state is injected and grown in both directions
at once.

In the first round only the checks inside a region with a definite state have a deterministic
outcome. In the experiment of the basis `b` these are the checks `(i + 1, Y)` with `i + 1 < Y`
(`InjDet`). In the matching graph the other checks of the first round are boundary vertices
(`openChecks`). They come close to the boundary `X = 0`, on which the logical operator is read, only
near the corner: a path from `(t, 0, Y)` has at least `min (d, (t + Y) / 3)` lines.

**The failure probability** (`injectionFail_le`): for depolarizing noise of rate `p ≤ 1/62720` on
every operation, and both bases `b`, the matching decoder fails with probability at most

  `430 p + 1080 ρ ^ 3 + 6 (T + 2) d ρ ^ d`, with `ρ = √(980 p)`.

The first term is the error of the injection, the second one its corrections of higher order, and
the third one the failure of the code of distance `d`. The first two do not depend on `d` or `T`. As
`1080 ρ ^ 3 = 1080 (980 p) ^ (3/2)`, the bound is linear in `p`, but the first term dominates the
second one only for `p` below about `10 ^ (-10)`: the constants of the count are far from the truth.
No run is rejected.
-/

open Finset Matrix QuantumCircuit

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The positions of the checks of the first round whose outcomes are random. -/
def openChecks (m : ℕ) : Set (ℤ × ℤ × ℤ) := {v | v.1 = 0 ∧ 1 ≤ v.2.1 ∧ v.2.1 ≤ m ∧ v.2.2 ≤ v.2.1}

/-- **The detectors of the injection experiment**: those of the memory experiment, except the
checks `(i + 1, Y)`, `Y ≤ i + 1`, of the first round. -/
abbrev InjDet (m T : ℕ) : Type := {d : Det m T // ¬ (d.1.val = 0 ∧ d.2.2.val ≤ d.2.1.val + 1)}

/-- The detectors and the logical operator of the injection experiment in the basis `b`. -/
noncomputable def injDetectors (b : CheckBasis) (m T : ℕ) :
    DetectorData (circuit b m T).flat (InjDet m T) (Fin 1) where
  det d := (detectors b m T).det d.val
  obs := (detectors b m T).obs

/-- The detector error model of the injection experiment. -/
noncomputable abbrev injProblem (b : CheckBasis) (m T : ℕ) :
    DistProblem (InjDet m T) (Fin 1) (circuit b m T).Mech :=
  dem (circuit b m T).flat (injDetectors b m T) (circuit b m T).faultModel

/-- **The matching graph of the injection experiment**: that of the memory experiment, with the
random checks of the first round as a part of the boundary opposite to `X = 0`. -/
noncomputable def injGraph (b : CheckBasis) (m T : ℕ) :
    MatchingGraph (injProblem b m T) (ℤ × ℤ × ℤ) where
  pos d := detPos d.val
  A := boundaryA
  B := boundaryB m ∪ openChecks m
  lab := (matchingGraph b m T).lab
  H_eq d μ := (matchingGraph b m T).H_eq d.val μ
  L_eq o μ := (matchingGraph b m T).L_eq o μ
  interior μ e he x hx hA hB := by
    obtain ⟨d, hd⟩ := (matchingGraph b m T).interior μ e he x hx hA fun h => hB (Or.inl h)
    refine ⟨⟨d, fun h => hB (Or.inr ?_)⟩, hd⟩
    have := d.2.1.isLt
    rw [← hd]
    simp only [matchingGraph, detPos, openChecks, Set.mem_ofPred_eq]
    omega
  pos_notMem d := by
    have h1 := (matchingGraph b m T).pos_notMem d.val
    have h2 := d.property
    rintro (h | h | h)
    · exact h1 (Or.inl h)
    · exact h1 (Or.inr h)
    · simp only [detPos, openChecks, Set.mem_ofPred_eq] at h
      omega

/-- A matching decoder for the injection experiment, with the costs `-log (lineRate)`. -/
def IsInjectionDecoder (p : ℝ) (dec : Decoder (injProblem b m T)) : Prop :=
  dec.IsMinCost ((injGraph b m T).linkCost (lineRate b m p p))

theorem exists_isInjectionDecoder (p : ℝ) :
    ∃ dec : Decoder (injProblem b m T), IsInjectionDecoder p dec :=
  ⟨_, (injProblem b m T).isMinCost_minCostDecoder _⟩

/-! ### The links near the corner -/

/-- The part of the random checks near the corner. -/
def IsOpenCheck (v : ℤ × ℤ × ℤ) : Prop := v.1 = 0 ∧ 1 ≤ v.2.1 ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1

instance : DecidablePred IsOpenCheck := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The boundary vertices from which a random check can be reached by two lines. -/
def cornerStarts : Finset (ℤ × ℤ × ℤ) :=
  ({0, 1, 2} : Finset ℤ) ×ˢ (({0} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℤ))

/-- The links of the walks with one or two steps in `D` from a vertex of `S` to a random check, with
nonnegative coordinates on the way. -/
def shortLinks (S D : Finset (ℤ × ℤ × ℤ)) : Finset (Sym2 (ℤ × ℤ × ℤ)) :=
  ((S ×ˢ D).filter fun a => IsOpenCheck (a.1 + a.2)).image (fun a => s(a.1, a.1 + a.2)) ∪
    ((S ×ˢ (D ×ˢ D)).filter fun a =>
      (0 ≤ (a.1 + a.2.1).1 ∧ 0 ≤ (a.1 + a.2.1).2.1 ∧ 0 ≤ (a.1 + a.2.1).2.2) ∧
        IsOpenCheck (a.1 + a.2.1 + a.2.2)).biUnion
      fun a => {s(a.1, a.1 + a.2.1), s(a.1 + a.2.1, a.1 + a.2.1 + a.2.2)}

theorem mem_shortLinks_of_one {S D : Finset (ℤ × ℤ × ℤ)} {a x : ℤ × ℤ × ℤ} (ha : a ∈ S)
    (hx : x ∈ D) (h : IsOpenCheck (a + x)) : s(a, a + x) ∈ shortLinks S D := by
  rw [shortLinks, mem_union]
  exact Or.inl (mem_image.2 ⟨(a, x), mem_filter.2 ⟨mem_product.2 ⟨ha, hx⟩, h⟩, rfl⟩)

theorem mem_shortLinks_of_two {S D : Finset (ℤ × ℤ × ℤ)} {a x y : ℤ × ℤ × ℤ} (ha : a ∈ S)
    (hx : x ∈ D) (hy : y ∈ D) (hbox : 0 ≤ (a + x).1 ∧ 0 ≤ (a + x).2.1 ∧ 0 ≤ (a + x).2.2)
    (h : IsOpenCheck (a + x + y)) :
    s(a, a + x) ∈ shortLinks S D ∧ s(a + x, a + x + y) ∈ shortLinks S D := by
  have hmem : (a, x, y) ∈ (S ×ˢ (D ×ˢ D)).filter fun a =>
      (0 ≤ (a.1 + a.2.1).1 ∧ 0 ≤ (a.1 + a.2.1).2.1 ∧ 0 ≤ (a.1 + a.2.1).2.2) ∧
        IsOpenCheck (a.1 + a.2.1 + a.2.2) :=
    mem_filter.2 ⟨mem_product.2 ⟨ha, mem_product.2 ⟨hx, hy⟩⟩, hbox, h⟩
  rw [shortLinks, mem_union, mem_union]
  exact ⟨Or.inr (mem_biUnion.2 ⟨_, hmem, mem_insert_self _ _⟩),
    Or.inr (mem_biUnion.2 ⟨_, hmem, mem_insert_of_mem (mem_singleton_self _)⟩)⟩

/-- The links of the connections with at most two links from the boundary `X = 0` to the random
checks of the first round. -/
def cornerLinks (b : CheckBasis) : Finset (Sym2 (ℤ × ℤ × ℤ)) :=
  shortLinks cornerStarts (directions b)

theorem card_cornerLinks : #(cornerLinks b) ≤ 44 := by
  cases b <;> decide +kernel

theorem walk_bounds {x : ℤ × ℤ × ℤ} (hx : x ∈ directions b) :
    (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2.1 ∧ x.2.1 ≤ 1) ∧ (-1 ≤ x.2.2 ∧ x.2.2 ≤ 1) := by
  have h : ∀ x ∈ directions b,
      (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2.1 ∧ x.2.1 ≤ 1) ∧ (-1 ≤ x.2.2 ∧ x.2.2 ≤ 1) := by
    cases b <;> decide
  exact h x hx

attribute [local irreducible] shortLinks directions

/-- A walk changes every coordinate by at most its length. -/
theorem sum_bounds {l : List (ℤ × ℤ × ℤ)} (hl : ∀ x ∈ l, x ∈ directions b) :
    (-(l.length : ℤ) ≤ l.sum.1 ∧ l.sum.1 ≤ l.length) ∧
      (-(l.length : ℤ) ≤ l.sum.2.1 ∧ l.sum.2.1 ≤ l.length) ∧
      (-(l.length : ℤ) ≤ l.sum.2.2 ∧ l.sum.2.2 ≤ l.length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := walk_bounds (hl x List.mem_cons_self)
    have h2 := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [List.sum_cons, List.length_cons]
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    omega

/-- **The distance of a boundary vertex `(t, 0, Y)`** from the other boundary: it grows with the
distance from the corner. -/
def cornerDist (m : ℕ) (a : ℤ × ℤ × ℤ) : ℕ := min (m + 1) ((a.1.toNat + a.2.2.toNat + 2) / 3)

theorem cornerDist_le {a : ℤ × ℤ × ℤ} (ha : a ∈ startVertices m T) {l : List (ℤ × ℤ × ℤ)}
    (hl : ∀ x ∈ l, x ∈ directions b) (hend : a + l.sum ∈ (injGraph b m T).B) :
    cornerDist m a ≤ l.length := by
  obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 ha
  have h := sum_bounds hl
  unfold cornerDist
  rcases hend with hend | hend
  · simp only [boundaryB, Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add] at hend
    simp only [Int.toNat_natCast]
    omega
  · simp only [openChecks, Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add] at hend
    simp only [Int.toNat_natCast]
    omega

/-- The short connections consist of links near the corner. -/
theorem mem_cornerLinks (hm : 2 ≤ m) {a : ℤ × ℤ × ℤ} (ha : a ∈ startVertices m T)
    {l : List (ℤ × ℤ × ℤ)} (hl : ∀ x ∈ l, x ∈ directions b)
    (hend : a + l.sum ∈ (injGraph b m T).B)
    (hlk : ∀ e ∈ stepEdges a l, ∃ μ, (injGraph b m T).lab μ = some e) (h2 : l.length ≤ 2) :
    ∀ e ∈ stepEdges a l, e ∈ cornerLinks b := by
  have hb := sum_bounds hl
  obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 ha
  have hbox : ∀ e ∈ stepEdges ((t : ℤ), (0 : ℤ), (Y : ℤ)) l, ∀ x ∈ e,
      0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 := fun e he x hx => by
    obtain ⟨μ, hμ⟩ := hlk e he
    have := mem_box_of_lab (b := b) (T := T) hμ hx
    omega
  have hopen : ((t : ℤ), (0 : ℤ), (Y : ℤ)) + l.sum ∈ openChecks m := by
    rcases hend with h | h
    · simp only [boundaryB, Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add] at h
      omega
    · exact h
  have hopen' := hopen
  simp only [openChecks, Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add] at hopen'
  have hstart : ((t : ℤ), (0 : ℤ), (Y : ℤ)) ∈ cornerStarts := by
    simp only [cornerStarts, mem_product, mem_insert, mem_singleton, true_and]
    omega
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · simp
  · intro e he
    have he' : e = s(((t : ℤ), (0 : ℤ), (Y : ℤ)), ((t : ℤ), (0 : ℤ), (Y : ℤ)) + x) := by
      simpa using he
    subst he'
    have hb1 := hbox _ he _ (Sym2.mem_mk_right _ _)
    rw [List.sum_singleton] at hopen
    exact mem_shortLinks_of_one hstart (hl x List.mem_cons_self)
      ⟨hopen.1, hopen.2.1, hb1.2.2, hopen.2.2.2⟩
  · intro e he
    have he' : e = s(((t : ℤ), (0 : ℤ), (Y : ℤ)), ((t : ℤ), (0 : ℤ), (Y : ℤ)) + x) ∨
        e = s(((t : ℤ), (0 : ℤ), (Y : ℤ)) + x, ((t : ℤ), (0 : ℤ), (Y : ℤ)) + x + y) := by
      simpa using he
    have hb1 := hbox s(((t : ℤ), (0 : ℤ), (Y : ℤ)) + x, ((t : ℤ), (0 : ℤ), (Y : ℤ)) + x + y)
      (by simp)
    have hsum : ((t : ℤ), (0 : ℤ), (Y : ℤ)) + [x, y].sum =
        ((t : ℤ), (0 : ℤ), (Y : ℤ)) + x + y := by simp [add_assoc]
    rw [hsum] at hopen
    have h := mem_shortLinks_of_two hstart (hl x (by simp)) (hl y (by simp))
      (hb1 _ (Sym2.mem_mk_left _ _))
      ⟨hopen.1, hopen.2.1, (hb1 _ (Sym2.mem_mk_right _ _)).2.2, hopen.2.2.2⟩
    rcases he' with rfl | rfl
    · exact h.1
    · exact h.2
  · simp at h2

/-! ### The failure probability -/

/-- The probability that the decoder of the injection experiment flips the logical operator, for
depolarizing noise of rate `p` on every operation. -/
noncomputable def injectionFail (p : ℝ) (dec : Decoder (injProblem b m T)) : ℝ :=
  ∑ E with (injProblem b m T).L *ᵥ (F2.indicator E + dec.decode ((injProblem b m T).H *ᵥ
    F2.indicator E)) ≠ 0, (circuit b m T).depolWeight (strength p p) E

/-- The boundary vertices far from the corner contribute a geometric series. -/
theorem sum_cornerDist_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 8) :
    ∑ a ∈ startVertices m T, ρ ^ (max (cornerDist m a) 3 - 1) ≤
      375 / 2 * ρ ^ 2 + (T + 2) * (m + 1) * ρ ^ m := by
  have hterm : ∀ t Y : ℕ, ρ ^ (max (cornerDist m ((t : ℤ), (0 : ℤ), (Y : ℤ))) 3 - 1) ≤
      15 / 2 * ρ ^ 2 * ((4 / 5) ^ t * (4 / 5) ^ Y) + ρ ^ m := by
    intro t Y
    have hρ1 : ρ ≤ 1 := by linarith
    simp only [cornerDist, Int.toNat_natCast]
    rcases le_total (m + 1) ((t + Y + 2) / 3) with h | h
    · rw [min_eq_left h]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      exact pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
    · rw [min_eq_right h]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      obtain ⟨n, hn⟩ : ∃ n, max ((t + Y + 2) / 3) 3 - 1 = n + 2 := ⟨_, (Nat.sub_add_cancel
        (by omega : 2 ≤ max ((t + Y + 2) / 3) 3 - 1)).symm⟩
      rw [hn, pow_add, mul_comm]
      have h1 : ρ ^ n ≤ (4 / 5) ^ (3 * n) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ hρ0.le (by norm_num; linarith) n
      have h2 : ((4 : ℝ) / 5) ^ (3 * n) ≤ 15 / 2 * ((4 / 5) ^ t * (4 / 5) ^ Y) := by
        have h3 : ((4 : ℝ) / 5) ^ (3 * n + 9) ≤ (4 / 5) ^ (t + Y) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [pow_add, pow_add] at h3
        have h5 : 0 ≤ ((4 : ℝ) / 5) ^ (3 * n) := by positivity
        have h6 : (2 : ℝ) / 15 ≤ (4 / 5) ^ 9 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_left h6 h5]
      have h4 : 0 ≤ ρ ^ 2 := by positivity
      nlinarith [h1.trans h2]
  have hgeom : ∀ n : ℕ, ∑ t ∈ range n, ((4 : ℝ) / 5) ^ t ≤ 5 := fun n => by
    rw [range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
    norm_num
  rw [startVertices, sum_image fun a _ b _ h => by
    simp only [Prod.mk.injEq, Nat.cast_inj, true_and] at h
    exact Prod.ext h.1 h.2, sum_product]
  calc ∑ t ∈ range (T + 2), ∑ Y ∈ range (m + 1),
        ρ ^ (max (cornerDist m ((t : ℤ), (0 : ℤ), (Y : ℤ))) 3 - 1)
      ≤ ∑ t ∈ range (T + 2), ∑ Y ∈ range (m + 1),
        (15 / 2 * ρ ^ 2 * ((4 / 5) ^ t * (4 / 5) ^ Y) + ρ ^ m) :=
        sum_le_sum fun t _ => sum_le_sum fun Y _ => hterm t Y
    _ = 15 / 2 * ρ ^ 2 * ((∑ t ∈ range (T + 2), (4 / 5) ^ t) * ∑ Y ∈ range (m + 1), (4 / 5) ^ Y) +
        (T + 2) * (m + 1) * ρ ^ m := by
        simp only [sum_add_distrib, ← mul_sum, sum_mul_sum, sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 15 / 2 * ρ ^ 2 * (5 * 5) + (T + 2) * (m + 1) * ρ ^ m := by
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (hgeom _) (hgeom _)
          (sum_nonneg fun _ _ => by positivity) (by norm_num)) (by positivity)) le_rfl
    _ = _ := by ring

theorem injLineRate_le {p : ℝ} (hp : 0 < p) (e : Sym2 (ℤ × ℤ × ℤ)) :
    lineRate b m p p e ≤ 72 / 15 * p := by
  induction e with
  | _ u v =>
    rw [lineRate_mk]
    unfold dirRate
    split_ifs <;> linarith

theorem lineRate_pos_of_lab {p : ℝ} (hp : 0 < p) {μ : (circuit b m T).Mech}
    {e : Sym2 (ℤ × ℤ × ℤ)} (he : (matchingGraph b m T).lab μ = some e) :
    0 < lineRate b m p p e := by
  rcases lineRate_of_lab (p := p) (h := p) he with h1 | ⟨x, h1⟩ <;> rw [h1]
  · positivity
  · unfold dirRate
    split_ifs <;> positivity

theorem injGraph_boundaryFactor_mem (e : Sym2 (ℤ × ℤ × ℤ)) :
    (matchingGraph b m T).boundaryFactor 2 e ≤ (injGraph b m T).boundaryFactor 2 e ∧
      (injGraph b m T).boundaryFactor 2 e ≤ 2 := by
  unfold MatchingGraph.boundaryFactor
  split_ifs with h1 h2
  · exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨x, hx, hxA⟩ := h1
    exact absurd ⟨x, hx, hxA.imp_right Or.inl⟩ h2
  · exact ⟨one_le_two, le_rfl⟩
  · exact ⟨le_rfl, one_le_two⟩

/-- The rates of the lines in the injection experiment. -/
theorem injGraph_rate_le {p : ℝ} (hp : 0 < p) (hm : 1 ≤ m) (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (injGraph b m T).lab ((circuit b m T).faultRate (strength p p)) e ≤
      (injGraph b m T).boundaryFactor 2 e * lineRate b m p p e :=
  (rate_le hp.le hp.le hm e).trans
    (mul_le_mul_of_nonneg_right (injGraph_boundaryFactor_mem e).1 (lineRate_nonneg hp.le hp.le e))

/-- The faults on the links near the corner have total rate at most `430 p`. -/
theorem sum_cornerLinks_le {p : ℝ} (hp : 0 < p) (hm : 1 ≤ m) :
    ∑ e ∈ cornerLinks b, linkRate (injGraph b m T).lab
      ((circuit b m T).faultRate (strength p p)) e ≤ 430 * p := by
  have h1 : ∀ e ∈ cornerLinks b, linkRate (injGraph b m T).lab
      ((circuit b m T).faultRate (strength p p)) e ≤ 2 * (72 / 15 * p) := fun e _ =>
    (injGraph_rate_le hp hm e).trans (mul_le_mul (injGraph_boundaryFactor_mem e).2
      (injLineRate_le hp e) (lineRate_nonneg hp.le hp.le e) zero_le_two)
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have h2 : (#(cornerLinks b) : ℝ) ≤ 44 := by exact_mod_cast card_cornerLinks
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * (72 / 15 * p))
  linarith

/-- The boundary vertices of the lines are start vertices. -/
theorem mem_startVertices_of_lab {a : ℤ × ℤ × ℤ} (ha : a ∈ boundaryA)
    {μ : (circuit b m T).Mech} {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : (matchingGraph b m T).lab μ = some e) (hae : a ∈ e) : a ∈ startVertices m T := by
  obtain ⟨ht, -, hY⟩ := mem_box_of_lab he hae
  obtain ⟨t, X, Y⟩ := a
  obtain rfl : X = 0 := ha
  simp only at ht hY
  refine mem_image.2 ⟨(t.toNat, Y.toNat), ?_, ?_⟩
  · refine mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩ <;> simp only <;> omega
  · simp only [Prod.mk.injEq, true_and]
    omega

theorem injGraph_disjoint (hm : 2 ≤ m) : ∀ v ∈ (injGraph b m T).A, v ∉ (injGraph b m T).B := by
  intro v h1 h2
  simp only [injGraph, boundaryA, boundaryB, openChecks, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
  omega

/-- **The failure probability of corner injection** (circuit-level noise). A state on the corner
qubit is injected into the surface code of distance `d = m + 1 ≥ 3` by `T + 1` rounds of the printed
circuit, where every operation fails with probability `p ≤ 1/62720`. In both bases `b`, a matching
decoder flips the logical operator with probability at most
`430 p + 1080 ρ ^ 3 + 6 (T + 2) d ρ ^ d`, with `ρ = √(980 p)`. -/
theorem injectionFail_le {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec) :
    injectionFail p dec ≤ 430 * p + 1080 * √(p * 980) ^ 3 +
      6 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1) := by
  classical
  set ρ := √(p * 980) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ8 : ρ ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hρ2 : ρ ^ 2 = 980 * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have s₁ := step_term_le (ε := (52 * p + 20 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.13998)
    (by rw [hρ2]; linarith)
  have s₂ := step_term_le (ε := (28 * p + 20 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.11429)
    (by rw [hρ2]; linarith)
  have s₃ := step_term_le (ε := 16 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.06599)
    (by rw [hρ2]; linarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.04666)
    (by rw [hρ2]; linarith)
  have s₅ := step_term_le (ε := 22 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.0774)
    (by rw [hρ2]; linarith)
  have hK : ∀ e, ρ + 2 * √(lineRate b m p p e) ≤ 5 / 4 * ρ := by
    intro e
    have h1 : √(lineRate b m p p e) ≤ √((52 * p + 20 * p) / 15) :=
      Real.sqrt_le_sqrt ((injLineRate_le hp e).trans (by linarith))
    linarith [s₁.1]
  have hsum := sum_lineRate_le (b := b) (m := m) (p := p) (h := p) (ρ := 1)
    (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity) (by positivity) (by positivity)
    (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 (by norm_num) (by norm_num)
  have key := (injGraph b m T).prob_logicalFail_le_sum (ε := lineRate b m p p)
    (steps := directions b) (S := startVertices m T) (D := cornerDist m) (N := cornerLinks b)
    (κ := 2) (ρ := ρ) (K := 5 / 4 * ρ) neg_mem_directions (fun μ u v h => sub_mem_directions h)
    (fun μ e h => lineRate_pos_of_lab hp h)
    (fun μ e _ => (injLineRate_le hp e).trans_lt (by linarith)) (injGraph_disjoint hm)
    (fun a ha μ e he hae => mem_startVertices_of_lab ha he hae)
    (fun a ha l hl hend => cornerDist_le ha hl hend)
    (fun a ha _ l hl hend hlk h2 => mem_cornerLinks hm ha hl hend hlk h2) hdec hw
    one_le_two (injGraph_rate_le hp (by omega)) hρ0 (by linarith) hsum (by positivity)
    (fun u x _ => hK _)
  unfold injectionFail
  rw [sum_filter_eq_eventProb]
  refine key.trans ?_
  have hN := sum_cornerLinks_le (b := b) (m := m) (T := T) hp (by omega)
  have hS := sum_cornerDist_le (m := m) (T := T) hρ0 hρ8
  have hfar : ∑ a ∈ startVertices m T,
      (2 : ℝ) ^ 2 * (5 / 4 * ρ * (ρ ^ (max (cornerDist m a) 3 - 1) / (1 - ρ))) ≤
      1080 * ρ ^ 3 + 6 * (T + 2) * (m + 1) * ρ ^ (m + 1) := by
    have h1 : ∑ a ∈ startVertices m T,
        (2 : ℝ) ^ 2 * (5 / 4 * ρ * (ρ ^ (max (cornerDist m a) 3 - 1) / (1 - ρ))) =
        5 * ρ / (1 - ρ) * ∑ a ∈ startVertices m T, ρ ^ (max (cornerDist m a) 3 - 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have h2 : 5 * ρ / (1 - ρ) ≤ 40 / 7 * ρ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : 0 ≤ ((T : ℝ) + 2) * (m + 1) * ρ ^ m := by positivity
    have h4 : 0 ≤ ρ ^ 3 := by positivity
    have h5 : 0 ≤ ((T : ℝ) + 2) * (m + 1) * ρ ^ (m + 1) := by positivity
    rw [h1]
    calc _ ≤ 40 / 7 * ρ * (375 / 2 * ρ ^ 2 + (T + 2) * (m + 1) * ρ ^ m) :=
          mul_le_mul h2 hS (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 40 / 7 * (375 / 2) * ρ ^ 3 + 40 / 7 * ((T + 2) * (m + 1) * ρ ^ (m + 1)) := by ring
      _ ≤ _ := by linarith
  linarith

end FowlerCircuit
