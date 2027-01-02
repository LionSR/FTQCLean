/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.DecoderFailure
import FTQCLean.FT.Surface.FowlerCircuit.LinkRates
import FTQCLean.FT.Counting.Peierls

/-!
# The threshold theorem for Fowler's circuit

Fowler (`1206.0800v2`) proves that the surface code with minimum-weight matching has a threshold
under circuit-level noise. His argument assumes a bound for the probability of every line of the
matching graph. Here the theorem is proved for the circuit of his Fig. 2, for every distance
`d = m + 1 ≥ 2` and every number `T + 1` of rounds, with no assumption on the lines: the lines and
their rates come from the circuit (`Links.lean`, `LinkRates.lean`).

The theorem holds for both types of errors. The memory experiment in the basis `Z` tests the logical
`Z` operator with the `Z`-checks, and the one in the basis `X` tests the logical `X` operator with
the `X`-checks. A minimum-cost matching decoder, where the cost of a line is `-log` of the bound for
its rate, fails to preserve the logical operator with probability at most

  `5 (T + 2) d √(p / p₀) ^ d / (1 - √(p / p₀))`,

* with `p₀ = 1/980 > 10⁻³` for the printed circuit with eight steps in a round
  (`eightStep_logicalFail_le`);
* with `p₀ = 1/760 > 1.3 · 10⁻³` for the circuit with six steps in a round, in which the ancillas of
  the `X`-checks are prepared and measured in the `X` basis (`sixStep_logicalFail_le`). It is the
  printed circuit with noise-free steps 1 and 6.

The noise is circuit-level depolarizing noise (`FT/Noise/Models/TimedDepolarizing.lean`): state
preparation, waiting, gates and measurements all fail with probability `p`.

The decoder of one basis uses the checks of this basis only. It does not use the correlations
between `X` and `Z` errors.

## Main definitions

* `directions b`: the twelve directions of the lines; `dirRate p h`: the bounds for their rates.
* `lineRate b m p h`: the bound for the rate of a line.
* `IsMatchingDecoder`: decoders of least cost.
* `logicalFail`: the failure probability.
-/

open Finset Matrix

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-! ### Directions -/

/-- One of each two opposite directions of the lines `(t, X, Y)` in the basis `Z`. -/
def positiveDirections : Finset (ℤ × ℤ × ℤ) :=
  {(0, 1, 0), (1, 0, 0), (0, 0, 1), (1, 0, 1), (1, -1, 1), (1, 1, 0)}

/-- The directions of the basis `b` from the directions of the basis `Z`: for `b = X` the
coordinates `X` and `Y` are exchanged. -/
def orient : CheckBasis → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | .Z, x => x
  | .X, x => (x.1, x.2.2, x.2.1)

@[simp] theorem orient_orient (b : CheckBasis) (x : ℤ × ℤ × ℤ) : orient b (orient b x) = x := by
  cases b <;> rfl

theorem orient_neg (b : CheckBasis) (x : ℤ × ℤ × ℤ) : orient b (-x) = -orient b x := by
  cases b <;> rfl

/-- The directions of the lines of the matching graph. -/
def directions (b : CheckBasis) : Finset (ℤ × ℤ × ℤ) :=
  (positiveDirections ∪ positiveDirections.image Neg.neg).image (orient b)

/-- The bound for the rate of a line, as a function of its direction in the basis `Z`. -/
noncomputable def dirRate (p h : ℝ) (x : ℤ × ℤ × ℤ) : ℝ :=
  if x = (0, 1, 0) ∨ x = -(0, 1, 0) ∨ x = (1, 0, 0) ∨ x = -(1, 0, 0) then (52 * p + 20 * h) / 15
  else if x = (0, 0, 1) ∨ x = -(0, 0, 1) then (28 * p + 20 * h) / 15
  else if x = (1, 0, 1) ∨ x = -(1, 0, 1) then 16 * p / 15
  else 8 * p / 15

theorem dirRate_space (p h : ℝ) : dirRate p h (0, 1, 0) = (52 * p + 20 * h) / 15 :=
  ite_eq_left (by decide)

theorem dirRate_time (p h : ℝ) : dirRate p h (1, 0, 0) = (52 * p + 20 * h) / 15 :=
  ite_eq_left (by decide)

theorem dirRate_row (p h : ℝ) : dirRate p h (0, 0, 1) = (28 * p + 20 * h) / 15 :=
  (ite_eq_right (by decide)).trans (ite_eq_left (by decide))

theorem dirRate_rowDiag (p h : ℝ) : dirRate p h (1, 0, 1) = 16 * p / 15 :=
  (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_left (by decide)))

theorem dirRate_antiDiag (p h : ℝ) : dirRate p h (1, -1, 1) = 8 * p / 15 :=
  (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_right (by decide)))

theorem dirRate_spaceDiag (p h : ℝ) : dirRate p h (1, 1, 0) = 8 * p / 15 :=
  (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_right (by decide)))

theorem dirRate_neg (p h : ℝ) (x : ℤ × ℤ × ℤ) : dirRate p h (-x) = dirRate p h x := by
  unfold dirRate
  simp only [neg_eq_iff_eq_neg, neg_neg, or_comm, or_left_comm]

theorem neg_mem_directions : ∀ x ∈ directions b, -x ∈ directions b := by cases b <;> decide

/-- Sums over the directions. -/
theorem sum_directions (f : ℤ × ℤ × ℤ → ℝ) :
    ∑ x ∈ directions b, f x =
      (f (orient b (0, 1, 0)) + f (orient b (-(0, 1, 0)))) +
      (f (orient b (1, 0, 0)) + f (orient b (-(1, 0, 0)))) +
      (f (orient b (0, 0, 1)) + f (orient b (-(0, 0, 1)))) +
      (f (orient b (1, 0, 1)) + f (orient b (-(1, 0, 1)))) +
      (f (orient b (1, -1, 1)) + f (orient b (-(1, -1, 1)))) +
      (f (orient b (1, 1, 0)) + f (orient b (-(1, 1, 0)))) := by
  have hinj : Function.Injective (orient b) := Function.LeftInverse.injective (orient_orient b)
  rw [directions, sum_image fun x _ y _ h => hinj h, sum_union (by decide),
    sum_image fun x _ y _ h => neg_injective h]
  simp only [positiveDirections]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton, sum_singleton]
  ring

/-- **Every line has one of the twelve directions.** -/
theorem sub_mem_directions {μ : (circuit b m T).Mech} {u v : ℤ × ℤ × ℤ}
    (h : (matchingGraph b m T).lab μ = some s(u, v)) : v - u ∈ directions b := by
  obtain ⟨⟨n, q⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  have key : ∀ a a' : ℤ × ℤ × ℤ, a' - a ∈ directions b → s(a, a') = s(u, v) →
      v - u ∈ directions b := by
    intro a a' hab he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact neg_sub a' a ▸ neg_mem_directions _ hab
  have hd : ∀ x ∈ ({(0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (1, 0, 0)} : Finset (ℤ × ℤ × ℤ)),
      x ∈ directions b := by cases b <;> decide
  have hl := lag_mem b
  change link b n (q.role b) = some s(u, v) at h
  generalize q.role b = q at h
  cases q with
  | h X Y =>
    refine key _ _ (hd _ ?_) (link_h_eq_some.1 h).2
    rcases (by omega : (n + (7 - lag b)) / 8 = (n + lag b) / 8 ∨
      (n + (7 - lag b)) / 8 = (n + lag b) / 8 + 1) with h | h <;> simp [h]
  | v i Y =>
    refine key _ _ (hd _ ?_) (link_v_eq_some.1 h).2
    rcases (by omega : (n + (2 + lag b)) / 8 = (n + (5 - lag b)) / 8 ∨
      (n + (2 + lag b)) / 8 = (n + (5 - lag b)) / 8 + 1) with h | h <;> simp [h]
  | za r i Y => exact key _ _ (hd _ (by simp [Prod.ext_iff])) (link_za_eq_some.1 h).2
  | xa r X Y =>
    cases b
    · rcases link_xa_X_eq_some.1 h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact key _ _ (by simp [directions, positiveDirections, orient]) h
    · rcases link_xa_Z_eq_some.1 h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact key _ _ (by simp [directions, positiveDirections, orient]) h

/-! ### The rates of the lines -/

/-- **The bound for the rate of a line.** It depends on the direction of the line. In the basis `X`
the lines of direction `(1, 1, 0)` at the closed sides `Y = 0` and `Y = m` have a larger bound.
Lines that leave the patch have rate `0`. -/
noncomputable def lineRate (b : CheckBasis) (m : ℕ) (p h : ℝ) : Sym2 (ℤ × ℤ × ℤ) → ℝ :=
  Sym2.lift ⟨fun u v =>
    if b = .X ∧ (u.2.2 = 0 ∨ u.2.2 = m) ∧ (v - u = (1, 1, 0) ∨ u - v = (1, 1, 0)) then 22 * p / 15
    else if (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m then dirRate p h (orient b (v - u))
    else 0, fun u v => by
      refine if_congr ?_ rfl (if_congr and_comm ?_ rfl)
      · obtain ⟨t, X, Y⟩ := u
        obtain ⟨t', X', Y'⟩ := v
        simp only [Prod.mk_sub_mk, Prod.mk.injEq]
        refine and_congr_right fun _ => ?_
        omega
      · rw [← neg_sub u v, orient_neg, dirRate_neg]⟩

theorem lineRate_mk (p h : ℝ) (u v : ℤ × ℤ × ℤ) : lineRate b m p h s(u, v) =
    if b = .X ∧ (u.2.2 = 0 ∨ u.2.2 = m) ∧ (v - u = (1, 1, 0) ∨ u - v = (1, 1, 0)) then 22 * p / 15
    else if (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m then dirRate p h (orient b (v - u))
    else 0 := rfl

theorem dirRate_nonneg {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (x : ℤ × ℤ × ℤ) :
    0 ≤ dirRate p h x := by
  unfold dirRate
  split_ifs <;> positivity

theorem lineRate_nonneg {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (e : Sym2 (ℤ × ℤ × ℤ)) :
    0 ≤ lineRate b m p h e := by
  induction e with
  | _ u v =>
    rw [lineRate_mk]
    split_ifs
    · positivity
    · exact dirRate_nonneg hp hh _
    · rfl

/-- The lines of the matching graph lie in the patch. -/
theorem mem_box_of_lab {μ : (circuit b m T).Mech} {e : Sym2 (ℤ × ℤ × ℤ)}
    (h : (matchingGraph b m T).lab μ = some e) {x : ℤ × ℤ × ℤ} (hx : x ∈ e) :
    (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m := by
  obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 h
  exact mem_box_of_link he hx

theorem lineRate_of_lab {p h : ℝ} {μ : (circuit b m T).Mech} {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : (matchingGraph b m T).lab μ = some e) :
    lineRate b m p h e = 22 * p / 15 ∨ ∃ x, lineRate b m p h e = dirRate p h x := by
  induction e with
  | _ u v =>
    have h1 := (mem_box_of_lab he (Sym2.mem_mk_left u v)).2.2
    have h2 := (mem_box_of_lab he (Sym2.mem_mk_right u v)).2.2
    rw [lineRate_mk]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
    · rename_i h3
      exact absurd ⟨h1, h2⟩ h3

theorem boundaryFactor_eq (κ : ℝ) (u v : ℤ × ℤ × ℤ) :
    (matchingGraph b m T).boundaryFactor κ s(u, v) =
      if (u.2.1 = 0 ∨ u.2.1 = m + 1) ∨ v.2.1 = 0 ∨ v.2.1 = m + 1 then κ else 1 := by
  classical
  unfold MatchingGraph.boundaryFactor
  congr 1
  simp [matchingGraph, boundaryA, boundaryB]

/-- A bound with a factor two at the boundary, in the form of the counting theorem. -/
theorem le_boundaryFactor_mul {r a ε : ℝ} {u v : ℤ × ℤ × ℤ} (c : Prop) [Decidable c]
    (hr : r ≤ (if c then 2 else 1) * a) (ha : 0 ≤ a) (haε : a = ε)
    (hc : c → (u.2.1 = 0 ∨ u.2.1 = m + 1) ∨ v.2.1 = 0 ∨ v.2.1 = m + 1) :
    r ≤ (matchingGraph b m T).boundaryFactor 2 s(u, v) * ε := by
  subst haε
  rw [boundaryFactor_eq]
  refine hr.trans (mul_le_mul_of_nonneg_right ?_ ha)
  split_ifs <;> first | (exfalso; tauto) | norm_num

/-- The bound for the rate of a line in the patch. -/
theorem lineRate_add {p h : ℝ} {u v : ℤ × ℤ × ℤ} (x : ℤ × ℤ × ℤ) (hx : v = u + orient b x)
    (hu : 0 ≤ u.2.2 ∧ u.2.2 ≤ m) (hv : 0 ≤ v.2.2 ∧ v.2.2 ≤ m)
    (hc : ¬ (b = .X ∧ (u.2.2 = 0 ∨ u.2.2 = m) ∧ (x = (1, 0, 1) ∨ -x = (1, 0, 1)))) :
    dirRate p h x = lineRate b m p h s(u, v) := by
  subst hx
  rw [lineRate_mk, add_sub_cancel_left, orient_orient, sub_add_cancel_left, ← orient_neg,
    ite_eq_right, ite_eq_left ⟨hu, hv⟩]
  rintro ⟨rfl, h1, h2⟩
  refine hc ⟨rfl, h1, h2.imp (fun h => ?_) fun h => ?_⟩
  · rw [← orient_orient .X x, h]; rfl
  · rw [← orient_orient .X (-x), h]; rfl

/-- Basis `Z`: the rate of a line with a positive direction. -/
theorem rate_add_Z_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) {u v x : ℤ × ℤ × ℤ}
    (hu : 0 ≤ u.2.2 ∧ u.2.2 ≤ m) (hv : 0 ≤ v.2.2 ∧ v.2.2 ≤ m) (hx : x ∈ positiveDirections)
    (hxv : v = u + orient .Z x) :
    rate .Z m T p h s(u, v) ≤
      (matchingGraph .Z m T).boundaryFactor 2 s(u, v) * lineRate .Z m p h s(u, v) := by
  obtain ⟨t, X, Y⟩ := u
  have hl := lineRate_add (p := p) (h := h) x hxv hu hv fun h => by simp at h
  simp only [positiveDirections, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [orient, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg] at hxv <;> subst hxv
  · exact le_boundaryFactor_mul _ (rate_space_Z_le hp hh hm t X Y) (by positivity)
      ((dirRate_space p h).symm.trans hl) (by simp only; omega)
  · exact le_boundaryFactor_mul False ((rate_time_le hp hh hm t X Y).trans_eq (by simp))
      (by positivity) ((dirRate_time p h).symm.trans hl) False.elim
  · exact le_boundaryFactor_mul False ((rate_row_Z_le hp hh t X Y).trans_eq (by simp))
      (by positivity) ((dirRate_row p h).symm.trans hl) False.elim
  · exact le_boundaryFactor_mul False ((rate_rowDiag_Z_le hp hh t X Y).trans_eq (by simp))
      (by positivity) ((dirRate_rowDiag p h).symm.trans hl) False.elim
  · exact le_boundaryFactor_mul _ (rate_antiDiag_Z_le hp hh t X Y) (by positivity)
      ((dirRate_antiDiag p h).symm.trans hl) (by simp only; omega)
  · exact le_boundaryFactor_mul _ (rate_spaceDiag_Z_le hp hh t X Y) (by positivity)
      ((dirRate_spaceDiag p h).symm.trans hl) (by simp only; omega)

/-- Basis `X`: the rate of a line with a positive direction. -/
theorem rate_add_X_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) {u v x : ℤ × ℤ × ℤ}
    (hu : 0 ≤ u.2.2 ∧ u.2.2 ≤ m) (hv : 0 ≤ v.2.2 ∧ v.2.2 ≤ m) (hx : x ∈ positiveDirections)
    (hxv : v = u + orient .X x) :
    rate .X m T p h s(u, v) ≤
      (matchingGraph .X m T).boundaryFactor 2 s(u, v) * lineRate .X m p h s(u, v) := by
  obtain ⟨t, X, Y⟩ := u
  have hl := lineRate_add (p := p) (h := h) x hxv hu hv
  simp only [positiveDirections, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [orient, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg] at hxv <;> subst hxv
  · exact le_boundaryFactor_mul _ (rate_row_X_le hp hh t X Y) (by positivity)
      ((dirRate_space p h).symm.trans (hl (by rintro ⟨-, -, h⟩; revert h; decide)))
      (by simp only; omega)
  · exact le_boundaryFactor_mul False ((rate_time_le hp hh hm t X Y).trans_eq (by simp))
      (by positivity)
      ((dirRate_time p h).symm.trans (hl (by rintro ⟨-, -, h⟩; revert h; decide))) False.elim
  · exact le_boundaryFactor_mul _ (rate_space_X_le hp hh t X Y) (by positivity)
      ((dirRate_row p h).symm.trans (hl (by rintro ⟨-, -, h⟩; revert h; decide)))
      (by simp only; omega)
  · refine le_boundaryFactor_mul _ (rate_spaceDiag_X_le hp hh hm t X Y) (by positivity) ?_
      (by simp only; omega)
    by_cases hY : Y = 0 ∨ Y = m
    · have hd : ((t + 1, X + 1, Y) : ℤ × ℤ × ℤ) - (t, X, Y) = (1, 1, 0) := by simp
      rw [ite_eq_left hY, lineRate_mk]
      exact (ite_eq_left ⟨rfl, hY, Or.inl hd⟩).symm
    · rw [ite_eq_right hY]
      exact (dirRate_rowDiag p h).symm.trans (hl fun h => hY h.2.1)
  · exact le_boundaryFactor_mul False ((rate_antiDiag_X_le hp hh t X Y).trans_eq (by simp))
      (by positivity)
      ((dirRate_antiDiag p h).symm.trans (hl (by rintro ⟨-, -, h⟩; revert h; decide))) False.elim
  · exact le_boundaryFactor_mul False ((rate_rowDiag_X_le hp hh t X Y).trans_eq (by simp))
      (by positivity)
      ((dirRate_spaceDiag p h).symm.trans (hl (by rintro ⟨-, -, h⟩; revert h; decide))) False.elim

/-- **The rate of every line** is at most its bound, times two at the open boundaries. -/
theorem rate_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) (e : Sym2 (ℤ × ℤ × ℤ)) :
    rate b m T p h e ≤ (matchingGraph b m T).boundaryFactor 2 e * lineRate b m p h e := by
  by_cases he : ∃ μ, (matchingGraph b m T).lab μ = some e
  swap
  · have h0 : rate b m T p h e = 0 := by
      unfold rate linkRate
      rw [filter_eq_empty_iff.2 fun μ _ h => he ⟨μ, h⟩, sum_empty]
    rw [h0]
    refine mul_nonneg ?_ (lineRate_nonneg hp hh e)
    unfold MatchingGraph.boundaryFactor
    split_ifs <;> norm_num
  obtain ⟨μ, he⟩ := he
  induction e with
  | _ u v =>
    have hu := (mem_box_of_lab he (Sym2.mem_mk_left u v)).2.2
    have hv := (mem_box_of_lab he (Sym2.mem_mk_right u v)).2.2
    have hadd : ∀ {u v x : ℤ × ℤ × ℤ}, 0 ≤ u.2.2 ∧ u.2.2 ≤ m → 0 ≤ v.2.2 ∧ v.2.2 ≤ m →
        x ∈ positiveDirections → v = u + orient b x → rate b m T p h s(u, v) ≤
          (matchingGraph b m T).boundaryFactor 2 s(u, v) * lineRate b m p h s(u, v) := by
      cases b
      · exact rate_add_X_le hp hh hm
      · exact rate_add_Z_le hp hh hm
    obtain ⟨x, hx, hxv⟩ := mem_image.1 (sub_mem_directions he)
    rcases mem_union.1 hx with hx | hx
    · exact hadd hu hv hx (by rw [hxv, add_sub_cancel])
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      rw [Sym2.eq_swap]
      refine hadd hv hu hy ?_
      rw [orient_neg] at hxv
      rw [← sub_eq_iff_eq_add', ← neg_sub, ← hxv, neg_neg]

/-! ### Matching decoders -/

/-- **A matching decoder**: the correction has the right syndrome and the least cost, where the cost
of a line `e` is `-log (lineRate b m p h e)`. -/
def IsMatchingDecoder (p h : ℝ) (dec : Decoder (problem b m T)) : Prop :=
  dec.IsMinCost ((matchingGraph b m T).linkCost (lineRate b m p h))

/-- Matching decoders exist. -/
theorem exists_isMatchingDecoder (p h : ℝ) :
    ∃ dec : Decoder (problem b m T), IsMatchingDecoder p h dec :=
  ⟨_, (problem b m T).isMinCost_minCostDecoder _⟩

/-- The probability that the correction of the decoder leaves an error that triggers a detector or
flips the logical operator, for noise of strength `h` in the steps with Hadamard gates and `p` in
the others. -/
noncomputable def logicalFail (p h : ℝ) (dec : Decoder (problem b m T)) : ℝ :=
  dec.failProb ((circuit b m T).depolWeight (strength p h))

/-- The vertices of the boundary `X = 0`. -/
def startVertices (m T : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (range (T + 2) ×ˢ range (m + 1)).image fun a => ((a.1 : ℤ), 0, (a.2 : ℤ))

theorem card_startVertices_le : (startVertices m T).card ≤ (T + 2) * (m + 1) :=
  card_image_le.trans (by simp)

/-- **The failure probability under a summability condition.** Let `ρ` satisfy
`∑ e, 2 √(ε e) / (ρ + 2 √(ε e)) ≤ 1` at every vertex, where `e` ranges over the lines at the vertex
and `ε e` is the bound for the rate of `e`. Then the failure probability decays like `ρ ^ m`. -/
theorem logicalFail_le_of_sum_le {p h : ℝ} (hp : 0 < p) (hp1 : p ≤ 1 / 100) (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : IsMatchingDecoder p h dec) {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ directions b, 2 * √(lineRate b m p h s(u, u + x)) /
      (ρ + 2 * √(lineRate b m p h s(u, u + x))) ≤ 1)
    (hK : ∀ e, ρ + 2 * √(lineRate b m p h e) ≤ K) :
    logicalFail p h dec ≤ ((T + 2) * (m + 1) : ℕ) * (2 ^ 2 * (K * (ρ ^ m / (1 - ρ)))) := by
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ _).trans (hK s(0, 0))
  rw [logicalFail, hdec.1.failProb_eq]
  refine ((matchingGraph b m T).prob_logicalFail_le neg_mem_directions
    (fun μ u v => sub_mem_directions) (fun μ e he => ?_) (fun μ e he => ?_)
    (h := (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))) (by cases b <;> decide)
    (d := m + 1) (fun a ha => le_of_eq ha) (fun b hb => ?_) (by omega) (S := startVertices m T)
    (fun a ha μ e he hae => ?_) hdec
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hh) fun n => ?_)
    (κ := 2) one_le_two (rate_le hp.le hh hm) hρ0 hρ1 hsum hK0 (fun u x _ => hK _)).trans ?_
  · rcases lineRate_of_lab (p := p) (h := h) he with h1 | ⟨x, h1⟩ <;> rw [h1]
    · linarith
    · unfold dirRate
      split_ifs <;> linarith
  · rcases lineRate_of_lab (p := p) (h := h) he with h1 | ⟨x, h1⟩ <;> rw [h1]
    · positivity
    · unfold dirRate
      split_ifs <;> positivity
  · have : b.2.1 = m + 1 := hb
    simp [this]
  · obtain ⟨ht, -, hY⟩ := mem_box_of_lab he hae
    obtain ⟨t, X, Y⟩ := a
    obtain rfl : X = 0 := ha
    simp only at ht hY
    refine mem_image.2 ⟨(t.toNat, Y.toNat), ?_, ?_⟩
    · refine mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩ <;> simp only <;> omega
    · simp only [Prod.mk.injEq, true_and]
      omega
  · unfold strength
    split_ifs <;> linarith
  · rw [Nat.add_sub_cancel]
    have : 0 ≤ 1 - ρ := by linarith
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_startVertices_le) (by positivity)

/-- One term of the summability condition, for a rate `ε ≤ (W ρ / 2) ^ 2`. -/
theorem step_term_le {ε ρ W : ℝ} (hρ : 0 < ρ) (hW : 0 ≤ W) (h : ε ≤ W ^ 2 / 4 * ρ ^ 2) :
    2 * √ε ≤ W * ρ ∧ 2 * √ε / (ρ + 2 * √ε) ≤ W / (1 + W) := by
  have h1 : 2 * √ε ≤ W * ρ := by
    have : √ε ≤ W * ρ / 2 := Real.sqrt_le_iff.2 ⟨by positivity, h.trans_eq (by ring)⟩
    linarith
  have h2 : 0 ≤ √ε := Real.sqrt_nonneg _
  refine ⟨h1, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The summability condition from bounds for the five rates.** Away from the closed sides the
twelve lines at a vertex have the rates of the table. At a closed side one line with the largest
rate is missing, and in the basis `X` two lines have the rate `22 p / 15` in place of
`16 p / 15`. -/
theorem sum_lineRate_le {p h ρ w₁ w₂ w₃ w₄ w₅ : ℝ} {g : ℝ → ℝ} (hg : g 0 = 0) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) (h₁ : g ((52 * p + 20 * h) / 15) ≤ w₁)
    (h₂ : g ((28 * p + 20 * h) / 15) ≤ w₂) (h₃ : g (16 * p / 15) ≤ w₃) (h₄ : g (8 * p / 15) ≤ w₄)
    (h₅ : g (22 * p / 15) ≤ w₅) (hsum : 4 * w₁ + 2 * w₂ + 2 * w₃ + 4 * w₄ ≤ ρ)
    (hsum' : 3 * w₁ + 2 * w₂ + 2 * w₅ + 4 * w₄ ≤ ρ) (u : ℤ × ℤ × ℤ) :
    ∑ x ∈ directions b, g (lineRate b m p h s(u, u + x)) ≤ ρ := by
  have key : ∀ {x : ℤ × ℤ × ℤ} {w : ℝ}, 0 ≤ w → g (dirRate p h x) ≤ w →
      ¬ (b = .X ∧ (u.2.2 = 0 ∨ u.2.2 = m) ∧ (orient b x = (1, 1, 0) ∨ -orient b x = (1, 1, 0))) →
      g (lineRate b m p h s(u, u + orient b x)) ≤ w := by
    intro x w hw hx hc
    rw [lineRate_mk, add_sub_cancel_left, orient_orient, sub_add_cancel_left, ite_eq_right hc]
    split_ifs
    · exact hx
    · rwa [hg]
  have k₁ := (dirRate_space p h).symm ▸ h₁
  have k₂ := (dirRate_time p h).symm ▸ h₁
  have k₃ := (dirRate_row p h).symm ▸ h₂
  have k₄ := (dirRate_rowDiag p h).symm ▸ h₃
  have k₅ := (dirRate_antiDiag p h).symm ▸ h₄
  have k₆ := (dirRate_spaceDiag p h).symm ▸ h₄
  have hn : ∀ {x : ℤ × ℤ × ℤ} {w : ℝ}, g (dirRate p h x) ≤ w → g (dirRate p h (-x)) ≤ w :=
    fun h => by rwa [dirRate_neg]
  rw [sum_directions]
  have a₁ := key hw₁ k₁ (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₁' := key hw₁ (hn k₁) (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₂ := key hw₁ k₂ (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₂' := key hw₁ (hn k₂) (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₃ := key hw₂ k₃ (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₃' := key hw₂ (hn k₃) (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₅ := key hw₄ k₅ (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₅' := key hw₄ (hn k₅) (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₆ := key hw₄ k₆ (by rintro ⟨rfl, -, h⟩; revert h; decide)
  have a₆' := key hw₄ (hn k₆) (by rintro ⟨rfl, -, h⟩; revert h; decide)
  by_cases hu : b = .X ∧ (u.2.2 = 0 ∨ u.2.2 = m)
  swap
  · have a₄ := key hw₃ k₄ fun h => hu ⟨h.1, h.2.1⟩
    have a₄' := key hw₃ (hn k₄) fun h => hu ⟨h.1, h.2.1⟩
    linarith
  obtain ⟨rfl, hu⟩ := hu
  have a₄ : g (lineRate .X m p h s(u, u + orient .X (1, 0, 1))) ≤ w₅ := by
    rw [lineRate_mk, ite_eq_left ⟨rfl, hu, Or.inl (add_sub_cancel_left _ _)⟩]
    exact h₅
  have a₄' : g (lineRate .X m p h s(u, u + orient .X (-(1, 0, 1)))) ≤ w₅ := by
    rw [lineRate_mk, ite_eq_left ⟨rfl, hu, Or.inr (by rw [sub_add_cancel_left]; rfl)⟩]
    exact h₅
  have hout : ∀ x : ℤ × ℤ × ℤ, ¬ (orient .X x = (1, 1, 0) ∨ -orient .X x = (1, 1, 0)) →
      ¬ (0 ≤ u.2.2 + x.2.1 ∧ u.2.2 + x.2.1 ≤ m) →
      g (lineRate .X m p h s(u, u + orient .X x)) = 0 := by
    intro x hx hv
    rw [lineRate_mk, add_sub_cancel_left, sub_add_cancel_left, ite_eq_right fun h => hx h.2.2,
      ite_eq_right fun h => hv h.2, hg]
  rcases hu with hu | hu
  · have := hout (-(0, 1, 0)) (by decide) (by
      rw [hu]
      change ¬ ((0 : ℤ) ≤ 0 + -1 ∧ _)
      omega)
    linarith
  · have := hout (0, 1, 0) (by decide) (by
      rw [hu]
      change ¬ (_ ∧ (m : ℤ) + 1 ≤ m)
      omega)
    linarith

/-- The failure probability from numerical bounds: `N` is the inverse of the threshold, and
`W₁, …, W₅` bound `2 √(ε N / p)` for the five rates `ε`. -/
theorem logicalFail_le_of_bounds {p h N W₁ W₂ W₃ W₄ W₅ : ℝ} (hN : 100 ≤ N) (hp : 0 < p)
    (hpN : p < 1 / N) (hh : 0 ≤ h) (hhp : h ≤ p) (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : IsMatchingDecoder p h dec)
    (hW₀ : 0 ≤ W₁ ∧ 0 ≤ W₂ ∧ 0 ≤ W₃ ∧ 0 ≤ W₄ ∧ 0 ≤ W₅)
    (h₁ : (52 * p + 20 * h) / 15 ≤ W₁ ^ 2 / 4 * (N * p))
    (h₂ : (28 * p + 20 * h) / 15 ≤ W₂ ^ 2 / 4 * (N * p))
    (h₃ : 16 / 15 ≤ W₃ ^ 2 / 4 * N) (h₄ : 8 / 15 ≤ W₄ ^ 2 / 4 * N) (h₅ : 22 / 15 ≤ W₅ ^ 2 / 4 * N)
    (hsum : 4 * (W₁ / (1 + W₁)) + 2 * (W₂ / (1 + W₂)) + 2 * (W₃ / (1 + W₃)) +
      4 * (W₄ / (1 + W₄)) ≤ 1)
    (hsum' : 3 * (W₁ / (1 + W₁)) + 2 * (W₂ / (1 + W₂)) + 2 * (W₅ / (1 + W₅)) +
      4 * (W₄ / (1 + W₄)) ≤ 1)
    (hW : W₁ ≤ 1 / 4 ∧ W₂ ≤ 1 / 4 ∧ W₃ ≤ 1 / 4 ∧ W₄ ≤ 1 / 4 ∧ W₅ ≤ 1 / 4) :
    logicalFail p h dec ≤
      5 * (T + 2) * (m + 1) * √(p * N) ^ (m + 1) / (1 - √(p * N)) := by
  have hN0 : 0 < N := by linarith
  have hpN' : p * N < 1 := (lt_div_iff₀ hN0).1 hpN
  have hp1 : p ≤ 1 / 100 := by nlinarith
  obtain ⟨hW₁, hW₂, hW₃, hW₄, hW₅⟩ := hW₀
  set ρ := √(p * N) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hpN')
  have hρ2 : ρ ^ 2 = N * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have s₁ := step_term_le hρ0 hW₁ (hρ2 ▸ h₁)
  have s₂ := step_term_le hρ0 hW₂ (hρ2 ▸ h₂)
  have s₃ := step_term_le (ε := 16 * p / 15) hρ0 hW₃ (by rw [hρ2]; nlinarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 hW₄ (by rw [hρ2]; nlinarith)
  have s₅ := step_term_le (ε := 22 * p / 15) hρ0 hW₅ (by rw [hρ2]; nlinarith)
  refine (logicalFail_le_of_sum_le hp hp1 hh (hhp.trans hp1) hm hdec hρ0 hρ1 (K := 5 / 4 * ρ)
    (sum_lineRate_le (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity)
      (by positivity) (by positivity) (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 hsum hsum')
    fun e => ?_).trans_eq ?_
  · have key : ∀ {W : ℝ}, W ≤ 1 / 4 → W * ρ ≤ 1 / 4 * ρ :=
      fun h => mul_le_mul_of_nonneg_right h hρ0.le
    induction e with
    | _ u v =>
      rw [lineRate_mk]
      unfold dirRate
      split_ifs
      · linarith [s₅.1, key hW.2.2.2.2]
      · linarith [s₁.1, key hW.1]
      · linarith [s₂.1, key hW.2.1]
      · linarith [s₃.1, key hW.2.2.1]
      · linarith [s₄.1, key hW.2.2.2.1]
      · rw [Real.sqrt_zero]
        linarith
  · push_cast
    ring

/-- **The threshold theorem for Fowler's circuit** (Fowler `1206.0800v2`, for the circuits of his
Fig. 2). Take the surface code of distance `d = m + 1 ≥ 2` and `T + 1` rounds of the printed
eight-step circuit, where every preparation, waiting qubit, gate and measurement fails with
probability `p < 1/980 ≈ 1.02 · 10⁻³`. In both bases `b`, a matching decoder fails with probability
at most `5 (T + 2) d ρ ^ d / (1 - ρ)`, with `ρ = √(980 p) < 1`. Nothing is assumed about the lines
of the matching graph. -/
theorem eightStep_logicalFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p p dec) :
    logicalFail p p dec ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1) / (1 - √(p * 980)) :=
  logicalFail_le_of_bounds (W₁ := 0.13998) (W₂ := 0.11429) (W₃ := 0.06599) (W₄ := 0.04666)
    (W₅ := 0.0774) (by norm_num) hp hp0 hp.le le_rfl hm hdec (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **The threshold theorem for the six-step circuit**, in which the ancillas of the `X`-checks are
prepared in `|+⟩` and measured in the `X` basis. It is the printed circuit with noise-free
Hadamard steps. The threshold is `1/760 ≈ 1.31 · 10⁻³` in both bases. -/
theorem sixStep_logicalFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 760) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p 0 dec) :
    logicalFail p 0 dec ≤
      5 * (T + 2) * (m + 1) * √(p * 760) ^ (m + 1) / (1 - √(p * 760)) :=
  logicalFail_le_of_bounds (W₁ := 0.13508) (W₂ := 0.09912) (W₃ := 0.07493) (W₄ := 0.05299)
    (W₅ := 0.0879) (by norm_num) hp hp0 le_rfl hp.le hm hdec (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end FowlerCircuit
