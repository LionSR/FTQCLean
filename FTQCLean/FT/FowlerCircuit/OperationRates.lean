/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LineRates
import FTQCLean.FT.FowlerCircuit.OperationModel

/-!
# Rates of the lines for separate failure probabilities of the operations

This file bounds the rates of the lines of the two matching graphs for the circuit of `1009.3686`,
Fig. 1, when gates, idle steps, measurements and preparations have separate failure probabilities
(`PlanarCode.OpRates`). The bounds are functions of five numbers: `g` for the gates, `i` for the
idle steps, `f` for the final measurements and for the preparations of the data qubits, `s` for the
sum of the probabilities of a wrong projection and of a wrong preparation of an ancilla, and `q` for
the misreports, which are the only errors on the lines over two rounds.

For `g = i = f = s = p` these are the rates of `KindRates.lean` for a failure probability `p` of all
operations.

## Main definitions

* `PlanarCode.OpRates.IsBounded`: bounds `g, i, f, s, q` for the failure probabilities.
* `PlanarCode.zLineRate`, `PlanarCode.xLineRate`: the bounds for the rates of the lines.

## Main results

* `PlanarCode.OpRates.sum_rate_line_le`, `PlanarCode.OpRates.sum_rate_lineX_le`: **the rates of the
  lines between neighbouring times** of the two graphs.
* `PlanarCode.OpRates.sum_rate_longLine_le`, `PlanarCode.OpRates.sum_rate_longLineX_le`: the rates
  of the lines over two rounds.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ}

/-! ### The bounds -/

/-- The numbers `g, i, f, s, q` bound the failure probabilities: `g` for a gate, `i` for an idle
step, `f` for a final measurement and for a preparation, `s` for a wrong projection and a wrong
preparation together, and `q` for a misreport. -/
structure OpRates.IsBounded (e : OpRates) (g i f s q : ℝ) : Prop where
  /-- The gates. -/
  gate_le : e.gate ≤ g
  /-- The idle steps. -/
  idle_le : e.idle ≤ i
  /-- The final measurements. -/
  final_le : e.project + e.misread ≤ f
  /-- The preparations of the data qubits. -/
  prep_le : e.prep ≤ f
  /-- The wrong projections and the preparations of the ancillas. -/
  time_le : e.project + e.prep ≤ s
  /-- The misreports. -/
  misread_le : e.misread ≤ q

/-- The bound for the rate of a line of the matching graph of the `Z`-checks. The second argument
tells whether the line stays in the first or in the last row. -/
noncomputable def zLineRate (g i f s : ℝ) : LineKind → Bool → ℝ
  | .h, false => 16 / 15 * g + max (16 / 15 * g + 2 / 3 * i) f
  | .h, true => 16 / 15 * g + 2 / 3 * i + max (4 / 15 * g + 2 / 3 * i) f
  | .v, _ => 4 / 15 * g + max (4 / 15 * g + 2 / 3 * i) f
  | .s, false => 16 / 15 * g + s
  | .s, true => 4 / 5 * g + 2 / 3 * i + s
  | .hs, _ => 8 / 15 * g
  | .vs, _ => 16 / 15 * g
  | .ds, _ => 8 / 15 * g

/-- The bound for the rate of a line of the matching graph of the `X`-checks. -/
noncomputable def xLineRate (g i f s : ℝ) : LineKind → Bool → ℝ
  | .h, _ => 4 / 15 * g + max (4 / 15 * g + 2 / 3 * i) f
  | .v, _ => 16 / 15 * g + max (16 / 15 * g + 2 / 3 * i) f
  | .s, false => 16 / 15 * g + s
  | .s, true => 4 / 5 * g + 2 / 3 * i + s
  | .hs, false => 16 / 15 * g
  | .hs, true => 4 / 5 * g + 2 / 3 * i
  | .vs, _ => 8 / 15 * g
  | .ds, _ => 8 / 15 * g

/-! ### Sums over the kinds of errors -/

/-- Whether a line at a fixed time is at the time of the preparation. -/
def Line.AtStart : Line m C T → Prop
  | .h _ _ t => t.val = 0
  | .v _ _ t => t.val = 0
  | _ => False

namespace OpRates

variable (e : OpRates) (σ : SinglePauliType)

open Classical in
/-- The rate of an error in terms of its kind. The proposition `P` tells whether the idle step of
the error is the preparation of the data qubits. -/
noncomputable def kindRate (P : Prop) : Kind .nondemolition → ℝ :=
  Sum.elim (fun k => if P then (if k.2 = σ then e.prep else 0) else e.idle / 3)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => e.gate / 15)
      (Sum.elim (fun _ => e.idle / 3) (Sum.elim (fun _ => 0)
        (Sum.elim (fun _ => e.project) fun _ => e.project + e.misread))))))

open Classical in
/-- The total rate of the kinds of errors with given conditions, as in `PlanarCode.kindTotal`. -/
noncomputable def kindTotal (P I A F : Prop) (G : Bool → Fin 4 → Bool → Bool → Prop)
    (R : Bool → Fin 4 → Prop) : ℝ :=
  (if I then (if P then e.prep else 2 * e.idle / 3) else 0) + (if A then e.project else 0) +
    (∑ b : Bool, ∑ k : Fin 4, 4 * ((if G b k true false then e.gate / 15 else 0) +
      (if G b k false true then e.gate / 15 else 0) +
        if G b k true true then e.gate / 15 else 0)) +
    (∑ b : Bool, ∑ k : Fin 4, if R b k then 2 * e.idle / 3 else 0) +
    if F then e.project + e.misread else 0

variable {e} {σ}

theorem kindRate_nonneg (he : e.IsValid) (P : Prop) (k : Kind .nondemolition) :
    0 ≤ e.kindRate σ P k := by
  have h1 := he.gate_nonneg
  have h2 := he.idle_nonneg
  have h3 := he.project_nonneg
  have h4 := he.misread_nonneg
  have h5 := he.prep_nonneg
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [kindRate, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> positivity

open Classical in
theorem sum_kindIn {x : Bool} (hσ : hasPart x (some σ) = true) (P I A F : Prop)
    {G : Bool → Fin 4 → Bool → Bool → Prop} (R : Bool → Fin 4 → Prop)
    (hG : ∀ b k, ¬ G b k false false) :
    ∑ k : Kind .nondemolition, (if KindIn x I A F G R k then e.kindRate σ P k else 0) =
      e.kindTotal P I A F G R := by
  have h1 : ∀ Q : Prop, ∑ τ : SinglePauliType,
      (if Q ∧ hasPart x (some τ) = true then e.idle / 3 else 0) =
        if Q then 2 * e.idle / 3 else 0 := by
    intro Q
    rw [sum_hasPart x fun b => if Q ∧ b = true then e.idle / 3 else 0]
    by_cases hQ : Q
    · simp only [hQ, and_true, ite_true, true_and, Bool.false_eq_true, ite_false, add_zero]
      ring
    · simp [hQ]
  have h1' : ∑ τ : SinglePauliType, (if I ∧ hasPart x (some τ) = true then
      (if P then (if τ = σ then e.prep else 0) else e.idle / 3) else 0) =
        if I then (if P then e.prep else 2 * e.idle / 3) else 0 := by
    by_cases hP : P
    · simp only [hP, ite_true]
      rw [sum_eq_single σ (fun τ _ hτ => by simp [hτ]) (by simp)]
      simp [hσ]
    · simp only [hP, ite_false, h1]
  have h2 : ∀ (b : Bool) (k : Fin 4), ∑ τ : PairError,
      (if G b k (hasPart x τ.val.1) (hasPart x τ.val.2) then e.gate / 15 else 0) =
      4 * ((if G b k true false then e.gate / 15 else 0) +
        (if G b k false true then e.gate / 15 else 0) +
          if G b k true true then e.gate / 15 else 0) := by
    intro b k
    rw [sum_pairError_hasPart x fun u w => if G b k u w then e.gate / 15 else 0]
    simp only [hG, ite_false]
    ring
  have h3 : ∑ k : Kind .nondemolition,
      (if KindIn x I A F G R k then e.kindRate σ P k else 0) =
      (∑ k : Fin 1 × SinglePauliType, if I ∧ hasPart x (some k.2) then
        (if P then (if k.2 = σ then e.prep else 0) else e.idle / 3) else 0) +
      ((∑ _i : Fin 0, if A then 0 else 0) +
      ((∑ k : Fin 0 × SinglePauliType, if A ∧ hasPart x (some k.2) then 0 else 0) +
      ((∑ k : (Bool × Fin 4) × PairError,
        if G k.1.1 k.1.2 (hasPart x k.2.val.1) (hasPart x k.2.val.2) then e.gate / 15 else 0) +
      ((∑ k : (Bool × Fin 4) × SinglePauliType,
        if R k.1.1 k.1.2 ∧ hasPart x (some k.2) then e.idle / 3 else 0) +
      ((∑ k : Fin 0 × SinglePauliType, if A ∧ hasPart x (some k.2) then 0 else 0) +
      ((∑ _u : Unit, if A then e.project else 0) +
        ∑ _u : Unit, if F then e.project + e.misread else 0)))))) := by
    simp only [Fintype.sum_sum_type]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_
      (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)))))) <;>
      exact sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  rw [h3, kindTotal]
  simp only [Fintype.sum_prod_type, h1, h1', h2, univ_unique, sum_singleton, univ_eq_empty,
    sum_empty]
  ring

/-- **The rate of a set of errors from their kinds**, as in `PlanarCode.sum_rate_le_kindTotal`. -/
theorem sum_baseRate_le_kindTotal {x : Bool} (hσ : hasPart x (some σ) = true) (he : e.IsValid)
    {S : Finset (Fault .nondemolition m C T)}
    (hinj : ∀ μ ∈ S, ∀ ν ∈ S, μ.kind = ν.kind → μ = ν) (P I A F : Prop)
    (hP : ∀ r i q τ, Fault.idle r i q τ ∈ S → (r.val = 0 ↔ P))
    {G : Bool → Fin 4 → Bool → Bool → Prop} (R : Bool → Fin 4 → Prop)
    (hG : ∀ b k, ¬ G b k false false) (hS : ∀ μ ∈ S, KindIn x I A F G R μ.kind) :
    ∑ μ ∈ S, e.baseRate σ μ ≤ e.kindTotal P I A F G R := by
  classical
  have h1 : ∑ μ ∈ S, e.baseRate σ μ = ∑ k ∈ S.image Fault.kind, e.kindRate σ P k := by
    rw [sum_image fun μ hμ ν hν h => hinj μ hμ ν hν h]
    refine sum_congr rfl fun μ hμ => ?_
    cases μ with
    | idle r i q τ => simp [baseRate, kindRate, Fault.kind, hP r i q τ hμ]
    | _ => rfl
  rw [h1, ← sum_kindIn hσ P I A F R hG, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => kindRate_nonneg he P k
  intro k hk
  obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hk
  exact mem_filter.2 ⟨mem_univ _, hS μ hμ⟩

open Classical in
/-- The rate of a line is the rate of the errors of the circuit on it and of the preparations of the
ancillas on it. -/
theorem sum_rate_eq {L L' : Type*} [DecidableEq L] [DecidableEq L'] (hp : 0 ≤ e.prep)
    {f : Fault .nondemolition m C T → Option L} {a : Fin T → Anc m C → Option L}
    (ha : ∀ r a₁ a₂ l, a r a₁ = some l → a r a₂ = some l → a₁ = a₂)
    {F : OpFault m C T → Option (L ⊕ L')} (h1 : ∀ μ, F (Sum.inl μ) = (f μ).map Sum.inl)
    (h2 : ∀ b, F (Sum.inr (Sum.inl b)) =
      if h : 0 < T then (a ⟨0, h⟩ b).map Sum.inl else none)
    (h3 : ∀ x l, F (Sum.inr (Sum.inr x)) ≠ some (Sum.inl l)) (l : L) {A : Prop}
    (hA : ∀ r b, a r b = some l → A) :
    ∑ μ with F μ = some (Sum.inl l), e.rate σ μ ≤
      ∑ μ with f μ = some l, e.baseRate σ μ + if A then e.prep else 0 := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h4 : ∀ μ, F (Sum.inl μ) = some (Sum.inl l) ↔ f μ = some l := fun μ => by
    rw [h1]
    cases f μ <;> simp
  have h5 : ∀ (r : Fin T) b, (a r b).map (Sum.inl : L → L ⊕ L') = some (Sum.inl l) ↔
      a r b = some l := fun r b => by cases a r b <;> simp
  refine add_le_add (le_of_eq ?_) ?_
  · rw [sum_filter]
    exact sum_congr rfl fun μ _ => if_congr (h4 μ) rfl rfl
  · rw [sum_eq_zero (s := univ) (f := fun x : Fin T × Anc m C =>
        if F (Sum.inr (Sum.inr x)) = some (Sum.inl l) then e.rate σ (Sum.inr (Sum.inr x)) else 0)
        fun x _ => ite_eq_right (h3 x l), add_zero, ← sum_filter]
    by_cases hT : 0 < T
    · simp only [h2, hT, dite_true, h5, rate]
      by_cases h6 : ∃ b, a ⟨0, hT⟩ b = some l
      · obtain ⟨b, hb⟩ := h6
        have h7 : (univ.filter fun b' => a ⟨0, hT⟩ b' = some l) = {b} := by
          ext b'
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => ha _ _ _ _ h hb, fun h => h ▸ hb⟩
        rw [h7, sum_singleton, ite_eq_left (hA _ b hb)]
      · rw [filter_eq_empty_iff.2 fun b _ hb => h6 ⟨b, hb⟩, sum_empty]
        split_ifs
        exacts [hp, le_rfl]
    · simp only [h2, hT, dite_false, reduceCtorEq, filter_false, sum_empty]
      split_ifs
      exacts [hp, le_rfl]

/-- The four positions of a time. -/
theorem time_cases_start {t : ℕ} (ht : t < T + 1) :
    ((t = 0) = True ∧ (0 < t) = False ∧ (t < T) = True ∧ (t = T) = False) ∨
    ((t = 0) = False ∧ (0 < t) = True ∧ (t < T) = True ∧ (t = T) = False) ∨
    ((t = 0) = False ∧ (0 < t) = True ∧ (t < T) = False ∧ (t = T) = True) ∨
    ((t = 0) = True ∧ (0 < t) = False ∧ (t < T) = False ∧ (t = T) = True) := by
  simp only [eq_iff_iff, iff_true, iff_false]
  omega

variable {g i f s q : ℝ}

/-- The rate of a line of the graph of the `Z`-checks in terms of the kinds of errors on it. -/
theorem sum_rate_line_le_kindTotal (he : e.IsValid) (l : Line m C T) :
    ∑ μ : OpFault m C T with OpFault.line μ = some (Sum.inl l), e.rate .X μ ≤
      e.kindTotal l.AtStart (IdleOn l) (AncOn l) (FinalOn l) (GateOn l) (RestOnZ l) +
        open Classical in if AncOn l then e.prep else 0 := by
  classical
  refine (sum_rate_eq (f := Fault.line) (a := ancLine) he.prep_nonneg
    (fun r a₁ a₂ l h h' => (ancLine_injective h h').2) (fun _ => rfl) (fun _ => rfl)
    (by rintro ⟨r, a | b⟩ l <;> simp [OpFault.line]) l
    (fun r b h => ancOn_of_line h)).trans (add_le_add_left ?_ _)
  refine sum_baseRate_le_kindTotal (x := false) rfl he
    (fun μ hμ ν hν => Fault.eq_of_kind (mem_filter.1 hμ).2 (mem_filter.1 hν).2) _ _ _ _ ?_ _
    (not_gateOn_false l) fun μ hμ => kindIn_of_line (mem_filter.1 hμ).2
  intro r j q τ h
  have h1 := (mem_filter.1 h).2
  simp only [Fault.line, Option.ite_none_right_eq_some, Option.some.injEq] at h1
  rw [← h1.2]
  rcases q with q | q <;> rfl

/-- The rate of a line of the graph of the `X`-checks in terms of the kinds of errors on it. -/
theorem sum_rate_lineX_le_kindTotal (he : e.IsValid) (l : Line C m T) :
    ∑ μ : OpFault m C T with OpFault.lineX μ = some (Sum.inl l), e.rate .Z μ ≤
      e.kindTotal l.AtStart (IdleOn l) (AncOn l) (FinalOn l) (GateOnX l) (RestOnX l) +
        open Classical in if AncOn l then e.prep else 0 := by
  classical
  refine (sum_rate_eq (f := Fault.lineX) (a := ancLineX) he.prep_nonneg
    (fun r a₁ a₂ l h h' => (ancLineX_injective h h').2) (fun _ => rfl) (fun _ => rfl)
    (by rintro ⟨r, a | b⟩ l <;> simp [OpFault.lineX]) l
    (fun r b h => ancOn_of_lineX h)).trans (add_le_add_left ?_ _)
  refine sum_baseRate_le_kindTotal (x := true) rfl he
    (fun μ hμ ν hν => Fault.eq_of_kind_lineX (mem_filter.1 hμ).2 (mem_filter.1 hν).2) _ _ _ _ ?_ _
    (not_gateOnX_false l) fun μ hμ => kindIn_of_lineX (mem_filter.1 hμ).2
  intro r j q τ h
  have h1 := (mem_filter.1 h).2
  simp only [Fault.lineX, Option.ite_none_right_eq_some, Option.some.injEq] at h1
  rw [← h1.2]
  rcases q with q | q <;> rfl

/-- **The rates of the lines of the matching graph of the `Z`-checks**: the bound `zLineRate` for a
line in the interior, and four times this bound for every line. There must be at least two rows of
`Z`-checks. -/
theorem sum_rate_line_le (hm : 1 ≤ m) (he : e.IsValid) (hb : e.IsBounded g i f s q)
    (hi : i ≤ 6 / 5 * g) (l : Line m C T) :
    (Fowler.IsInterior ends IsLeft IsRight l →
      ∑ μ : OpFault m C T with OpFault.line μ = some (Sum.inl l), e.rate .X μ ≤
        zLineRate g i f s l.kind l.extreme) ∧
    ∑ μ : OpFault m C T with OpFault.line μ = some (Sum.inl l), e.rate .X μ ≤
      4 * zLineRate g i f s l.kind l.extreme := by
  have h0 := sum_rate_line_le_kindTotal he l
  obtain ⟨n1, n2, n3, n4, n5, -, -, -, -⟩ := he
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := hb
  have m1 := le_max_left (16 / 15 * g + 2 / 3 * i) f
  have m2 := le_max_right (16 / 15 * g + 2 / 3 * i) f
  have m3 := le_max_left (4 / 15 * g + 2 / 3 * i) f
  have m4 := le_max_right (4 / 15 * g + 2 / 3 * i) f
  simp only [kindTotal, Fintype.sum_bool, Fin.sum_univ_four] at h0
  cases l with
  | h r c t =>
    simp only [Line.AtStart, IdleOn, AncOn, GateOn, RestOnZ, FinalOn, Line.kind,
      Line.extreme] at h0 ⊢
    rcases row_cases hm r.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      rcases time_cases_start t.isLt with ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ |
        ⟨w, x, y, z⟩ <;>
      simp only [a, b, c, d, w, x, y, z, and_self, and_true, and_false, or_true, true_or, or_self,
        decide_true, decide_false, zLineRate, ↓reduceIte] at h0 ⊢ <;>
      exact ⟨fun _ => by linarith, by linarith⟩
  | v r c t =>
    simp only [Line.AtStart, IdleOn, AncOn, GateOn, RestOnZ, FinalOn, Line.kind, zLineRate,
      ↓reduceIte] at h0 ⊢
    rcases time_cases_start t.isLt with ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ |
        ⟨w, x, y, z⟩ <;>
      simp only [w, x, y, z, ↓reduceIte] at h0 <;>
      exact ⟨fun _ => by linarith, by linarith⟩
  | s r c t =>
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, Line.kind, Line.extreme,
      ↓reduceIte] at h0 ⊢
    rcases row_cases hm r.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp only [a, b, c, d, or_true, true_or, or_self, decide_true, decide_false, zLineRate,
        ↓reduceIte] at h0 ⊢ <;>
      exact ⟨fun _ => by linarith, by linarith⟩
  | vs r c t =>
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, Line.kind, zLineRate,
      ↓reduceIte] at h0 ⊢
    exact ⟨fun _ => by linarith, by linarith⟩
  | hs r c t =>
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, ↓reduceIte] at h0
    simp only [Fowler.IsInterior, ends, IsLeft, IsRight, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, Line.kind, zLineRate]
    constructor
    · rintro ⟨h3, -, -, h4⟩
      rw [ite_eq_right h3, ite_eq_right fun h => h4 (by omega)] at h0
      linarith
    · split_ifs at h0 <;> linarith
  | ds r c t =>
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, ↓reduceIte] at h0
    simp only [Fowler.IsInterior, ends, IsLeft, IsRight, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, Line.kind, zLineRate]
    constructor
    · rintro ⟨-, h4, h3, -⟩
      rw [ite_eq_right h3, ite_eq_right fun h => h4 (by omega)] at h0
      linarith
    · split_ifs at h0 <;> linarith

/-- **The rates of the lines of the matching graph of the `X`-checks**: the bound `xLineRate` for a
line in the interior, and four times this bound for every line. There must be at least two columns
of `X`-checks. -/
theorem sum_rate_lineX_le (hC : 1 ≤ C) (he : e.IsValid) (hb : e.IsBounded g i f s q)
    (hi : i ≤ 6 / 5 * g) (l : Line C m T) :
    (Fowler.IsInterior endsX IsLeft IsRight l →
      ∑ μ : OpFault m C T with OpFault.lineX μ = some (Sum.inl l), e.rate .Z μ ≤
        xLineRate g i f s l.kind l.extreme) ∧
    ∑ μ : OpFault m C T with OpFault.lineX μ = some (Sum.inl l), e.rate .Z μ ≤
      4 * xLineRate g i f s l.kind l.extreme := by
  have h0 := sum_rate_lineX_le_kindTotal he l
  obtain ⟨n1, n2, n3, n4, n5, -, -, -, -⟩ := he
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := hb
  have m1 := le_max_left (16 / 15 * g + 2 / 3 * i) f
  have m2 := le_max_right (16 / 15 * g + 2 / 3 * i) f
  have m3 := le_max_left (4 / 15 * g + 2 / 3 * i) f
  have m4 := le_max_right (4 / 15 * g + 2 / 3 * i) f
  simp only [kindTotal, Fintype.sum_bool, Fin.sum_univ_four] at h0
  cases l with
  | h r c t =>
    simp only [Line.AtStart, IdleOn, AncOn, GateOnX, RestOnX, FinalOn, ↓reduceIte] at h0
    simp only [Fowler.IsInterior, endsX, ends, IsLeft, IsRight, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, Line.kind, xLineRate]
    constructor
    · rintro ⟨h3, -, -, -⟩
      rw [ite_eq_right (c := c.val = 0) h3] at h0
      rcases time_cases_start t.isLt with ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ |
          ⟨w, x, y, z⟩ <;>
        simp only [w, x, y, z, ↓reduceIte] at h0 <;> linarith
    · rcases time_cases_start t.isLt with ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ |
          ⟨w, x, y, z⟩ <;>
        simp only [w, x, y, z, ↓reduceIte] at h0 <;> split_ifs at h0 <;> linarith
  | v r c t =>
    simp only [Line.AtStart, IdleOn, AncOn, GateOnX, RestOnX, FinalOn, Line.kind, xLineRate,
      ↓reduceIte] at h0 ⊢
    rcases time_cases_start t.isLt with ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ | ⟨w, x, y, z⟩ |
        ⟨w, x, y, z⟩ <;>
      simp only [w, x, y, z, ↓reduceIte] at h0 <;>
      exact ⟨fun _ => by linarith, by linarith⟩
  | s r c t =>
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, Line.kind, Line.extreme,
      ↓reduceIte] at h0 ⊢
    rcases row_cases hC r.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp only [a, b, c, d, or_true, true_or, or_self, decide_true, decide_false, xLineRate,
        ↓reduceIte] at h0 ⊢ <;>
      exact ⟨fun _ => by linarith, by linarith⟩
  | vs r c t =>
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, Line.kind, xLineRate,
      ↓reduceIte] at h0 ⊢
    exact ⟨fun _ => by linarith, by linarith⟩
  | hs r c t =>
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, ↓reduceIte] at h0
    simp only [Fowler.IsInterior, endsX, ends, IsLeft, IsRight, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, Line.kind, Line.extreme]
    constructor
    · rintro ⟨-, -, -, h4⟩
      rw [ite_eq_right (c := c.val = m) fun h => h4 (by omega)] at h0
      rcases row_cases hC r.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
        simp only [a, b, c, d, or_true, true_or, or_self, decide_true, decide_false, xLineRate,
          ↓reduceIte] at h0 ⊢ <;> linarith
    · rcases row_cases hC r.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
        simp only [a, b, c, d, or_true, true_or, or_self, decide_true, decide_false, xLineRate,
          ↓reduceIte] at h0 ⊢ <;> split_ifs at h0 <;> linarith
  | ds r c t =>
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, Line.kind, xLineRate,
      ↓reduceIte] at h0 ⊢
    exact ⟨fun _ => by linarith, by linarith⟩

/-- The rates of the lines over two rounds in the graph of the `Z`-checks. -/
theorem sum_rate_longLine_le (hq : e.misread ≤ q) (x : LongLine m C T) :
    ∑ μ : OpFault m C T with OpFault.line μ = some (Sum.inr x), e.rate .X μ ≤ q := by
  classical
  have h : (univ.filter fun μ : OpFault m C T => OpFault.line μ = some (Sum.inr x)) =
      {Sum.inr (Sum.inr (x.2, Sum.inr x.1))} := by
    ext μ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    obtain ⟨b, r⟩ := x
    rcases μ with μ | a | ⟨r', a | b'⟩
    · cases h : μ.line <;> simp [OpFault.line, h]
    · simp only [OpFault.line, reduceCtorEq, iff_false, Sum.inr.injEq]
      split_ifs with hT
      · cases ancLine (⟨0, hT⟩ : Fin T) a <;> simp
      · simp
    · simp [OpFault.line]
    · simp [OpFault.line, and_comm]
  rw [h, sum_singleton]
  exact hq

/-- The rates of the lines over two rounds in the graph of the `X`-checks. -/
theorem sum_rate_longLineX_le (hq : e.misread ≤ q) (x : LongLine C m T) :
    ∑ μ : OpFault m C T with OpFault.lineX μ = some (Sum.inr x), e.rate .Z μ ≤ q := by
  classical
  have h : (univ.filter fun μ : OpFault m C T => OpFault.lineX μ = some (Sum.inr x)) =
      {Sum.inr (Sum.inr (x.2, Sum.inl x.1.swap))} := by
    ext μ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    obtain ⟨⟨b₁, b₂⟩, r⟩ := x
    rcases μ with μ | a | ⟨r', ⟨a₁, a₂⟩ | b'⟩
    · cases h : μ.lineX <;> simp [OpFault.lineX, h]
    · simp only [OpFault.lineX, reduceCtorEq, iff_false, Sum.inr.injEq]
      split_ifs with hT
      · cases ancLineX (⟨0, hT⟩ : Fin T) a <;> simp
      · simp
    · simp only [OpFault.lineX, Prod.swap, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq,
        Sum.inl.injEq]
      tauto
    · simp [OpFault.lineX]
  rw [h, sum_singleton]
  exact hq

end OpRates

end PlanarCode
