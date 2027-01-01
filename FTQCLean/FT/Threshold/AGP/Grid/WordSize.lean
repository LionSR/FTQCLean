/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryAdaptive
import FTQCLean.FT.Threshold.AGP.Grid.Word

/-!
# The size of routed circuits with distillation

The number of the locations of a routed circuit with `m` qubits and `r` rounds of distillation is at
most `750 · (241³)^r · m³` (`AGP.Grid.card_routeX_roundsU_le_pow`). A round multiplies the size of
the circuit by at most `241`, and the routed circuit is at most cubic in this size. Conversely, the
routed circuit without distillation has at least `m³` locations, since the preparation of a qubit
takes the time `2m + 1`, during which the qubits prepared before rest
(`AGP.Grid.pow_three_le_card_routeX`).

## Main statements

* `AGP.Grid.card_routeX_roundsU_le_pow`: **routing has polynomial overhead.**
* `AGP.Grid.card_roundsN_le_pow`: the size of the simulation with `l` levels and `r` rounds.
* `AGP.Grid.plainF_adaptF`, `AGP.Grid.starts_adaptF`, `AGP.Grid.size_adaptF_le`: these results apply
  to the circuits of adaptive words (`BS5Fac.adaptF`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Sections 13.4 and 15.2.2.
-/

open Finset
open BS5Compile (CTGate)
open BS5Fac (roundsU FCirc YLoc ALoc isY isA Ctl ctlF ctG wt exT adaptF)
open CRec (ALetter)

namespace BS5Fac

variable {Out : Type}

/-- The size of a circuit with slots: the locations, the qubits and the slots. -/
def FCirc.size (F : FCirc Out) : ℕ := Fintype.card F.L + Fintype.card F.Q + Fintype.card F.S

theorem FCirc.size_distill_le (F : FCirc Out) : F.distill.size ≤ 241 * F.size := by
  have hY : Fintype.card YLoc = 57 := by decide +kernel
  have hA : Fintype.card ALoc = 166 := by decide +kernel
  have h1 : Fintype.card F.distill.L = Fintype.card F.DL := rfl
  have h2 : Fintype.card F.distill.Q = Fintype.card F.DQ := rfl
  have h3 : Fintype.card F.distill.S = Fintype.card (F.DY ⊕ F.DA) := rfl
  rw [FCirc.size, FCirc.size, h1, h2, h3]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hY, hA]
  omega

theorem FCirc.size_rounds_le : ∀ (r : ℕ) (F : FCirc Out),
    (FCirc.rounds r F).size ≤ 241 ^ r * F.size
  | 0, F => (one_mul _).ge
  | r + 1, F => by
    refine (FCirc.size_rounds_le r F.distill).trans
      ((Nat.mul_le_mul_left _ F.size_distill_le).trans_eq ?_)
    ring

end BS5Fac

namespace AGP

namespace Grid

/-! ### The rests during the first preparations -/

section Lower

variable {Q L : Type} [DecidableEq Q] {e : Q → ℕ} {U : List Q} {τ : ℕ} {rk : L → ℕ}

theorem length_route_append (P' : List (L × CSSTower.Op Q)) :
    ∀ (P : List (L × CSSTower.Op Q)) (T : ℕ) (A : Q → Bool),
      (route e U τ rk T A P).length ≤ (route e U τ rk T A (P ++ P')).length
  | [], _, _ => Nat.zero_le _
  | x :: P, T, A => by
    rw [List.cons_append, route, route, List.length_append, List.length_append]
    exact Nat.add_le_add_left (length_route_append P' P _ _) _

/-- **The qubits prepared so far rest** while the next ones are prepared one after the other. -/
theorem le_length_route (hall : ∀ q, q ∈ U) (f : Q → L × CSSTower.Op Q) :
    ∀ (us vs : List Q) (T : ℕ) (A : Q → Bool), (us ++ vs).Nodup → (∀ q ∈ vs, A q = true) →
      (∀ q ∈ us, (f q).2 = .prep q ∨ (f q).2 = .wait q ∧ A q = true) →
      (τ - 1) * (us.length * (2 * vs.length + us.length + 1)) ≤
        2 * (route e U τ rk T A (us.map f)).length
  | [], vs, T, A, _, _, _ => by simp
  | q :: us, vs, T, A, hn, hv, hu => by
    have hA : ∀ q', A q' = true ∨ q' = q → regAfter A (f q).2 q' = true := fun q' h => by
      rcases hu q List.mem_cons_self with h1 | ⟨h1, h2⟩
      · rw [h1]
        change Function.update A q true q' = true
        rw [Function.update_apply]
        split_ifs with h3
        · rfl
        · exact h.resolve_right h3
      · rw [h1]
        exact h.elim id fun h => h ▸ h2
    have hn' : (us ++ q :: vs).Nodup := (List.perm_middle.nodup_iff).mpr hn
    have h1 := le_length_route hall f us (q :: vs) (T + τ) (regAfter A (f q).2) hn'
      (fun q' h => (List.mem_cons.mp h).elim (fun h => hA q' (.inr h))
        fun h => hA q' (.inl (hv q' h)))
      fun q' h => (hu q' (List.mem_cons_of_mem _ h)).imp id fun h2 => ⟨h2.1, hA q' (.inl h2.2)⟩
    have h2 : (τ - 1) * (vs.length + 1) ≤
        (rblk e U τ (rk (f q).1 + 1) T A (f q).1 (f q).2).length := by
      have h3 : vs.length + 1 ≤ (U.filter (regAfter A (f q).2)).length :=
        (List.subperm_of_subset (hn'.sublist (List.sublist_append_right _ _)) fun q' h =>
          List.mem_filter.mpr ⟨hall q', (List.mem_cons.mp h).elim (fun h => hA q' (.inr h))
            fun h => hA q' (.inl (hv q' h))⟩).length_le
      have h4 : (rblk e U τ (rk (f q).1 + 1) T A (f q).1 (f q).2) =
          one e U τ (rk (f q).1 + 1) T A (f q).1 (f q).2 q := by
        rcases hu q List.mem_cons_self with h1 | ⟨h1, -⟩ <;> rw [h1] <;> rfl
      rw [h4, one, List.length_append, length_idle]
      exact (Nat.mul_le_mul_left _ h3).trans (Nat.le_add_left _ _)
    rw [List.map_cons, route, List.length_append]
    calc (τ - 1) * ((q :: us).length * (2 * vs.length + (q :: us).length + 1))
        = 2 * ((τ - 1) * (vs.length + 1)) +
          (τ - 1) * (us.length * (2 * (q :: vs).length + us.length + 1)) := by
          simp only [List.length_cons]
          ring
      _ ≤ _ := by omega

end Lower

/-! ### The sizes -/

section Size

variable {Out : Type} {F : FCirc Out} (hF : F.WF) (hP : PlainF F)

/-- **The circuit starts with one location on every qubit**: a preparation, or a wait on a slot. -/
def Starts (F : FCirc Out) : Prop :=
  ∃ (f : F.Q → F.L × CSSTower.Op F.Q) (P' : List (F.L × CSSTower.Op F.Q)),
    F.prog = (Finset.univ : Finset F.Q).toList.map f ++ P' ∧
      ∀ q, (f q).2 = .prep q ∨ (f q).2 = .wait q ∧ q ∈ Set.range F.sq

/-- **A routed circuit that starts with one location on every qubit has at least `m³` locations**
for its `m` qubits. -/
theorem pow_three_le_card_routeX (hP : PlainF F) (hS : Starts F) :
    Fintype.card F.Q ^ 3 ≤ Fintype.card (routeX (roundsU hF 0)).1.L := by
  obtain ⟨f, P', h0, hf⟩ := hS
  have hf' : ∀ q, (f q).2 = .prep q ∨ (f q).2 = .wait q ∧ isIn (roundsU hF 0) q = true := fun q =>
    (hf q).imp_right fun h => ⟨h.1, by
      obtain ⟨s, rfl⟩ := h.2
      simp only [isIn, decide_eq_true_eq]
      exact fun x hx => hP.2.1 x hx s⟩
  have h1 := le_length_route (e := col (roundsU hF 0)) (U := qbs (roundsU hF 0))
    (τ := clock (roundsU hF 0)) (rk := (roundsU hF 0).rk) (mem_qbs _) f (qbs (roundsU hF 0)) [] 1
    (isIn (roundsU hF 0)) (by simpa using nodup_qbs _) (by simp) fun q _ => hf' q
  have h2 := length_route_append (e := col (roundsU hF 0)) (U := qbs (roundsU hF 0))
    (τ := clock (roundsU hF 0)) (rk := (roundsU hF 0).rk) P' ((qbs (roundsU hF 0)).map f) 1
    (isIn (roundsU hF 0))
  have h3 : Fintype.card (routeX (roundsU hF 0)).1.L = (ents (roundsU hF 0)).length :=
    Fintype.card_fin _
  have h4 : (route (col (roundsU hF 0)) (qbs (roundsU hF 0)) (clock (roundsU hF 0))
      (roundsU hF 0).rk 1 (isIn (roundsU hF 0)) ((qbs (roundsU hF 0)).map f ++ P')).length ≤
        (ents (roundsU hF 0)).length := by
    have e : (roundsU hF 0).C.prog = (qbs (roundsU hF 0)).map f ++ P' := h0
    rw [ents, List.length_append, e]
    exact Nat.le_add_left _ _
  have h5 := h1.trans (Nat.mul_le_mul_left 2 (h2.trans h4))
  have hQ : Fintype.card (roundsU hF 0).C.Q = Fintype.card F.Q := rfl
  rw [length_qbs, clock, hQ, List.length_nil] at h5
  rw [h3]
  generalize Fintype.card F.Q = m at h5 ⊢
  have h6 : (2 * m + 1 - 1) * (m * (2 * 0 + m + 1)) = 2 * (m ^ 3 + m ^ 2) := by
    rw [Nat.add_sub_cancel]
    ring
  rw [h6] at h5
  nlinarith [Nat.zero_le (m ^ 2)]

/-- **Routing has polynomial overhead**: a circuit of the size `5 m` with `r` rounds of distillation
is routed with at most `750 · (241³)^r · m³` locations. -/
theorem card_routeX_roundsU_le_pow {m : ℕ} (hm : F.size ≤ 5 * m) (r : ℕ) :
    Fintype.card (routeX (roundsU hF r)).1.L ≤ 750 * (241 ^ 3) ^ r * m ^ 3 := by
  set W := (FCirc.rounds r F).size
  have h1 : Fintype.card (roundsU hF r).C.L ≤ W := by
    change Fintype.card (FCirc.rounds r F).L ≤ _
    simp only [W, FCirc.size]
    omega
  have h2 : Fintype.card (roundsU hF r).C.Q ≤ W := by
    change Fintype.card (FCirc.rounds r F).Q ≤ _
    simp only [W, FCirc.size]
    omega
  have h3 : W ≤ 241 ^ r * (5 * m) :=
    (FCirc.size_rounds_le r F).trans (Nat.mul_le_mul_left _ hm)
  have h4 : (W + 1) * ((2 * W + 1) * W) ≤ 6 * W ^ 3 := by
    rcases Nat.eq_zero_or_pos W with h | h
    · simp [h]
    · calc (W + 1) * ((2 * W + 1) * W) ≤ (W + W) * ((2 * W + W) * W) := by gcongr <;> exact h
        _ = 6 * W ^ 3 := by ring
  calc Fintype.card (routeX (roundsU hF r)).1.L
      ≤ (W + 1) * ((2 * W + 1) * W) := (card_routeC_le (roundsU hF r)).trans (by gcongr)
    _ ≤ 6 * W ^ 3 := h4
    _ ≤ 6 * (241 ^ r * (5 * m)) ^ 3 := by gcongr
    _ = 750 * (241 ^ 3) ^ r * m ^ 3 := by
        rw [← pow_mul 241 3 r, mul_comm 3 r, pow_mul]
        ring

include hP in
/-- **The number of the locations of the simulation** with `l` levels and `r` rounds of
distillation. -/
theorem card_roundsN_le_pow {m : ℕ} (hm : F.size ≤ 5 * m) (tw : Bool) (r l : ℕ) :
    Fintype.card (lev tw (routeX (roundsU hF r)) l).1.L ≤
      1737 ^ l * (750 * (241 ^ 3) ^ r * m ^ 3) :=
  (card_levA_le (placed_routeC (plain_roundsU hF hP r) tw) l).trans
    (Nat.mul_le_mul_left _ (card_routeX_roundsU_le_pow hF hm r))

end Size

/-! ### The circuits of adaptive words -/

section Adaptive

variable {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ} {Out : Type}

/-- The circuit of a word with a controller starts with one location on every qubit. -/
theorem starts_ctlF (W : (κ → F2) → Fin k → CTGate κ) (τ : κ → ℕ) (out : (κ → F2) → Out) :
    Starts (ctlF W τ out) := by
  refine ⟨_, BS5Fac.ctlTail W τ, rfl, ?_⟩
  rintro (q | p)
  · exact .inl rfl
  · by_cases hp : (isY (W 0 p.1) p.2 || isA (W 0 p.1) p.2) = true
    · exact .inr ⟨ite_eq_left hp, (BS5Fac.inr_mem_range_wsq (W 0) p).mpr hp⟩
    · exact .inl (ite_eq_right hp)

theorem card_Q_ctlF (W : (κ → F2) → Fin k → CTGate κ) (τ : κ → ℕ) (out : (κ → F2) → Out) :
    Fintype.card (ctlF W τ out).Q = Fintype.card κ + k * 3 := by
  change Fintype.card (κ ⊕ Fin k × Fin 3) = _
  simp

theorem size_ctlF_le (W : (κ → F2) → Fin k → CTGate κ) (τ : κ → ℕ) (out : (κ → F2) → Out) :
    (ctlF W τ out).size ≤ 5 * Fintype.card (ctlF W τ out).Q := by
  have h1 : Fintype.card (ctlF W τ out).L =
      (Fintype.card κ + k * 3) + (k * 6 + Fintype.card κ) := by
    change Fintype.card ((κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ)) = _
    simp
  have h3 := Fintype.card_le_of_injective _ (ctlF W τ out).sq_inj
  rw [FCirc.size, h1]
  change Fintype.card (ctlF W τ out).S ≤ _ at h3
  rw [card_Q_ctlF] at h3 ⊢
  omega

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
  {l : List (ALetter ι R)} (rd : (ι → F2) → (R → F2) → Out)

/-- **The circuit of an adaptive word satisfies the condition of the routing.** -/
theorem plainF_adaptF (hl : (l.filterMap ALetter.slot).Nodup) : PlainF (adaptF l rd) :=
  plainF_ctlF (BS5Fac.ctl_exT hl) _

theorem starts_adaptF : Starts (adaptF l rd) := starts_ctlF _ _ _

theorem size_adaptF_le : (adaptF l rd).size ≤ 5 * Fintype.card (adaptF l rd).Q :=
  size_ctlF_le _ _ _

/-- The number of the qubits of the circuit of an adaptive word. -/
theorem card_Q_adaptF_le :
    Fintype.card (adaptF l rd).Q ≤ Fintype.card ι + Fintype.card R + 12 * l.length := by
  refine (card_Q_ctlF _ _ _).trans_le ?_
  have h := BS5Fac.length_exT_le l
  rw [Fintype.card_sum]
  omega

end Adaptive

end Grid

end AGP
