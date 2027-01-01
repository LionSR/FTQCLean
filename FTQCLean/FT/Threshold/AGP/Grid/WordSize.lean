/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Word

/-!
# The size of routed words with distillation

The number of the locations of a routed word with `r` rounds of distillation is at most
`750 · (241³)^r` times that of the routed word without distillation
(`AGP.Grid.card_routeX_facU_le`).
A round multiplies the size of the circuit by at most `241`, and the routed circuit is at most
cubic in this size. Conversely, the routed word without distillation has at least `m³` locations for
the `m` qubits of the word, since the preparation of a qubit takes the time `2m + 1`, during which
the qubits prepared before rest (`AGP.Grid.pow_three_le_card_routeX`).

## Main statements

* `AGP.Grid.card_routeX_facU_le_pow`: **routing has polynomial overhead.**
* `AGP.Grid.card_wordN_le`: the size of the simulation with `l` levels and `l` rounds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Sections 13.4 and 15.2.2.
-/

open Finset
open BS5Compile (CTGate)
open BS5Fac (facF facU wordF wf_wordF FCirc YLoc ALoc isY isA)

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

variable {n k : ℕ} (g : Fin k → CTGate (Fin n))

/-- **The routed word without distillation has at least `m³` locations** for the `m = n + 3k` qubits
of the word. -/
theorem pow_three_le_card_routeX :
    (n + k * 3) ^ 3 ≤ Fintype.card (routeX (facU g 0)).1.L := by
  have hQ : Fintype.card (facU g 0).C.Q = n + k * 3 := by
    change Fintype.card (Fin n ⊕ Fin k × Fin 3) = _
    simp
  have hin : ∀ q : (facU g 0).C.Q, q ∈ Set.range (wordF g).sq → isIn (facU g 0) q = true := by
    rintro _ ⟨s, rfl⟩
    simp only [isIn, decide_eq_true_eq]
    exact fun x hx => (plainF_wordF g).2.1 x hx s
  obtain ⟨f, h0, hf⟩ : ∃ f : (facU g 0).C.Q → (facU g 0).C.L × CSSTower.Op (facU g 0).C.Q,
      BS5Fac.wprep g = (qbs (facU g 0)).map f ∧ ∀ q, (f q).2 = .prep q ∨
        (f q).2 = .wait q ∧ isIn (facU g 0) q = true := by
    refine ⟨_, rfl, ?_⟩
    rintro (q | p)
    · exact .inl rfl
    · by_cases hp : (isY (g p.1) p.2 || isA (g p.1) p.2) = true
      · exact .inr ⟨ite_eq_left hp, hin _ ((BS5Fac.inr_mem_range_wsq g p).mpr hp)⟩
      · exact .inl (ite_eq_right hp)
  have h1 := le_length_route (e := col (facU g 0)) (U := qbs (facU g 0)) (τ := clock (facU g 0))
    (rk := (facU g 0).rk) (mem_qbs _) f (qbs (facU g 0)) [] 1 (isIn (facU g 0))
    (by simpa using nodup_qbs _) (by simp) fun q _ => hf q
  rw [← h0] at h1
  have h2 := length_route_append (e := col (facU g 0)) (U := qbs (facU g 0))
    (τ := clock (facU g 0)) (rk := (facU g 0).rk)
    ((BS5Compile.progG g ++ BS5Compile.progM).map
      fun x : (Fin k × Fin 6 ⊕ Fin n) × CSSTower.Op (Fin n ⊕ Fin k × Fin 3) =>
        ((.inr x.1, x.2) : (facU g 0).C.L × CSSTower.Op (facU g 0).C.Q))
    (BS5Fac.wprep g) 1 (isIn (facU g 0))
  have h3 : Fintype.card (routeX (facU g 0)).1.L = (ents (facU g 0)).length := Fintype.card_fin _
  have h4 : (route (col (facU g 0)) (qbs (facU g 0)) (clock (facU g 0)) (facU g 0).rk 1
      (isIn (facU g 0)) (facU g 0).C.prog).length ≤ (ents (facU g 0)).length := by
    rw [ents, List.length_append]
    exact Nat.le_add_left _ _
  have h5 := h1.trans (Nat.mul_le_mul_left 2 (h2.trans h4))
  rw [length_qbs, hQ, clock, hQ, List.length_nil] at h5
  rw [h3]
  generalize n + k * 3 = m at h5 ⊢
  have h6 : (2 * m + 1 - 1) * (m * (2 * 0 + m + 1)) = 2 * (m ^ 3 + m ^ 2) := by
    rw [Nat.add_sub_cancel]
    ring
  rw [h6] at h5
  nlinarith [Nat.zero_le (m ^ 2)]

/-- The size of the word. -/
theorem size_wordF_le : (wordF g).size ≤ 5 * (n + k * 3) := by
  have h1 : Fintype.card (wordF g).L = (n + k * 3) + (k * 6 + n) := by
    change Fintype.card ((Fin n ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ Fin n)) = _
    simp
  have h2 : Fintype.card (wordF g).Q = n + k * 3 := by
    change Fintype.card (Fin n ⊕ Fin k × Fin 3) = _
    simp
  have h3 : Fintype.card (wordF g).S ≤ n + k * 3 :=
    h2 ▸ Fintype.card_le_of_injective _ (wordF g).sq_inj
  rw [FCirc.size, h1, h2]
  omega

/-- **Routing has polynomial overhead**: a word of `k` gates on `n` qubits with `r` rounds of
distillation is routed with at most `750 · (241³)^r · (n + 3k)³` locations. -/
theorem card_routeX_facU_le_pow (r : ℕ) :
    Fintype.card (routeX (facU g r)).1.L ≤ 750 * (241 ^ 3) ^ r * (n + k * 3) ^ 3 := by
  set W := (facF g r).size
  have h1 : Fintype.card (facU g r).C.L ≤ W := by
    change Fintype.card (facF g r).L ≤ _
    simp only [W, FCirc.size]
    omega
  have h2 : Fintype.card (facU g r).C.Q ≤ W := by
    change Fintype.card (facF g r).Q ≤ _
    simp only [W, FCirc.size]
    omega
  have h3 : W ≤ 241 ^ r * (5 * (n + k * 3)) :=
    (FCirc.size_rounds_le r (wordF g)).trans (Nat.mul_le_mul_left _ (size_wordF_le g))
  have h4 : (W + 1) * ((2 * W + 1) * W) ≤ 6 * W ^ 3 := by
    rcases Nat.eq_zero_or_pos W with h | h
    · simp [h]
    · calc (W + 1) * ((2 * W + 1) * W) ≤ (W + W) * ((2 * W + W) * W) := by gcongr <;> exact h
        _ = 6 * W ^ 3 := by ring
  calc Fintype.card (routeX (facU g r)).1.L
      ≤ (W + 1) * ((2 * W + 1) * W) := (card_routeC_le (facU g r)).trans (by gcongr)
    _ ≤ 6 * W ^ 3 := h4
    _ ≤ 6 * (241 ^ r * (5 * (n + k * 3))) ^ 3 := by gcongr
    _ = 750 * (241 ^ 3) ^ r * (n + k * 3) ^ 3 := by
        rw [← pow_mul 241 3 r, mul_comm 3 r, pow_mul]
        ring

/-- **The number of the locations of a routed word** with `r` rounds of distillation. -/
theorem card_routeX_facU_le (r : ℕ) :
    Fintype.card (routeX (facU g r)).1.L ≤
      750 * (241 ^ 3) ^ r * Fintype.card (routeX (facU g 0)).1.L :=
  (card_routeX_facU_le_pow g r).trans (Nat.mul_le_mul_left _ (pow_three_le_card_routeX g))

/-- The word has at most as many magic states as the routed word has locations. -/
theorem card_S_le : Fintype.card (wordF g).S ≤ Fintype.card (routeX (facU g 0)).1.L := by
  have h2 : Fintype.card (wordF g).Q = n + k * 3 := by
    change Fintype.card (Fin n ⊕ Fin k × Fin 3) = _
    simp
  calc Fintype.card (wordF g).S ≤ n + k * 3 := h2 ▸ Fintype.card_le_of_injective _ (wordF g).sq_inj
    _ ≤ (n + k * 3) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ _ := pow_three_le_card_routeX g

/-- **The number of the locations of the simulation** with `l` levels and `l` rounds of
distillation. -/
theorem card_wordN_le (tw : Bool) (l : ℕ) :
    Fintype.card (lev tw (routeX (facU g l)) l).1.L ≤
      750 * (1737 * 241 ^ 3) ^ l * Fintype.card (routeX (facU g 0)).1.L := by
  refine (card_levA_le (placed_routeC (plain_facU g l) tw) l).trans
    ((Nat.mul_le_mul_left _ (card_routeX_facU_le g l)).trans_eq ?_)
  rw [mul_pow]
  ac_rfl

end Size

end Grid

end AGP
