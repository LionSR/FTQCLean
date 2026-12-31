/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DiagonalCircuitPlaced

/-!
# The locations of the error-correction gadget

Each location of `PhaseCodeThreshold.ECLoc` is placed before a step of `DiagCirc.ECQ.steps` and
acts on one or two qubits:
* the preparation of `A i`: before step `0`, on `A i`;
* the preparation of the ancilla of round `r`: before the first step of the round, on `anc r`;
* the `CZ` from the data qubit `dq p` to `anc r`: after it, on `dq p` and `anc r`;
* the measurement of the ancilla of round `r`: before it, on `anc r`;
* the measurement of `D i`: before it, on `D i`.

The phase faults `ECQ.Z ρ 0` of the record theorems are the sums of the `Z` strings of the phase
patterns of the locations placed before each step (`toF2_Z_eq_sum`).
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q] {β : Type} [Fintype β] [DecidableEq β] {n : ℕ}

/-- The `Z` string of a phase pattern at a location on the qubits `q₁ l` and `q₂ l` (when `two l`)
or on the qubit `q₁ l` alone. -/
def zcOf {L : Type*} (q₁ q₂ : L → Q) (two : L → Bool) (l : L) (p : Pat) : Q → Bool :=
  if two l then zstr (q₁ l) (q₂ l) p else zstr (q₁ l) (q₁ l) (p.1, 0)

theorem ite_t {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by simp [h]

theorem ite_f {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := by simp [h]

/-- The offset of a location of a round from its first step. -/
noncomputable def roff : RoundLoc β n → ℕ
  | .inl () => 0
  | .inr (.inl p) => (ords β n).idxOf p + 1
  | .inr (.inr ()) => (ords β n).length

/-- The first qubit of a location of a round. -/
def rq₁ (dq : β × Fin n → Q) (a : Q) : RoundLoc β n → Q
  | .inr (.inl p) => dq p
  | _ => a

/-- The locations of a round on two qubits: the `CZ`s. -/
def rtwo : RoundLoc β n → Bool
  | .inr (.inl _) => true
  | _ => false

theorem zstr_single (a q : Q) (x : F2) : zstr a a (x, 0) q = decide (q = a ∧ x = 1) := by
  simp [zstr]

theorem roff_lt (rl : RoundLoc β n) : roff rl < rlen β n := by
  rcases rl with ⟨⟩ | p | ⟨⟩
  · simp [roff, rlen]
  · simp only [roff, rlen, add_lt_add_iff_right]
    exact List.idxOf_lt_length_of_mem (by simp [ords])
  · simp [roff, rlen]

omit [DecidableEq Q] in
theorem sum_idxOf {M : Type*} [AddCommMonoid M] (g : β × Fin n → M) (j : ℕ) :
    ∑ p, (if (ords β n).idxOf p = j then g p else 0) = ((ords β n)[j]?).elim 0 g := by
  classical
  rcases h : (ords β n)[j]? with _ | p₀
  · refine sum_eq_zero fun p _ => ?_
    have hlt : (ords β n).idxOf p < (ords β n).length :=
      List.idxOf_lt_length_of_mem (by simp [ords])
    rw [List.getElem?_eq_none_iff] at h
    rw [ite_f (by omega)]
  · obtain ⟨hj, hp₀⟩ := List.getElem?_eq_some_iff.mp h
    simp only [Option.elim_some]
    rw [sum_eq_single p₀ (fun p _ hp => ?_) (fun h' => absurd (mem_univ _) h')]
    · rw [ite_t (by rw [← hp₀]; exact (nodup_toList _).idxOf_getElem _ _)]
    · rw [ite_f]
      intro hidx
      apply hp
      rw [← hp₀]
      simp only [← hidx]
      exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem (by simp [ords]))).symm

/-- **The phase faults of a round are the sums of the `Z` strings of its locations.** -/
theorem toF2_roundZ_eq_sum (dq : β × Fin n → Q) (a : Q) (ρ : RoundLoc β n → Pat) (j : ℕ)
    (q : Q) :
    F2.ofBool (roundZ dq a (ords β n) ρ j q) = ∑ rl, if roff rl = j then
      F2.ofBool (zcOf (rq₁ dq a) (fun _ => a) rtwo rl (ρ rl) q) else 0 := by
  classical
  simp only [Fintype.sum_sum_type, Finset.univ_unique, sum_singleton]
  simp only [roundZ, toF2_xor, roff, zcOf, rtwo, rq₁, zstr_single, Bool.false_eq_true,
    ↓reduceIte]
  have hd : (default : Unit) = () := rfl
  rcases j with _ | j
  · have h0 : ∑ x : β × Fin n, (if (ords β n).idxOf x + 1 = 0 then
        F2.ofBool (zstr (dq x) a (ρ (.inr (.inl x))) q) else 0) = 0 :=
      sum_eq_zero fun _ _ => ite_f (by omega)
    rw [h0]
    generalize (ords β n).length = N
    rcases N with _ | N <;> simp [hd, F2.ofBool]
  · have hcz : ∑ p : β × Fin n, (if (ords β n).idxOf p + 1 = j + 1 then
        F2.ofBool (zstr (dq p) a (ρ (.inr (.inl p))) q) else 0) =
        F2.ofBool (((ords β n)[j]?).elim false fun p => decide ((q = dq p ∧ (ρ (.inr (.inl p))).1 =
          1)
          ∨ (q = a ∧ (ρ (.inr (.inl p))).2 = 1))) := by
      simp only [add_left_inj]
      rw [sum_idxOf (fun p => F2.ofBool (zstr (dq p) a (ρ (.inr (.inl p))) q)) j]
      rcases (ords β n)[j]? with _ | p
      · simp [F2.ofBool]
      · simp [zstr, Bool.decide_or]
    rw [hcz]
    generalize (ords β n).length = N
    by_cases hl : N = j + 1
    · subst hl; simp [hd]
    · simp [hl, Ne.symm hl, F2.ofBool]

namespace ECQ

variable {t : ℕ} (E : ECQ Q t)

/-- The step before which a location of the gadget acts. -/
noncomputable def lpos {t : ℕ} : ECLoc t → ℕ
  | .inl _ => 0
  | .inr (.inl (r, rl)) => r * rlen (Fin 2) (2 * t + 1) + roff rl
  | .inr (.inr i) => nR t + i

/-- The first qubit of a location of the gadget. -/
def lq₁ : ECLoc t → Q
  | .inl i => E.A i
  | .inr (.inl (r, rl)) => rq₁ E.dq (E.anc r) rl
  | .inr (.inr i) => E.D i

/-- The second qubit of a location of the gadget (the ancilla of a `CZ`). -/
def lq₂ : ECLoc t → Q
  | .inl i => E.A i
  | .inr (.inl (r, _)) => E.anc r
  | .inr (.inr i) => E.D i

/-- The locations of the gadget on two qubits: the `CZ`s. -/
def ltwo {t : ℕ} : ECLoc t → Bool
  | .inr (.inl (_, rl)) => rtwo rl
  | _ => false

omit [DecidableEq Q] in
theorem lpos_lt (l : ECLoc t) : lpos l < E.steps.length := by
  rw [length_steps]
  rcases l with i | ⟨r, rl⟩ | i
  · simp [lpos]
  · have h1 := roff_lt rl
    have h2 : (r + 1) * rlen (Fin 2) (2 * t + 1) ≤ nR t := Nat.mul_le_mul_right _ r.isLt
    simp only [lpos]
    nlinarith
  · simp only [lpos]; omega

/-- **The phase faults of the gadget are the sums of the `Z` strings of the locations placed
before each step.** -/
theorem toF2_Z_eq_sum (ρ : ECLoc t → Pat) (k : ℕ) (q : Q) :
    F2.ofBool (E.Z ρ 0 k q) = ∑ l, if lpos l = k then
      F2.ofBool (zcOf E.lq₁ E.lq₂ ltwo l (ρ l) q) else 0 := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Z, toF2_xor]
  -- the rounds
  have hR : F2.ofBool (repZ E.dq E.anc (rnd ρ) k q) = ∑ r : Fin (2 * t + 1), ∑ rl,
      if lpos (.inr (.inl (r, rl))) = k then
        F2.ofBool (zcOf E.lq₁ E.lq₂ ltwo (.inr (.inl (r, rl))) (ρ (.inr (.inl (r, rl)))) q)
      else 0 := by
    have hkey : ∀ (r : ℕ) (rl : RoundLoc (Fin 2) (2 * t + 1)),
        r * rlen (Fin 2) (2 * t + 1) + roff rl = k ↔
          r = k / rlen (Fin 2) (2 * t + 1) ∧ roff rl = k % rlen (Fin 2) (2 * t + 1) := by
      intro r rl
      have hR0 : 0 < rlen (Fin 2) (2 * t + 1) := Nat.succ_pos _
      have ho := roff_lt rl
      constructor
      · rintro rfl
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR0, Nat.add_mul_mod_self_right,
          Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho, zero_add]
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2, Nat.mul_comm]
        exact Nat.div_add_mod _ _
    have hzc : ∀ (r : Fin (2 * t + 1)) rl (p : Pat),
        zcOf E.lq₁ E.lq₂ ltwo (.inr (.inl (r, rl))) p =
          zcOf (rq₁ E.dq (E.anc r)) (fun _ => E.anc r) rtwo rl p := fun _ _ _ => rfl
    simp only [hzc, lpos]
    by_cases hk : k / rlen (Fin 2) (2 * t + 1) < 2 * t + 1
    · rw [sum_eq_single ⟨_, hk⟩ (fun r _ hr => sum_eq_zero fun rl _ => by
          rw [ite_f fun h => hr (Fin.ext ((hkey r rl).mp h).1)])
          (fun h => absurd (mem_univ _) h)]
      rw [repZ, toF2_roundZ_eq_sum]
      refine sum_congr rfl fun rl _ => ?_
      have hc : (k / rlen (Fin 2) (2 * t + 1)) * rlen (Fin 2) (2 * t + 1) + roff rl = k ↔
          roff rl = k % rlen (Fin 2) (2 * t + 1) := by
        rw [hkey]; simp
      by_cases h : roff rl = k % rlen (Fin 2) (2 * t + 1)
      · rw [ite_t h, ite_t (hc.mpr h)]
        simp [rnd, hk]
      · rw [ite_f h, ite_f fun h' => h (hc.mp h')]
    · have h0 : rnd ρ (k / rlen (Fin 2) (2 * t + 1)) = fun _ => 0 := by
        funext l; simp [rnd, hk]
      rw [repZ, h0, roundZ_zero_pat]
      symm
      refine sum_eq_zero fun r _ => sum_eq_zero fun rl _ => ?_
      rw [ite_f fun h => hk (((hkey r rl).mp h).1 ▸ r.isLt)]
  -- the preparations
  have hP : F2.ofBool (decide (k = 0 ∧ ∃ i, (q = E.D i ∧ (0 : Fin (2 * t + 1) → F2) i = 1) ∨
      (q = E.A i ∧ (ρ (.inl i)).1 = 1))) = ∑ i, if lpos (.inl i) = k then
        F2.ofBool (zcOf E.lq₁ E.lq₂ ltwo (.inl i) (ρ (.inl i)) q) else 0 := by
    simp only [lpos, zcOf, ltwo, lq₁, Bool.false_eq_true, ↓reduceIte, zstr_single, Pi.zero_apply,
      zero_ne_one, and_false, false_or]
    by_cases hk : k = 0
    · subst hk
      simp only [true_and, ↓reduceIte]
      by_cases hq : ∃ i, q = E.A i
      · obtain ⟨i, rfl⟩ := hq
        rw [sum_eq_single i (fun j _ hj => by simp [E.hA.ne (Ne.symm hj)] ; rfl)
          (fun h => absurd (mem_univ _) h)]
        congr 1
        exact decide_eq_decide.mpr ⟨fun ⟨j, hj, h⟩ => ⟨rfl, by rwa [E.hA hj]⟩, fun h => ⟨i, h⟩⟩
      · push Not at hq
        rw [sum_eq_zero fun j _ => by simp [hq j]; rfl]
        simp [hq, F2.ofBool]
    · simp [hk, Ne.symm hk, F2.ofBool]
  -- the measurements of the data block
  have hM : F2.ofBool (decide (∃ i : Fin (2 * t + 1), k = nR t + i ∧ q = E.D i ∧
      (ρ (.inr (.inr i))).1 = 1)) = ∑ i, if lpos (.inr (.inr i)) = k then
        F2.ofBool (zcOf E.lq₁ E.lq₂ ltwo (.inr (.inr i)) (ρ (.inr (.inr i))) q) else 0 := by
    simp only [lpos, zcOf, ltwo, lq₁, Bool.false_eq_true, ↓reduceIte, zstr_single]
    by_cases hk : ∃ i : Fin (2 * t + 1), nR t + i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [sum_eq_single i (fun j _ hj => by
          rw [ite_f fun h => hj (Fin.ext (by omega))]) (fun h => absurd (mem_univ _) h),
        ite_t rfl]
      congr 1
      refine decide_eq_decide.mpr ⟨fun ⟨j, hj, h⟩ => ?_, fun h => ⟨i, rfl, h⟩⟩
      rwa [show i = j from Fin.ext (by omega)]
    · push Not at hk
      rw [sum_eq_zero fun j _ => ite_f (hk j)]
      simp only [F2.ofBool, decide_eq_true_eq]
      rw [ite_f]
      rintro ⟨j, hj, -⟩
      exact hk j hj.symm
  rw [hR, hP, hM]
  ring

end ECQ

end DiagCirc
