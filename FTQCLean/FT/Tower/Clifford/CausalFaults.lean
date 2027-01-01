/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.InputBorn

/-!
# Pauli faults that depend on earlier outcomes

The other files on circuits with feed-forward fix the Pauli faults before the circuit runs. Here
the fault at a location is a function of the outcomes of the locations of smaller rank.

## Main statements

* `MTower.CausalE`: such faults.
* `MTower.sum_causal_recDistI`: the Born probabilities of the records, each with the gates and the
  faults chosen on that record, sum to the trace of the input.
-/

open Matrix Finset
open scoped ComplexOrder

namespace MTower

open CSSTower HTower STower ATower

/-- **Faults that depend on earlier outcomes**: the fault at a location is a function of the
outcomes of the locations of smaller rank. -/
def CausalE {L : Type} (rk : L → ℕ) (E : (L → Bool) → L → Fault) : Prop :=
  ∀ r r' l, (∀ j, rk j < rk l → r j = r' j) → E r l = E r' l

/-- Faults that are fixed in advance are causal. -/
theorem causalE_const {L : Type} (rk : L → ℕ) (F : L → Fault) : CausalE rk fun _ => F :=
  fun _ _ _ _ => rfl

/-- The record of a location depends on the fault and on the branch at that location only. -/
theorem qrec_congr_fault {Q L : Type} [DecidableEq L] (β : L → Bool) {F F' : L → Fault}
    (P : List (L × Op Q)) {m m' : L → Bool} {j : L} (hF : F j = F' j) (hm : m j = m' j) :
    qrec β F P m j = qrec β F' P m' j := by
  have key : ∀ (P : List (L × Op Q)) (r r' : L → Bool), r j = r' j →
      (P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) (F x.1)) r) r) j =
        (P.foldl (fun r x => qupd x.1 x.2 (m' x.1 + flipOf (β x.1) (F' x.1)) r) r') j := by
    intro P
    induction P with
    | nil => exact fun _ _ h => h
    | cons x P ih =>
      intro r r' h
      refine ih _ _ ?_
      obtain ⟨l, op⟩ := x
      by_cases hl : l = j
      · subst hl
        cases op <;> simp [qupd, h, hF, hm]
      · cases op <;> simp [qupd, h, Function.update_of_ne (Ne.symm hl)]
  exact key P 0 0 rfl

section Chain

variable {Out : Type} (C : STower.Circuit Out) (had ph : (C.L → Bool) → C.L → Bool)
  (E : (C.L → Bool) → C.L → Fault) {rk : C.L → ℕ}

theorem existsUnique_record (hE : CausalE rk E) (m : C.L → Bool) :
    ∃! r, C.qrecord (E r) m = r :=
  existsUnique_fix rk (fun r => C.qrecord (E r) m) fun r r' j h =>
    qrec_congr_fault _ _ (hE r r' j h) rfl

/-- The record of the branch `m`, if the faults depend on the record. -/
noncomputable def cRec (hE : CausalE rk E) (m : C.L → Bool) : C.L → Bool :=
  (existsUnique_record C E hE m).choose

variable {E}

theorem cRec_eq_iff (hE : CausalE rk E) (m r : C.L → Bool) :
    C.qrecord (E r) m = r ↔ r = cRec C E hE m :=
  ⟨fun h => (existsUnique_record C E hE m).choose_spec.2 r h, fun h => by
    rw [h]; exact (existsUnique_record C E hE m).choose_spec.1⟩

/-- The branch at a location is not seen in the records of the other locations up to its rank. -/
theorem cRec_update (hE : CausalE rk E) (m : C.L → Bool) (l : C.L) (b : Bool) :
    ∀ n, ∀ j, rk j = n → rk j ≤ rk l → j ≠ l →
      cRec C E hE (Function.update m l b) j = cRec C E hE m j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hn hj hjl
    have h1 := fun m => (cRec_eq_iff C hE m _).2 rfl
    rw [← h1 (Function.update m l b), ← h1 m]
    refine qrec_congr_fault _ _ (hE _ _ _ fun i hi => ?_) (Function.update_of_ne hjl _ _)
    exact ih (rk i) (hn ▸ hi) i rfl (hi.le.trans hj) fun h => absurd hj (not_le.2 (h ▸ hi))

theorem skprod_congr_all {Q L : Type} [Fintype Q] [DecidableEq Q] (β : L → Bool)
    {had ph had' ph' : L → Bool} (dg : L → Bool) {F F' : L → Fault} (P : List (L × Op Q))
    {m m' : L → Bool} (h : ∀ x ∈ P, had x.1 = had' x.1 ∧ ph x.1 = ph' x.1 ∧ F x.1 = F' x.1 ∧
      m x.1 = m' x.1) :
    skprod β had ph dg F P m = skprod β had' ph' dg F' P m' := by
  unfold skprod
  refine foldl_congr_mem (fun x hx M => ?_) 1
  rw [(h x hx).1, (h x hx).2.1, (h x hx).2.2.1, (h x hx).2.2.2]

/-- The adaptive Kraus operator of the first `n` locations on the branch `m`. -/
noncomputable def cKraus (hE : CausalE rk E) (n : ℕ) (m : C.L → Bool) :
    Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  skprod C.basis (had (cRec C E hE m)) (ph (cRec C E hE m)) C.dg (E (cRec C E hE m))
    (C.prog.take n) m

theorem chain_takeE (hc : Causal C had ph rk) (hE : CausalE rk E)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) : ∀ n ≤ C.prog.length,
      (∑ m, trace (cKraus C had ph hE n m * ρ * (cKraus C had ph hE n m)ᴴ)) * 2 ^ n =
        2 ^ Fintype.card C.L * trace ρ
  | 0, _ => by
    simp only [cKraus, List.take_zero, pow_zero, mul_one, skprod, List.foldl_nil, Matrix.one_mul,
      conjTranspose_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rfl
  | n + 1, hn => by
    have hlt : n < C.prog.length := hn
    have ih := chain_takeE hc hE ρ n hlt.le
    set x := C.prog[n] with hx
    have htake : C.prog.take (n + 1) = C.prog.take n ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    have hpre : ∀ y ∈ C.prog.take n, rk y.1 ≤ rk x.1 ∧ y.1 ≠ x.1 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_take] at hi
      have hi' : i < n := lt_of_lt_of_le hi (min_le_left _ _)
      rw [List.getElem_take, hx]
      refine ⟨List.pairwise_iff_getElem.mp hc.sorted i n (by omega) hlt hi', fun he => ?_⟩
      have := (List.Nodup.getElem_inj_iff (l := C.prog.map Prod.fst) C.nodup
        (i := i) (j := n) (hi := by simp; omega) (hj := by simp; omega)).mp
        (by simpa using he)
      omega
    have hR : ∀ m b l, rk l ≤ rk x.1 → ∀ j, rk j < rk l →
        cRec C E hE (Function.update m x.1 b) j = cRec C E hE m j := fun m b l hl j hj =>
      cRec_update C hE m x.1 b _ j rfl (hj.le.trans hl) fun h =>
        absurd hl (not_le.2 (h ▸ hj))
    have hK : ∀ m b, cKraus C had ph hE n (Function.update m x.1 b) = cKraus C had ph hE n m :=
      fun m b => skprod_congr_all _ _ _ fun y hy => by
        have h1 := hR m b y.1 (hpre y hy).1
        exact ⟨(hc.flags _ _ _ h1).1, (hc.flags _ _ _ h1).2, hE _ _ _ h1,
          Function.update_of_ne (hpre y hy).2 _ _⟩
    have hS : ∀ m, cKraus C had ph hE (n + 1) m = skraus (C.basis x.1) (had (cRec C E hE m) x.1)
        (ph (cRec C E hE m) x.1) (C.dg x.1) x.2 (E (cRec C E hE m) x.1) (m x.1) *
          cKraus C had ph hE n m := fun m => by
      rw [cKraus, htake, skprod_snoc]
      rfl
    set G : (C.L → Bool) → ℂ := fun m =>
      trace (cKraus C had ph hE (n + 1) m * ρ * (cKraus C had ph hE (n + 1) m)ᴴ) with hG
    have hstep : ∀ m : C.L → Bool, ∑ b : Bool, G (Function.update m x.1 b) =
        trace (cKraus C had ph hE n m * ρ * (cKraus C had ph hE n m)ᴴ) := by
      intro m
      have h1 := fun b => hR m b x.1 le_rfl
      simp only [hG, hS, Function.update_self, hK, (hc.flags _ _ _ (h1 _)).1,
        (hc.flags _ _ _ (h1 _)).2, hE _ _ _ (h1 _)]
      rw [← sum_trace_skraus C (C.basis x.1) (had (cRec C E hE m) x.1)
        (ph (cRec C E hE m) x.1) (C.dg x.1) x.2 (E (cRec C E hE m) x.1)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h2 : ∑ m, ∑ b : Bool, G (Function.update m x.1 b) = 2 * ∑ m, G m := by
      have := sum_update_bool x.1 (fun m => (G m).re)
      have hi := sum_update_bool x.1 (fun m => (G m).im)
      apply Complex.ext
      · simpa [Complex.re_sum] using this
      · simpa [Complex.im_sum] using hi
    simp only [hstep] at h2
    rw [← ih, h2, pow_succ]
    ring

/-- **The Born rule with feed-forward and with faults that depend on earlier outcomes**: the Born
probabilities of the records, each computed with the gates and the faults chosen on that record,
sum to the trace of the input. -/
theorem sum_causal_recDistI {Out' : Type} (hc : Causal C had ph rk) (hE : CausalE rk E)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (ro : (C.L → Bool) → Out') :
    ∑ r, recDistI (reflag C (had r) (ph r) ro) ρ (E r) r = (trace ρ).re := by
  have e1 : ∀ r, recDistI (reflag C (had r) (ph r) ro) ρ (E r) r = ∑ m : C.L → Bool,
      if C.qrecord (E r) m = r then (trace (skprod C.basis (had r) (ph r) C.dg (E r) C.prog m * ρ *
        (skprod C.basis (had r) (ph r) C.dg (E r) C.prog m)ᴴ)).re else 0 := fun r => rfl
  simp only [e1, cRec_eq_iff C hE]
  rw [Finset.sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  have h := chain_takeE C had ph hc hE ρ C.prog.length le_rfl
  simp only [cKraus, List.take_length] at h
  rw [CSSTower.Circuit.length_prog] at h
  have hp : (2 : ℂ) ^ Fintype.card C.L ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [mul_comm] at h
  rw [← Complex.re_sum, mul_left_cancel₀ hp h]

end Chain

end MTower
