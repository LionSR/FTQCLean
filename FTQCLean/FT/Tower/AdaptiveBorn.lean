/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseThreshold

/-!
# Clifford circuits with classical feed-forward: the Born rule

The Clifford circuits of `FTQCLean.FT.Tower.PhaseCircuit` apply a fixed sequence of gates. A
gate that depends on earlier measurement outcomes (*classical feed-forward*), such as the
classically controlled `S̄` correction of the magic-state injection of `T̄` (Gottesman,
Section 13.2), is outside that class. This file sets up the Born rule of circuits whose Hadamard
and phase flags are functions of the record of the earlier measurements, and proves the two facts
the threshold theorem of `FTQCLean.FT.Tower.AdaptiveThreshold` needs about them.

## The model

* `ATower.reflag C had ph ro`: the circuit `C` with its Hadamard and phase flags replaced by
  `had`, `ph` and its readout by `ro` (same qubits, locations, program, bases).
* An *adaptive* circuit is a circuit `C` together with flag families `had ph : (C.L → Bool) →
  C.L → Bool`: on the record `ρ` the location `s` is a Hadamard (phase) gate when `had ρ s`
  (`ph ρ s`). The flags are *causal* for a rank `rk : C.L → ℕ` along which the program is sorted
  (`ATower.Causal`): the flags of `s` depend only on the records of the locations of smaller
  rank, all of which come before `s`. The Born probability of the record `ρ` is that of the
  circuit `reflag C (had ρ) (ph ρ)` at `ρ`: the branch of `ρ` applies exactly the gates chosen by
  the controller that has seen `ρ`.

## Main statements

* `ATower.sum_skraus_conj`: every location is trace preserving, `∑ₘ Kₘᴴ Kₘ = 1`.
* `ATower.sum_adaptive_recDist` (**the Born rule of a circuit with causal feed-forward is a
  probability distribution**): `∑ ρ, (reflag C (had ρ) (ph ρ) _).recDist F ρ = 1` for every
  Pauli fault pattern `F`.
* `ATower.existsUnique_fix`: a strictly causal map on records has exactly one fixed point (the
  record decoded by a controller that decodes and acts in time order).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3 (the Born rule), 10.1 (locations), 13.2 (classically controlled
corrections).
-/

open Matrix Finset

namespace ATower

open CSSTower HTower STower

/-! ### Replacing the flags of a circuit -/

section Reflag

variable {Out Out' : Type}

/-- **The circuit `C` with its Hadamard and phase flags replaced by `had`, `ph`** and its readout
by `ro`; the qubits, locations, program, bases and dagger flags are those of `C`. -/
abbrev reflag (C : STower.Circuit Out) (had ph : C.L → Bool) (ro : (C.L → Bool) → Out') :
    STower.Circuit Out' where
  Q := C.Q
  L := C.L
  prog := C.prog
  nodup := C.nodup
  complete := C.complete
  basis := C.basis
  readout := ro
  had := had
  ph := ph
  dg := C.dg

theorem reflag_recDist (C : STower.Circuit Out) (had ph : C.L → Bool) (ro : (C.L → Bool) → Out')
    (F : C.L → Fault) (r : C.L → Bool) :
    (reflag C had ph ro).recDist F r = ∑ m, if C.qrecord F m = r then
      ∑ u, Complex.normSq (skprod C.basis had ph C.dg F C.prog m u 0) else 0 := rfl

end Reflag

/-! ### Every location is trace preserving -/

section TP

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem pmat4_zero : pmat4 ((0, 0, 0) : PV Q) = 1 := by
  rw [pmat4]
  simp only [AddChar.map_zero_eq_one, one_smul]
  rw [show toF (0 : Q → Bool) = 0 from funext fun _ => rfl, pmat]
  exact map_one _

/-- **Every location is trace preserving**: `∑ₘ Kₘᴴ Kₘ = 1`, for every flag and Pauli fault. -/
theorem sum_skraus_conj (β h p d : Bool) (op : Op Q) (f : Fault) :
    ∑ m : Bool, (skraus β h p d op f m)ᴴ * skraus β h p d op f m = 1 := by
  have h1 := skraus_heis β h p d false op f ((0, 0, 0) : PV Q)
  rw [sstep_fault, sstep_zero_one] at h1
  have hf : fsgn β false op f (false, (0 : Q → Bool), 0) = false := by
    simp [fsgn]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul, pmat4_zero,
    Matrix.mul_one] at h1
  rw [h1, hf]
  simp [addPh, pmatO, pmat4_zero, sgn4]

/-- The squared norm of `A v` is `⟨v, Aᴴ A v⟩`. -/
theorem sum_normSq_mulVec {n : Type} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) :
    ((∑ u, Complex.normSq ((A *ᵥ v) u) : ℝ) : ℂ) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  have e : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  push_cast
  simp only [e]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rfl

/-- **A location preserves the norm**, summed over its outcomes. -/
theorem sum_normSq_skraus (β h p d : Bool) (op : Op Q) (f : Fault) (v : (Q → F2) → ℂ) :
    ∑ m : Bool, ∑ u, Complex.normSq ((skraus β h p d op f m *ᵥ v) u) =
      ∑ u, Complex.normSq (v u) := by
  apply Complex.ofReal_injective
  have h := sum_normSq_mulVec (1 : Matrix (Q → F2) (Q → F2) ℂ) v
  simp only [Matrix.one_mulVec, conjTranspose_one, Matrix.mul_one] at h
  rw [h, Complex.ofReal_sum]
  simp only [sum_normSq_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, sum_skraus_conj, Matrix.one_mulVec]

end TP

/-! ### The record of a branch is read location by location -/

section Record

variable {Q L : Type} [DecidableEq L]

theorem qrec_foldl_congr (β : L → Bool) (F : L → Fault) {m m' : L → Bool} {j : L} :
    ∀ (P : List (L × Op Q)) (r r' : L → Bool), m j = m' j → r j = r' j →
      (P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) (F x.1)) r) r) j =
        (P.foldl (fun r x => qupd x.1 x.2 (m' x.1 + flipOf (β x.1) (F x.1)) r) r') j
  | [], _, _, _, h => h
  | x :: P, r, r', hm, h => by
    simp only [List.foldl_cons]
    refine qrec_foldl_congr β F P _ _ hm ?_
    obtain ⟨l, op⟩ := x
    cases op with
    | meas q =>
      simp only [qupd]
      by_cases hl : j = l
      · subst hl; simp [hm]
      · simp [Function.update_of_ne hl, h]
    | _ => exact h

/-- **The record at `j` depends only on the branch at `j`.** -/
theorem qrec_congr (β : L → Bool) (F : L → Fault) (P : List (L × Op Q)) {m m' : L → Bool}
    {j : L} (hm : m j = m' j) : qrec β F P m j = qrec β F P m' j :=
  qrec_foldl_congr β F P 0 0 hm rfl

end Record

/-! ### Causal feed-forward and the Born rule -/

section Chain

variable {Out : Type}

/-- **Causal flags**: the program is sorted by the rank `rk`, and the flags of every location
depend only on the records of the locations of smaller rank. -/
structure Causal (C : STower.Circuit Out) (had ph : (C.L → Bool) → C.L → Bool) (rk : C.L → ℕ) :
    Prop where
  sorted : C.prog.Pairwise fun x y => rk x.1 ≤ rk y.1
  flags : ∀ ρ ρ' s, (∀ j, rk j < rk s → ρ j = ρ' j) → had ρ s = had ρ' s ∧ ph ρ s = ph ρ' s

theorem skprod_congr_flags {Q L : Type} [Fintype Q] [DecidableEq Q] (β : L → Bool)
    {had ph had' ph' : L → Bool} (dg : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    (m : L → Bool) (h : ∀ x ∈ P, had x.1 = had' x.1 ∧ ph x.1 = ph' x.1) :
    skprod β had ph dg F P m = skprod β had' ph' dg F P m := by
  unfold skprod
  refine foldl_congr_mem (fun x hx M => ?_) 1
  rw [(h x hx).1, (h x hx).2]

theorem sum_update_bool {L : Type} [Fintype L] [DecidableEq L] (l : L) (g : (L → Bool) → ℝ) :
    ∑ m, ∑ b : Bool, g (Function.update m l b) = 2 * ∑ m, g m := by
  let e : (L → Bool) ≃ (L → Bool) :=
    ⟨fun m => Function.update m l (!m l), fun m => Function.update m l (!m l),
      fun m => by funext j; by_cases hj : j = l <;> simp [Function.update, hj],
      fun m => by funext j; by_cases hj : j = l <;> simp [Function.update, hj]⟩
  have h1 : ∀ m, ∑ b : Bool, g (Function.update m l b) = g m + g (e m) := by
    intro m
    rw [Fintype.sum_bool]
    cases hm : m l
    · simp only [e, Equiv.coe_fn_mk, hm, Bool.not_false]
      rw [show Function.update m l false = m from by rw [← hm]; exact Function.update_eq_self l m]
      ring
    · simp only [e, Equiv.coe_fn_mk, hm, Bool.not_true]
      rw [show Function.update m l true = m from by rw [← hm]; exact Function.update_eq_self l m]
  simp only [h1, Finset.sum_add_distrib]
  rw [Equiv.sum_comp e g]
  ring

variable (C : STower.Circuit Out) (had ph : (C.L → Bool) → C.L → Bool)

/-- The column of `|0…0⟩` of a matrix: the image of `|0…0⟩`. -/
def col0 {n : Type} [Zero n] (M : Matrix n n ℂ) : n → ℂ := fun w => M w 0

/-- **Causality along the program**: neither the adaptive Kraus operator of the first `n` locations
nor the flags of the next one depend on the branch chosen at that location. -/
theorem Causal.update_getElem {C : STower.Circuit Out} {had ph : (C.L → Bool) → C.L → Bool}
    {rk : C.L → ℕ} (hc : Causal C had ph rk) (F : C.L → Fault) {n : ℕ} (hlt : n < C.prog.length)
    {x : C.L × Op C.Q} (hx : x = C.prog[n]) (m : C.L → Bool) (b : Bool) :
    skprod C.basis (had (C.qrecord F (Function.update m x.1 b)))
        (ph (C.qrecord F (Function.update m x.1 b))) C.dg F (C.prog.take n)
        (Function.update m x.1 b) =
      skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F (C.prog.take n) m ∧
    had (C.qrecord F (Function.update m x.1 b)) x.1 =
      had (C.qrecord F m) x.1 ∧
    ph (C.qrecord F (Function.update m x.1 b)) x.1 =
      ph (C.qrecord F m) x.1 := by
  -- the labels of the prefix come before `x`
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
  constructor
  · have hnot : x.1 ∉ (C.prog.take n).map Prod.fst := by
      intro hm
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      exact (hpre y hy).2 he
    rw [skprod_update _ _ _ _ _ hnot]
    refine skprod_congr_flags _ _ _ _ _ fun y hy => hc.flags _ _ _ fun j hj => ?_
    refine qrec_congr _ _ _ ?_
    rw [Function.update_of_ne]
    rintro rfl
    exact absurd (hpre y hy).1 (by omega)
  · refine hc.flags _ _ _ fun j hj => qrec_congr _ _ _ ?_
    rw [Function.update_of_ne]
    rintro rfl
    exact lt_irrefl _ hj

/-- **The chain rule**: summed over all branches, the squared norms of the adaptive Kraus
operators of the first `n` locations make `2 ^ (|L| - n)`. -/
theorem chain_take (F : C.L → Fault) (rk : C.L → ℕ) (hc : Causal C had ph rk) :
    ∀ n ≤ C.prog.length,
      (∑ m, ∑ u, Complex.normSq (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg
        F (C.prog.take n) m u 0)) * 2 ^ n = 2 ^ Fintype.card C.L
  | 0, _ => by
    simp only [List.take_zero, pow_zero, mul_one]
    have : ∀ m : C.L → Bool, ∑ u, Complex.normSq
        (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F
          ([] : List (C.L × Op C.Q)) m u 0) = 1 := by
      intro m
      simp only [skprod, List.foldl_nil]
      rw [Finset.sum_eq_single 0 (fun u _ hu => by simp [Matrix.one_apply_ne hu]) (by simp)]
      simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    push_cast
    rfl
  | n + 1, hn => by
    have hlt : n < C.prog.length := hn
    have ih := chain_take F rk hc n hlt.le
    set x := C.prog[n] with hx
    have htake : C.prog.take (n + 1) = C.prog.take n ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    -- neither the Kraus operator of the prefix nor the flags of `x` see the branch at `x`
    have hK := fun m b => (hc.update_getElem F hlt hx m b).1
    have hX := fun m b => (hc.update_getElem F hlt hx m b).2
    have hstep : ∀ m : C.L → Bool,
        ∑ b : Bool, ∑ u, Complex.normSq (skprod C.basis
          (had (C.qrecord F (Function.update m x.1 b)))
          (ph (C.qrecord F (Function.update m x.1 b))) C.dg F (C.prog.take (n + 1))
          (Function.update m x.1 b) u 0) =
        ∑ u, Complex.normSq (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F
          (C.prog.take n) m u 0) := by
      intro m
      rw [htake]
      simp only [skprod_snoc, Function.update_self, hK, (hX _ _).1, (hX _ _).2]
      have := sum_normSq_skraus (C.basis x.1) (had (C.qrecord F m) x.1)
        (ph (C.qrecord F m) x.1) (C.dg x.1) x.2 (F x.1)
        (col0 (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F
          (C.prog.take n) m))
      simpa only [col0, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
    have h2 := sum_update_bool x.1 (fun m => ∑ u, Complex.normSq (skprod C.basis
      (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F (C.prog.take (n + 1)) m u 0))
    simp only [hstep] at h2
    rw [← ih, h2, pow_succ]
    ring

theorem length_prog_eq_card (C : STower.Circuit Out) : C.prog.length = Fintype.card C.L := by
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup C.nodup]
  congr 1
  ext l
  simpa using C.complete l

variable {Out' : Type}

/-- **The Born rule of a circuit with causal feed-forward is a probability distribution**: if the
Hadamard and phase flags of every location are functions of the records of the locations of
smaller rank, then the Born probabilities of the records, each computed with the gates chosen on
that record, sum to one, for every Pauli fault pattern. -/
theorem sum_adaptive_recDist (F : C.L → Fault) (rk : C.L → ℕ) (hc : Causal C had ph rk)
    (ro : (C.L → Bool) → Out') :
    ∑ ρ, (reflag C (had ρ) (ph ρ) ro).recDist F ρ = 1 := by
  simp only [reflag_recDist]
  rw [Finset.sum_comm]
  have e : ∀ m : C.L → Bool, (∑ ρ, if C.qrecord F m = ρ then ∑ u, Complex.normSq
      (skprod C.basis (had ρ) (ph ρ) C.dg F C.prog m u 0) else 0) =
      ∑ u, Complex.normSq (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F
        C.prog m u 0) := fun m => by
    rw [Finset.sum_eq_single (C.qrecord F m) (fun ρ _ hρ => by simp [Ne.symm hρ]) (by simp)]
    simp
  simp only [e]
  have h := chain_take C had ph F rk hc C.prog.length le_rfl
  rw [List.take_length, length_prog_eq_card] at h
  have hp : (0 : ℝ) < 2 ^ Fintype.card C.L := by positivity
  exact (mul_eq_right₀ hp.ne').mp h

end Chain

/-! ### Controllers that decode in time order -/

section Fix

variable {L : Type} [Finite L]

/-- **A causal map has exactly one fixed point**: if the value `Φ y i` depends only on the values
`y j` at the indices of strictly smaller rank, then `Φ y = y` has exactly one solution. -/
theorem existsUnique_fix_of_rank {ι Y : Type*} [Finite ι] [Nonempty Y] (rk : ι → ℕ)
    (Φ : (ι → Y) → ι → Y) (h : ∀ y y' i, (∀ j, rk j < rk i → y j = y' j) → Φ y i = Φ y' i) :
    ∃! y, Φ y = y := by
  have := Fintype.ofFinite ι
  set y₀ : ι → Y := fun _ => Classical.arbitrary Y
  -- the iterates are fixed on the indices of rank below `n` after `n` steps
  have key : ∀ n : ℕ, ∀ i, rk i < n → Φ (Φ^[n] y₀) i = (Φ^[n] y₀) i := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      exact h _ _ i fun j hj => ih j (by omega)
  set s := Φ^[Finset.univ.sup rk + 1] y₀
  have hs : Φ s = s := funext fun i => key _ i
    (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  refine ⟨s, hs, fun y hy => ?_⟩
  -- two fixed points agree, by strong induction on the rank
  have : ∀ n, ∀ i, rk i = n → y i = s i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      rw [← hy, ← hs]
      exact h _ _ i fun j hj => ih (rk j) (hi ▸ hj) j rfl
  exact funext fun i => this _ i rfl

/-- **A strictly causal map on records has exactly one fixed point**: if the value of `Φ r` at
`j` depends only on the values of `r` at the labels of smaller rank, then `Φ r = r` has exactly
one solution (the record decoded by a controller acting in the order of the ranks). -/
theorem existsUnique_fix (rk : L → ℕ) (Φ : (L → Bool) → L → Bool)
    (h : ∀ r r' j, (∀ i, rk i < rk j → r i = r' i) → Φ r j = Φ r' j) : ∃! r, Φ r = r :=
  existsUnique_fix_of_rank rk Φ h

end Fix

end ATower
