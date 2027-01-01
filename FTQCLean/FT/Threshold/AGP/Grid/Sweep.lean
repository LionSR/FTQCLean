/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Compile
import FTQCLean.FT.Tower.CSS.Circuits.PauliLocality

/-!
# Linear functions of the run of a gadget

A gadget is a list of locations of AGP (`AGP.Op`) on local qubits `0, 1, …`, placed on the qubits
of a CSS circuit by an injective map. In one picture (`CSSTower.run`) the final bits of its qubits
and its records are linear functions of the initial bits, the faults and the random bits. This file
computes such a linear function by a backward sweep over the list. A list `E` of numbers and a
number `ρ` for every measurement define the function `∑ v(q) E[q] + ∑ r(l) ρ(l)` with values in
the bit vectors, a bit vector being a natural number with bitwise addition. The sweep gives the
numbers of the initial bits, and for every location the values of its faults and of its random bit.

## Main definitions

* `AGP.Grid.bv`, `AGP.Grid.bx`: a number as a bit vector, and its multiple by a bit.
* `AGP.Grid.back`, `AGP.Grid.sweep`: the backward sweep.
* `AGP.Grid.val`: the value of a list of numbers on the bits of the qubits.
* `AGP.Grid.nval`, `AGP.Grid.nev`: the values as numbers.
* `AGP.Grid.rd`: the number of the record of a location that is read in a picture.

## Main statements

* `AGP.Grid.sweep_run`, `AGP.Grid.sweep_run_nat`: **the sweep computes the linear function of the
  run.**

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.2 (the linear
propagation of the faults of an exRec); D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 10.1, Section 12.3.
-/

open Finset

namespace AGP

namespace Grid

/-! ### Numbers as bit vectors -/

/-- A natural number as a vector of bits. -/
def bv (n : ℕ) : ℕ → Bool := n.testBit

@[simp]
theorem bv_xor (a b : ℕ) : bv (a ^^^ b) = bv a + bv b := by
  funext i
  simp [bv, Bool.add_eq_xor]

@[simp]
theorem bv_zero : bv 0 = 0 := by
  funext i
  simp [bv, Bool.zero_eq_false]

theorem bv_injective : Function.Injective bv :=
  fun _ _ h => Nat.eq_of_testBit_eq fun i => congrFun h i

/-- The bit `c` times the vector `m`. -/
def bx (c : Bool) (m : ℕ → Bool) : ℕ → Bool := if c then m else 0

@[simp]
theorem bx_false (m : ℕ → Bool) : bx false m = 0 := rfl

@[simp]
theorem bx_true (m : ℕ → Bool) : bx true m = m := rfl

@[simp]
theorem bx_zero (c : Bool) : bx c 0 = 0 := by cases c <;> rfl

@[simp]
theorem bool_zero_bx (m : ℕ → Bool) : bx (0 : Bool) m = 0 := rfl

theorem vec_add_self (m : ℕ → Bool) : m + m = 0 := by
  funext i
  simp [Bool.add_eq_xor, Bool.zero_eq_false]

theorem bx_add (c d : Bool) (m : ℕ → Bool) : bx (c + d) m = bx c m + bx d m := by
  cases c <;> cases d <;> simp [Bool.add_eq_xor, vec_add_self]

theorem bx_vec_add (c : Bool) (m m' : ℕ → Bool) : bx c (m + m') = bx c m + bx c m' := by
  cases c <;> simp

/-! ### The backward sweep -/

/-- The values of a location: of a flip of its first qubit, of its second qubit and of its record,
and of its random bit. -/
abbrev Row : Type := ℕ × ℕ × ℕ × ℕ

/-- **One location backwards** in the picture `p`: the numbers `E` of the bits after a location `o`,
whose record has the number `r`, give those of the bits before it and the values of the location. -/
def back (p : Pic) (E : List ℕ) : Op × ℕ → List ℕ × Row
  | (.prep0 q, _) => (E.set q 0, E.getD q 0, 0, 0, if p.basis false then E.getD q 0 else 0)
  | (.prepP q, _) => (E.set q 0, E.getD q 0, 0, 0, if p.basis true then E.getD q 0 else 0)
  | (.cnot c t, _) =>
    (if p.basis false then E.set t (E.getD t 0 ^^^ E.getD c 0)
      else E.set c (E.getD c 0 ^^^ E.getD t 0), E.getD c 0, E.getD t 0, 0, 0)
  | (.measZ q, r) =>
    if p.basis false then (E, E.getD q 0, 0, 0, E.getD q 0)
    else (E.set q (E.getD q 0 ^^^ r), E.getD q 0, 0, r, 0)
  | (.measX q, r) =>
    if p.basis true then (E, E.getD q 0, 0, 0, E.getD q 0)
    else (E.set q (E.getD q 0 ^^^ r), E.getD q 0, 0, r, 0)
  | (.restG q, _) | (.restM q, _) => (E, E.getD q 0, 0, 0, 0)

/-- **The backward sweep** over a list of locations with the numbers of their records. -/
def sweep (p : Pic) (E : List ℕ) : List (Op × ℕ) → List ℕ × List Row
  | [] => (E, [])
  | x :: xs =>
    match sweep p E xs with
    | (E', tab) =>
      match back p E' x with
      | (E'', t) => (E'', t :: tab)

theorem sweep_cons (p : Pic) (E : List ℕ) (x : Op × ℕ) (xs : List (Op × ℕ)) :
    sweep p E (x :: xs) =
      ((back p (sweep p E xs).1 x).1, (back p (sweep p E xs).1 x).2 :: (sweep p E xs).2) := rfl

theorem length_back (p : Pic) (E : List ℕ) (x : Op × ℕ) : (back p E x).1.length = E.length := by
  obtain ⟨o, r⟩ := x
  cases o <;> cases p <;> simp [back, Pic.basis]

theorem length_sweep_fst (p : Pic) (E : List ℕ) (xs : List (Op × ℕ)) :
    (sweep p E xs).1.length = E.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sweep_cons, length_back, ih]

theorem length_sweep_snd (p : Pic) (E : List ℕ) (xs : List (Op × ℕ)) :
    (sweep p E xs).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sweep_cons, List.length_cons, ih, List.length_cons]

/-! ### The linear function -/

/-- The value of the numbers `E` on the bits `v` of the qubits. -/
def val (E : List ℕ) (v : ℕ → Bool) : ℕ → Bool :=
  ∑ n ∈ range E.length, bx (v n) (bv (E.getD n 0))

/-- The number of the record of a location that is read in the picture `p`: `r` for a measurement
in the basis of the picture, `0` otherwise. -/
def rd (p : Pic) : Op × ℕ → ℕ
  | (.measZ _, r) => if p.basis false then 0 else r
  | (.measX _, r) => if p.basis true then 0 else r
  | _ => 0

/-- The value of a fault and of a random bit. -/
def ev (t : Row) (f : CSSTower.PF) (w : Bool) : ℕ → Bool :=
  bx f.1.1 (bv t.1) + bx f.1.2 (bv t.2.1) + bx f.2 (bv t.2.2.1) + bx w (bv t.2.2.2)

theorem val_congr {E : List ℕ} {v v' : ℕ → Bool} (h : ∀ n < E.length, v n = v' n) :
    val E v = val E v' :=
  sum_congr rfl fun n hn => by rw [h n (mem_range.mp hn)]

/-- Setting the number of the qubit `q` changes the value by that of the bit of `q`. -/
theorem val_set {E : List ℕ} {q : ℕ} (hq : q < E.length) (e : ℕ) (v : ℕ → Bool) :
    val (E.set q e) v = val E v + bx (v q) (bv (E.getD q 0) + bv e) := by
  have hm : q ∈ range E.length := mem_range.mpr hq
  unfold val
  rw [List.length_set, ← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm]
  have h1 : ∑ n ∈ (range E.length).erase q, bx (v n) (bv ((E.set q e).getD n 0)) =
      ∑ n ∈ (range E.length).erase q, bx (v n) (bv (E.getD n 0)) := by
    refine sum_congr rfl fun n hn => ?_
    have hne : q ≠ n := fun h => (mem_erase.mp hn).1 h.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
  have h2 : (E.set q e).getD q 0 = e := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hq, Option.getD_some]
  rw [h1, h2, bx_vec_add]
  have h3 := vec_add_self (bx (v q) (bv (E.getD q 0)))
  generalize bx (v q) (bv (E.getD q 0)) = x at *
  generalize bx (v q) (bv e) = y
  generalize (∑ n ∈ (range E.length).erase q, bx (v n) (bv (E.getD n 0))) = z
  calc y + z = (x + x) + (y + z) := by rw [h3, zero_add]
    _ = x + z + (x + y) := by abel

/-- Changing the bit of the qubit `q` changes the value by a multiple of its number. -/
theorem val_update {E : List ℕ} {q : ℕ} (hq : q < E.length) (x : Bool) (v : ℕ → Bool) :
    val E (Function.update v q x) = val E v + bx (v q + x) (bv (E.getD q 0)) := by
  have hm : q ∈ range E.length := mem_range.mpr hq
  unfold val
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, Function.update_self, bx_add]
  have h1 : ∑ n ∈ (range E.length).erase q, bx (Function.update v q x n) (bv (E.getD n 0)) =
      ∑ n ∈ (range E.length).erase q, bx (v n) (bv (E.getD n 0)) :=
    sum_congr rfl fun n hn => by rw [Function.update_of_ne (mem_erase.mp hn).1]
  rw [h1]
  have h3 := vec_add_self (bx (v q) (bv (E.getD q 0)))
  generalize bx (v q) (bv (E.getD q 0)) = a at *
  generalize bx x (bv (E.getD q 0)) = y
  generalize (∑ n ∈ (range E.length).erase q, bx (v n) (bv (E.getD n 0))) = z
  calc y + z = (a + a) + (y + z) := by rw [h3, zero_add]
    _ = a + z + (a + y) := by abel

section Run

variable {X Lf : Type} [DecidableEq X] [DecidableEq Lf]

/-- The bits of the placed qubits after a preparation, a measurement or a wait. -/
theorem update_place {ι : ℕ → X} {N q : ℕ} (hι : Set.InjOn ι (Set.Iio N)) (hq : q < N)
    (v : X → Bool) (x : Bool) :
    ∀ n < N, Function.update v (ι q) x (ι n) = Function.update (fun n => v (ι n)) q x n := by
  intro n hn
  by_cases h : n = q
  · subst h
    simp
  · rw [Function.update_of_ne fun he => h (hι hn hq he), Function.update_of_ne h]

/-- **One location**: the value after it and of its record is the value before it, with the numbers
of the backward step, and that of its fault and its random bit. -/
theorem back_step {p : Pic} {E : List ℕ} {ι : ℕ → X} (hι : Set.InjOn ι (Set.Iio E.length))
    {o : Op} (ho : o.IsCSSOn E.length) (r : ℕ) (l : Lf) (f : CSSTower.PF) (w : Bool)
    (s : CSSTower.PSt X Lf) :
    val E (fun n => (CSSTower.step (p.basis o.basis) l (o.place ι) f w s).v (ι n)) +
        bx ((CSSTower.step (p.basis o.basis) l (o.place ι) f w s).r l) (bv (rd p (o, r))) =
      val (back p E (o, r)).1 (fun n => s.v (ι n)) + ev (back p E (o, r)).2 f w := by
  obtain ⟨hlt, hnd⟩ := ho
  set v : ℕ → Bool := fun n => s.v (ι n) with hv
  have h1 : ∀ q < E.length, ∀ x, val E (fun n => Function.update s.v (ι q) x (ι n)) =
      val E v + bx (v q + x) (bv (E.getD q 0)) := fun q hq x => by
    rw [val_congr (update_place hι hq s.v x), val_update hq]
  have key : ∀ (q : ℕ), q < E.length → ∀ (e : ℕ), val (E.set q e) v =
      val E v + (bx (v q) (bv (E.getD q 0)) + bx (v q) (bv e)) := fun q hq e => by
    rw [val_set hq, bx_vec_add]
  have two : ∀ m : ℕ → Bool, m + m = 0 := vec_add_self
  cases o with
  | prep0 q =>
    have hq := hlt q (by simp [Op.qubits])
    cases p <;> simp only [Op.place, Op.basis, Pic.basis, CSSTower.step, Bool.not_false, rd, back,
      Bool.false_eq_true, ↓reduceIte, ev, bv_zero, bx_zero, add_zero, h1 q hq, key q hq, bx_add,
      zero_add] <;> abel
  | prepP q =>
    have hq := hlt q (by simp [Op.qubits])
    cases p <;> simp only [Op.place, Op.basis, Pic.basis, CSSTower.step, Bool.not_true, rd, back,
      Bool.false_eq_true, ↓reduceIte, ev, bv_zero, bx_zero, add_zero, h1 q hq, key q hq, bx_add,
      zero_add] <;> abel
  | measZ q =>
    have hq := hlt q (by simp [Op.qubits])
    have h0 := two (bx (v q) (bv (E.getD q 0)))
    cases p
    · simp only [Op.place, Op.basis, Pic.basis, CSSTower.step, rd, back, Bool.false_eq_true,
        ↓reduceIte, ev, bx_zero, h1 q hq, key q hq, bx_add, Function.update_self, bv_xor,
        bx_vec_add, bv_zero, add_zero]
      rw [show s.v (ι q) = v q from rfl]
      generalize bx (v q) (bv (E.getD q 0)) = a at *
      calc _ = val E v + (a + a) + bx f.1.1 (bv (E.getD q 0)) +
            (bx (v q) (bv r) + bx f.2 (bv r)) := by abel
        _ = _ := by abel
    · simp only [Op.place, Op.basis, Pic.basis, CSSTower.step, rd, back, Bool.not_false,
        ↓reduceIte, ev, bx_zero, h1 q hq, bx_add, bv_zero, add_zero]
      rw [show s.v (ι q) = v q from rfl]
      generalize bx (v q) (bv (E.getD q 0)) = a at *
      calc _ = val E v + (a + a) + bx f.1.1 (bv (E.getD q 0)) + bx w (bv (E.getD q 0)) := by abel
        _ = _ := by rw [h0, add_zero]; abel
  | measX q =>
    have hq := hlt q (by simp [Op.qubits])
    have h0 := two (bx (v q) (bv (E.getD q 0)))
    cases p
    · simp only [Op.place, Op.basis, Pic.basis, CSSTower.step, rd, back,
        ↓reduceIte, ev, bx_zero, h1 q hq, bx_add, bv_zero, add_zero]
      rw [show s.v (ι q) = v q from rfl]
      generalize bx (v q) (bv (E.getD q 0)) = a at *
      calc _ = val E v + (a + a) + bx f.1.1 (bv (E.getD q 0)) + bx w (bv (E.getD q 0)) := by abel
        _ = _ := by rw [h0, add_zero]; abel
    · simp only [Op.place, Op.basis, Pic.basis, CSSTower.step, rd, back, Bool.not_true,
        Bool.false_eq_true,
        ↓reduceIte, ev, bx_zero, h1 q hq, key q hq, bx_add, Function.update_self, bv_xor,
        bx_vec_add, bv_zero, add_zero]
      rw [show s.v (ι q) = v q from rfl]
      generalize bx (v q) (bv (E.getD q 0)) = a at *
      calc _ = val E v + (a + a) + bx f.1.1 (bv (E.getD q 0)) +
            (bx (v q) (bv r) + bx f.2 (bv r)) := by abel
        _ = _ := by abel
  | restG q | restM q =>
    have hq := hlt q (by simp [Op.qubits])
    have h0 := two (bx (v q) (bv (E.getD q 0)))
    simp only [Op.place, CSSTower.step, rd, back, ev, bx_zero, h1 q hq, bx_add, bv_zero, add_zero]
    rw [show s.v (ι q) = v q from rfl]
    generalize bx (v q) (bv (E.getD q 0)) = a at *
    calc _ = val E v + (a + a) + bx f.1.1 (bv (E.getD q 0)) := by abel
      _ = _ := by rw [h0, add_zero]
  | cnot c t =>
    have hc := hlt c (by simp [Op.qubits])
    have ht := hlt t (by simp [Op.qubits])
    have hct : c ≠ t := by simpa [Op.qubits] using hnd
    have hne : ι c ≠ ι t := fun h => hct (hι hc ht h)
    have h2 : ∀ x y, val E (fun n => Function.update (Function.update s.v (ι c) x) (ι t) y (ι n)) =
        val E v + bx (v c + x) (bv (E.getD c 0)) + bx (v t + y) (bv (E.getD t 0)) := fun x y => by
      rw [val_congr (update_place hι ht _ y), val_update ht,
        Function.update_of_ne hne.symm, h1 c hc]
    have hcc := two (bx (v c) (bv (E.getD c 0)))
    have htt := two (bx (v t) (bv (E.getD t 0)))
    cases p
    · simp only [Op.place, dite_eq_right hne, Op.basis, Pic.basis, CSSTower.step, rd, back,
        Bool.false_eq_true, ↓reduceIte, ev, bx_zero, h2, key c hc, bx_add, bv_xor, bx_vec_add,
        bv_zero, add_zero]
      rw [show s.v (ι c) = v c from rfl, show s.v (ι t) = v t from rfl]
      generalize bx (v c) (bv (E.getD c 0)) = a at *
      generalize bx (v t) (bv (E.getD t 0)) = b at *
      calc _ = val E v + (a + a) + (b + b) + bx (v c) (bv (E.getD t 0)) +
            bx f.1.1 (bv (E.getD c 0)) + bx f.1.2 (bv (E.getD t 0)) := by abel
        _ = _ := by
          rw [htt]
          abel
    · simp only [Op.place, dite_eq_right hne, Op.basis, Pic.basis, CSSTower.step, rd, back,
        Bool.not_false, ↓reduceIte, ev, bx_zero, h2, key t ht, bx_add, bv_xor, bx_vec_add,
        bv_zero, add_zero]
      rw [show s.v (ι c) = v c from rfl, show s.v (ι t) = v t from rfl]
      generalize bx (v c) (bv (E.getD c 0)) = a at *
      generalize bx (v t) (bv (E.getD t 0)) = b at *
      calc _ = val E v + (a + a) + (b + b) + bx (v t) (bv (E.getD c 0)) +
            bx f.1.1 (bv (E.getD c 0)) + bx f.1.2 (bv (E.getD t 0)) := by abel
        _ = _ := by
          rw [hcc]
          abel

variable {A : Type}

/-- **The sweep computes the linear function of the run**: for a list of locations with distinct
labels, placed injectively, the value `E` of the final bits and that of the records read in the
picture sum up to the value of the initial bits and those of the faults and random bits. -/
theorem sweep_run {p : Pic} {E : List ℕ} {ι : ℕ → X} (hι : Set.InjOn ι (Set.Iio E.length))
    (lb : A → Lf) (o : A → Op × ℕ) (βf : Lf → Bool) (F : Lf → CSSTower.PF) (ω : Lf → Bool) :
    ∀ as : List A, (as.map lb).Nodup → (∀ a ∈ as, βf (lb a) = p.basis (o a).1.basis) →
      (∀ a ∈ as, (o a).1.IsCSSOn E.length) → ∀ s : CSSTower.PSt X Lf,
      let s' := CSSTower.run βf (as.map fun a => (lb a, (o a).1.place ι)) F ω s
      val E (fun n => s'.v (ι n)) + (as.map fun a => bx (s'.r (lb a)) (bv (rd p (o a)))).sum =
        val (sweep p E (as.map o)).1 (fun n => s.v (ι n)) +
          (List.zipWith (fun a t => ev t (F (lb a)) (ω (lb a))) as
            (sweep p E (as.map o)).2).sum := by
  intro as
  induction as with
  | nil => intro _ _ _ s; simp [sweep]
  | cons a as ih =>
    intro hnd hβ ho s
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := ho a List.mem_cons_self
    have h1 := ih hnd.2 (fun x hx => hβ x (List.mem_cons_of_mem _ hx))
      (fun x hx => ho x (List.mem_cons_of_mem _ hx))
      (CSSTower.step (βf (lb a)) (lb a) ((o a).1.place ι) (F (lb a)) (ω (lb a)) s)
    have hr : (CSSTower.run βf (as.map fun a => (lb a, (o a).1.place ι)) F ω
        (CSSTower.step (βf (lb a)) (lb a) ((o a).1.place ι) (F (lb a)) (ω (lb a)) s)).r (lb a) =
        (CSSTower.step (βf (lb a)) (lb a) ((o a).1.place ι) (F (lb a)) (ω (lb a)) s).r (lb a) :=
      CSSTower.run_r_of_notMem (by simpa [List.map_map, Function.comp_def] using hnd.1) _
    have hlen : (sweep p E (as.map o)).1.length = E.length := length_sweep_fst p E _
    have h2 := back_step (p := p) (E := (sweep p E (as.map o)).1) (ι := ι) (by rwa [hlen])
      (o := (o a).1) (by rwa [hlen]) (o a).2 (lb a) (F (lb a)) (ω (lb a)) s
    rw [← hβ a List.mem_cons_self] at h2
    simp only [List.map_cons, CSSTower.run_cons, List.sum_cons, sweep_cons,
      List.zipWith_cons_cons] at h1 ⊢
    rw [hr, add_left_comm, h1]
    rw [show ((o a).1, (o a).2) = o a from rfl] at h2
    calc _ = _ := by rw [← add_assoc, add_comm (bx _ _), h2]
      _ = _ := by rw [add_assoc]

end Run

/-! ### The values as numbers -/

/-- The bitwise sum of a list of numbers. -/
def xsum (l : List ℕ) : ℕ := l.foldr (· ^^^ ·) 0

@[simp]
theorem xsum_nil : xsum [] = 0 := rfl

@[simp]
theorem xsum_cons (a : ℕ) (l : List ℕ) : xsum (a :: l) = a ^^^ xsum l := rfl

theorem bv_xsum (l : List ℕ) : bv (xsum l) = (l.map bv).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [xsum_cons, bv_xor, ih, List.map_cons, List.sum_cons]

theorem bv_ite (c : Bool) (m : ℕ) : bv (if c then m else 0) = bx c (bv m) := by
  cases c <;> simp

/-- The value of the numbers `E` on the bits `v`, as a number. -/
def nval (E : List ℕ) (v : ℕ → Bool) : ℕ :=
  xsum ((List.range E.length).map fun n => if v n then E.getD n 0 else 0)

theorem bv_nval (E : List ℕ) (v : ℕ → Bool) : bv (nval E v) = val E v := by
  rw [nval, bv_xsum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun n _ => bv_ite _ _)

/-- The value of a fault and of a random bit, as a number. -/
def nev (t : Row) (f : CSSTower.PF) (w : Bool) : ℕ :=
  (if f.1.1 then t.1 else 0) ^^^ (if f.1.2 then t.2.1 else 0) ^^^
    (if f.2 then t.2.2.1 else 0) ^^^ (if w then t.2.2.2 else 0)

theorem bv_nev (t : Row) (f : CSSTower.PF) (w : Bool) : bv (nev t f w) = ev t f w := by
  simp only [nev, ev, bv_xor, bv_ite]

/-- **The sweep computes the linear function of the run**, in numbers (`AGP.Grid.sweep_run`). -/
theorem sweep_run_nat {X Lf A : Type} [DecidableEq X] [DecidableEq Lf] {p : Pic} {E : List ℕ}
    {ι : ℕ → X} (hι : Set.InjOn ι (Set.Iio E.length)) (lb : A → Lf) (o : A → Op × ℕ)
    (βf : Lf → Bool) (F : Lf → CSSTower.PF) (ω : Lf → Bool) {as : List A}
    (hnd : (as.map lb).Nodup) (hβ : ∀ a ∈ as, βf (lb a) = p.basis (o a).1.basis)
    (ho : ∀ a ∈ as, (o a).1.IsCSSOn E.length) (s : CSSTower.PSt X Lf) :
    let s' := CSSTower.run βf (as.map fun a => (lb a, (o a).1.place ι)) F ω s
    nval E (fun n => s'.v (ι n)) ^^^
        xsum (as.map fun a => if s'.r (lb a) then rd p (o a) else 0) =
      nval (sweep p E (as.map o)).1 (fun n => s.v (ι n)) ^^^
        xsum (List.zipWith (fun a t => nev t (F (lb a)) (ω (lb a))) as
          (sweep p E (as.map o)).2) := by
  intro s'
  apply bv_injective
  rw [bv_xor, bv_xor, bv_nval, bv_nval, bv_xsum, bv_xsum, List.map_map, List.map_zipWith]
  simp only [bv_nev, Function.comp_def, bv_ite]
  exact sweep_run hι lb o βf F ω as hnd hβ ho s

end Grid

end AGP
