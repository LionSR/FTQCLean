/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Computability.NormalMachine
import FTQCLean.ForMathlib.Computability.PolyTimeBinary

/-!
# The two notions of computability in polynomial time agree

`BitTime.Fast` is a calculus of programs on four stacks of bits. Every function in it is computable
in polynomial time in the sense of Mathlib, `Turing.TM2ComputableInPolyTime`. This file proves the
converse: a machine in normal form is run by a program with finite tables, one step at a time. So
the calculus describes exactly the functions computable in polynomial time, and these functions are
closed under composition.

## Main definitions

* `BitTime.finite`: the encoding of a finite type by addresses.

## Main statements

* `BitTime.Fast.of_computable`, `BitTime.fast_iff`: the two notions agree.
* `BitTime.computable_comp`: functions computable in polynomial time compose.
-/

open Turing Polynomial Function

namespace FTQCLean.BitTime

noncomputable section

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}

/-! ### Bit strings and lists of bits -/

open Lane Block

/-- Rewrites a bit string as a list of bits. -/
def Block.readBits : Block :=
  ((move main tmp).seq (push main false)).seq
    (scan tmp fun v => Block.write [true, true, v, false])

theorem Runs.readBits_aux (u l h : Bits) :
    Runs (scan tmp fun v => Block.write [true, true, v, false])
      (store (lists flag l) h u []) (store (lists flag (u.reverse ++ l)) h [] [])
      (8 * u.length + 1) := by
  induction u generalizing l with
  | nil => exact Runs.scan_nil rfl
  | cons v u ih =>
    have hs : Runs (Block.write [true, true, v, false])
        (Function.update (store (lists flag l) h (v :: u) []) tmp u)
        (store (lists flag (v :: l)) h u []) 5 := by
      rw [set_tmp]
      exact Runs.prepend [true, true, v, false] _ _ _ _
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply (Runs.scan_cons (i := tmp) (s := store (lists flag l) h (v :: u) []) (b := v)
      (f := fun v => Block.write [true, true, v, false]) rfl hs (ih (v :: l))).mono
    rw [List.length_cons]
    omega

theorem Fast.readBits : Fast (id : Bits → Bits) (lists flag) id := by
  refine ⟨(Bound.affine _ 4 1).mono fun x => (bools_size x).le, Block.readBits, _,
    Bound.affine _ 12 3, fun x h => ?_⟩
  have h1 := Runs.transfer (by decide : main ≠ tmp) (store x h [] [])
  simp only [set_main, set_tmp, store_main, store_tmp, List.append_nil] at h1
  have h2 := Runs.readBits_aux x.reverse [] h
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  refine ((h1.seq (Runs.write_main _ _ _ _ false)).seq h2).mono ?_
  simp only [length, id_eq]
  omega

/-- The bit strings, encoded by themselves. -/
abbrev raw : Bits → Bits := id

theorem Fast₂.raw_cons : Fast₂ flag raw raw List.cons := by
  have h (v : Bool) : Fast (both flag raw) raw fun p : Bool × Bits => v :: p.2 :=
    (Fast.snd.prefix [v]).change_output fun _ => rfl
  refine Fast₂.mk ((Fast.fst.cond (h true) (h false)).of_eq ?_)
  rintro ⟨v, x⟩
  cases v <;> rfl

theorem reduce_cons (x l : Bits) : reduce (fun (_ : Bits) p => p.1 :: p.2) x [] l = l :=
  List.foldr_cons_nil

theorem Fast.writeBits : Fast (lists flag) raw id := by
  have hf : Fast₂ (lists flag) (both flag raw) raw fun (_ : Bits) p => p.1 :: p.2 :=
    Fast₂.mk (Fast₂.raw_cons.comp (Fast.fst.comp Fast.snd) (Fast.snd.comp Fast.snd))
  refine (Fast.foldr (Fast.identity _) (Fast.const []) hf (Bound.same _) fun x t ht => ?_).of_eq
    fun x => reduce_cons x x
  rw [reduce_cons]
  exact (count_le flag t).trans ht

/-! ### Finite types and polynomials -/

/-- The encoding of a finite type by addresses. -/
def finite (α : Type) [Fintype α] : α → Bits :=
  fun x => index (Fintype.card α) (Fintype.equivFin α x)

/-- Every function on a finite type is a fixed table. -/
theorem Fast.finite [Fintype α] (f : α → β) (b : β → Bits) : Fast (finite α) b f :=
  ((Fast.fixed (f ∘ (Fintype.equivFin α).symm) b).change_input (g := Fintype.equivFin α)
    fun _ => rfl).of_eq fun x => congrArg f (Equiv.symm_apply_apply _ x)

theorem finite_length [Fintype α] (x : α) : (finite α x).length ≤ Fintype.card α := by
  rw [finite, index, unary_length]
  exact (Fintype.equivFin α x).isLt.le

theorem Fast.of_isEmpty [IsEmpty α] (f : α → β) : Fast a b f :=
  ((Fast.fixed (fun i : Fin 0 => i.elim0) b).change_input (g := fun x => isEmptyElim x)
    fun x => isEmptyElim x).of_eq fun x => isEmptyElim x

/-- **A case distinction** on a computed element of a finite type. -/
theorem Fast.cases [Fintype γ] {p : α → γ} {f : γ → α → β} (hp : Fast a (BitTime.finite γ) p)
    (hf : ∀ i, Fast a b (f i)) : Fast a b fun x => f (p x) x := by
  rcases isEmpty_or_nonempty α with h | ⟨⟨x⟩⟩
  · exact Fast.of_isEmpty _
  · let : Inhabited β := ⟨f (p x) x⟩
    refine ((Fast₂.apply (Fintype.card γ) b).comp
      (Fast.array fun i => hf ((Fintype.equivFin γ).symm i))
      ((Fast.identity _).comp hp |>.change_output (g := fun x => Fintype.equivFin γ (p x))
        fun _ => rfl)).of_eq fun x => ?_
    simp

theorem Fast.power_const {f : α → ℕ} (hf : Fast a unary f) :
    ∀ n : ℕ, Fast a unary fun x => f x ^ n
  | 0 => Fast.const 1
  | n + 1 => Fast₂.mul.comp (Fast.power_const hf n) hf

theorem Fast.polynomial (p : ℕ[X]) : Fast unary unary fun n => p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (Fast₂.add.comp hp hq).of_eq fun n => eval_add.symm
  | monomial n m =>
    exact (Fast₂.mul.comp (Fast.const m) (Fast.power_const (Fast.identity _) n)).of_eq
      fun _ => (eval_monomial).symm

/-- The length of the encoding is computable. -/
theorem Fast.input_length (a : α → Bits) : Fast a unary (length a) :=
  ((Fast.list_length flag).comp Fast.readBits).change_input fun _ => rfl

theorem lists_size_le {n : ℕ} (l : List α) (h : ∀ x ∈ l, (a x).length ≤ n) :
    (lists a l).length ≤ (2 * n + 2) * l.length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [lists_cons, List.length_cons, Nat.mul_succ]
    omega

/-! ### Machines in normal form -/

section

open NormalMachine

variable {Q K G : Type}

theorem length_apply (A : Action G) (l : List G) : (A.apply l).length ≤ l.length + 1 := by
  cases A with
  | push g => exact le_rfl
  | pop => exact (List.tail_sublist l).length_le.trans (Nat.le_succ _)
  | keep => exact Nat.le_succ _

theorem length_iterate_step [DecidableEq K] (M : Machine Q K G) (n N : ℕ) (c : Q × (K → List G))
    (h : ∀ k, (c.2 k).length ≤ N) (k : K) : ((M.step^[n] c).2 k).length ≤ N + n := by
  induction n with
  | zero => exact h k
  | succ n ih =>
    rw [iterate_succ_apply']
    generalize M.step^[n] c = d at ih
    by_cases hk : k = M.lane d.1
    · subst hk
      simp only [Machine.step, update_self]
      exact (length_apply _ _).trans (Nat.succ_le_succ ih)
    · simp only [Machine.step, update_of_ne hk]
      exact ih.trans (Nat.le_succ _)

variable [Fintype Q] [Fintype K] [Fintype G]

/-- The encoding of the stacks of a machine. -/
def lanes (K G : Type) [Fintype K] [Fintype G] (S : K → List G) : Bits :=
  array (Fintype.card K) (lists (finite G)) (S ∘ (Fintype.equivFin K).symm)

theorem Fast.stack (k : K) : Fast (lanes K G) (lists (BitTime.finite G)) fun S => S k :=
  (((Fast₂.apply _ _).comp (Fast.identity _) (Fast.const (Fintype.equivFin K k))).change_input
    (g := fun S : K → List G => S ∘ (Fintype.equivFin K).symm) fun _ => rfl).of_eq fun S => by simp

theorem Fast.lanes {f : α → K → List G}
    (hf : ∀ k, Fast a (lists (BitTime.finite G)) fun x => f x k) :
    Fast a (BitTime.lanes K G) f :=
  (Fast.array fun i => hf ((Fintype.equivFin K).symm i)).change_output fun _ => rfl

theorem Fast.action (A : Action G) :
    Fast (lists (BitTime.finite G)) (lists (BitTime.finite G)) A.apply :=
  match A with
  | .push g => Fast₂.cons.comp (Fast.const g) (Fast.identity _)
  | .pop => Fast.tail _
  | .keep => Fast.identity _

theorem Fast.step [DecidableEq K] (M : Machine Q K G) :
    Fast (both (BitTime.finite Q) (BitTime.lanes K G))
      (both (BitTime.finite Q) (BitTime.lanes K G)) M.step := by
  refine Fast.cases (f := fun q (c : Q × (K → List G)) => (M.next q (c.2 (M.lane q)).head?,
    update c.2 (M.lane q) ((M.act q).apply (c.2 (M.lane q))))) Fast.fst fun q => ?_
  refine Fast.pair ?_ (Fast.lanes fun k => ?_)
  · refine (((Fast.finite (fun g => M.next q (Option.some g)) _).optional_cases
      (M.next q none)).comp ((Fast.head _).comp
        ((Fast.stack (M.lane q)).comp Fast.snd))).of_eq fun c => ?_
    cases (c.2 (M.lane q)).head? <;> rfl
  · by_cases hk : k = M.lane q
    · subst hk
      simp only [update_self]
      exact (Fast.action _).comp ((Fast.stack _).comp Fast.snd)
    · simp only [update_of_ne hk]
      exact (Fast.stack _).comp Fast.snd

/-- Every function computable in polynomial time in the sense of Mathlib is given by a program of
the calculus: its machine in normal form is run step by step. -/
theorem Fast.of_computable {f : α → β} (h : TM2ComputableInPolyTime a b f) : Fast a b f := by
  obtain ⟨Q, K, G, _, _, _, _, M, q, i, o, s, r, C, hM⟩ := exists_machine h
  let n (x : α) := C * h.time.eval (a x).length
  let S (x : α) (t : ℕ) := M.step^[t] (q, update (fun _ => []) i ((a x).map s))
  have hn : Fast a unary n :=
    Fast₂.mul.comp (Fast.const C) ((Fast.polynomial h.time).comp (Fast.input_length a))
  have h0 : Fast a (both (BitTime.finite Q) (BitTime.lanes K G)) fun x => S x 0 := by
    refine (Fast.const q).pair (Fast.lanes fun k => ?_)
    by_cases hk : k = i
    · subst hk
      simp only [update_self]
      exact Fast.map (Fast.readBits.change_input fun _ => rfl)
        (Fast₂.mk ((Fast.bool s _).comp Fast.snd))
    · simp only [update_of_ne hk]
      exact Fast.const []
  have hl (x : α) (t : ℕ) (ht : t ≤ n x) (k : K) :
      ((S x t).2 k).length ≤ length a x + n x := by
    refine (length_iterate_step M t _ _ (fun k => ?_) k).trans (Nat.add_le_add_left ht _)
    by_cases hk : k = i
    · subst hk
      simp [length]
    · simp [update_of_ne hk]
  let u (x : α) := (2 * Fintype.card G + 2) * (length a x + n x) + 1
  have hu : Bound (length a) u :=
    (((Bound.const _ _).mul ((Bound.same _).add hn.unary_bound))).succ
  let R (x : α) := 2 * Fintype.card Q + 1 + ((2 * u x + 2) * Fintype.card K + 1)
  have hR : Bound (length a) R :=
    (Bound.const _ _).add (((((Bound.const _ 2).mul hu).add (Bound.const _ 2)).mul
      (Bound.const _ _)).succ)
  have h1 := Fast.iterate (s := S) hn h0 (Fast.step M)
    (fun x t _ => (iterate_succ_apply' _ _ _).symm) hR fun x t ht => by
      rw [both, pair_length]
      refine Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (finite_length _))) ?_
      refine (lists_size_le (n := u x) _ fun l hm => ?_).trans_eq (by rw [List.length_ofFn])
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hm
      exact (lists_size_le (n := Fintype.card G) _ fun g _ => finite_length g).trans
        (Nat.succ_le_succ (Nat.mul_le_mul_left _ (hl x t ht _)))
  have h2 := Fast.writeBits.comp (Fast.map ((Fast.stack o).comp (Fast.snd.comp h1))
    (Fast₂.mk (f := fun _ g => r g) ((Fast.finite r flag).comp Fast.snd)))
  exact h2.change_output fun x => hM x (n x) le_rfl

/-- **The two notions agree**: a function is given by a program of the calculus exactly when it is
computable in polynomial time in the sense of Mathlib. -/
theorem fast_iff {f : α → β} : Fast a b f ↔ Nonempty (TM2ComputableInPolyTime a b f) :=
  ⟨Fast.machine, fun ⟨h⟩ => Fast.of_computable h⟩

/-- **Functions computable in polynomial time compose.** -/
theorem computable_comp {g : β → γ} {f : α → β} (hg : Nonempty (TM2ComputableInPolyTime b c g))
    (hf : Nonempty (TM2ComputableInPolyTime a b f)) :
    Nonempty (TM2ComputableInPolyTime a c fun x => g (f x)) :=
  ((fast_iff.2 hg).comp (fast_iff.2 hf)).machine

end

end

end FTQCLean.BitTime
