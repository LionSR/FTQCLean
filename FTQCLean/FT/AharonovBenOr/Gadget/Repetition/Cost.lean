/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Threshold

/-!
# Resource certificates for the physical repetition circuit

Count primitive applications, serial depth and peak simultaneous primitive
applications by following the *same Kraus operations* used by the simulator.
A gate has at most m bits on each port. Register regroupings, permutations
of wires and a zero-step identity do not cost a gate. The compiler uses
no other reindexings. This is the all-to-all, bounded-arity cost model.
-/

namespace FTQCLean.AharonovBenOr.Repetition

noncomputable section

open SupportedChannel PhysicalClock

/-- A structural upper bound on the resources of a concrete Kraus family.
The three counts are volume, depth and parallelism. -/
inductive Cost (m : ℕ) : {X Y : Type} → KrausFamily X Y → ℕ → ℕ → ℕ → Prop
  | leaf {X Y : Type} [Fintype X] [Fintype Y] (K : KrausFamily X Y)
      (hx : Fintype.card X ≤ 2 ^ m) (hy : Fintype.card Y ≤ 2 ^ m) :
      Cost m K 1 1 1
  | empty (X : Type) [Fintype X] [DecidableEq X] :
      Cost m (embed (Function.Embedding.refl X)).channel 0 0 0
  | route {X Y U V : Type} {K : KrausFamily X Y} {a b c : ℕ}
      (e : U ≃ X) (f : V ≃ Y) (h : Cost m K a b c) :
      Cost m (K.reindex e f) a b c
  | serial {X Y Z : Type} [Fintype Y] {K : KrausFamily X Y} {L : KrausFamily Y Z}
      {a b c d e f : ℕ} (h : Cost m K a b c) (h' : Cost m L d e f) :
      Cost m (L.comp K) (a + d) (b + e) (max c f)
  | bank {ι X Y : Type} [Fintype ι] [DecidableEq ι] {K : ι → KrausFamily X Y}
      {a b c : ℕ} (h : ∀ i, Cost m (K i) a b c) :
      Cost m (KrausFamily.pi K) (Fintype.card ι * a) b (Fintype.card ι * c)
  | le {X Y : Type} {K : KrausFamily X Y} {a b c d e f : ℕ}
      (h : Cost m K a b c) (hv : a ≤ d) (ht : b ≤ e) (hp : c ≤ f) :
      Cost m K d e f

variable {m n t r : ℕ} {I O : Type}

private theorem port_bound [Fintype I] [DecidableEq I] (h : Fintype.card I ≤ m) :
    Fintype.card (I → Bool) ≤ 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) h

/-- Copies and corrections are recursively compiled as well. At each
internal node, the three banks execute serially and the calls within
each bank execute in parallel. -/
theorem compile_cost [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (hm : 1 ≤ m) (e : I ↪ Fin m) (g : Gate I O) (ho : Fintype.card O ≤ m)
    (F : Labels (width m) r) (d : Devices m r) :
    Cost m (compile m r e g F d).channel (width m ^ r) (3 ^ r) ((m * m) ^ r) := by
  have hi : Fintype.card I ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  induction r generalizing I O with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    exact Cost.leaf _ (port_bound hi) (port_bound ho)
  | succ r ih =>
    rw [compile]
    refine Cost.le (Cost.serial
      (Cost.route _ _ (Cost.bank (a := width m ^ r) (b := 3 ^ r) (c := (m * m) ^ r) ?_))
      (Cost.serial
        (Cost.route _ _ (Cost.bank (a := width m ^ r) (b := 3 ^ r) (c := (m * m) ^ r) ?_))
        (Cost.route _ _ (Cost.bank (a := width m ^ r) (b := 3 ^ r) (c := (m * m) ^ r) ?_))))
      ?_ ?_ ?_
    · intro ij
      exact ih _ _ (by simp) _ _ (by simpa)
    · intro ij
      exact ih _ _ (by simpa) _ _ (by simp)
    · intro j
      exact ih _ _ ho _ _ hi
    · simp only [Fintype.card_prod, Fintype.card_fin]
      rw [pow_succ', width_eq]
      simp only [add_mul]
      gcongr
    · rw [pow_succ']
      omega
    · simp only [Fintype.card_prod, Fintype.card_fin]
      rw [pow_succ']
      exact max_le (by gcongr) (max_le (by gcongr)
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hm)))

theorem layer_cost (hm : 1 ≤ m) (s : Layer n m) (F : Marks n m r) (d : Hardware n m r) :
    Cost m (layer s F d).channel (n * width m ^ r) (3 ^ r) (n * (m * m) ^ r) := by
  unfold layer
  have h := Cost.bank (K := fun i =>
    (compile m r (Function.Embedding.refl _) (s.gate i) (F i) (d i)).channel)
      (fun i => compile_cost hm _ _ (by simp) _ _)
  rw [Fintype.card_fin] at h
  exact Cost.route _ _ h

theorem execute_cost (hm : 1 ≤ m) (p : Program n m t) (F : Fin t → Marks n m r)
    (d : Fin t → Hardware n m r) :
    Cost m (execute p F d).channel (t * n * width m ^ r) (t * 3 ^ r) (n * (m * m) ^ r) := by
  induction t with
  | zero =>
    rw [execute]
    exact (Cost.empty _).le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | succ t ih =>
    rw [execute]
    refine ((layer_cost hm _ _ _).serial (ih _ _ _)).le ?_ ?_ (max_self _).le
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)

theorem detector_cost (hm : 1 ≤ m) (F : Labels (width m) r) (d : Detectors m r) :
    Cost m (detector m r F d).channel (m ^ r) 1 (m ^ r) := by
  induction r with
  | zero =>
    rw [detector, pow_zero]
    have hb : Fintype.card Bool ≤ 2 ^ m := by
      rw [Fintype.card_bool]
      simpa only [pow_one] using Nat.pow_le_pow_right (n := 2) (by decide) hm
    exact Cost.leaf _ hb hb
  | succ r ih =>
    rw [detector, pow_succ']
    refine (Cost.bank (fun _ => ih _ _)).le ?_ le_rfl ?_ <;> simp

/-- End-to-end circuit count, including input and terminal measurement.
The smaller terminal count uses one detector per actual physical bit. -/
theorem simulate_cost (hm : 1 ≤ m) (p : Program n m t) (z : Data n m)
    (F : Finset (Clock n m t r)) (d : Plant n m t r) :
    Cost m (simulate p z F d).channel
      ((n + t * n) * width m ^ r + n * m * m ^ r)
      ((1 + t) * 3 ^ r + 1)
      (max (n * (m * m) ^ r) (n * m * m ^ r)) := by
  have h := Cost.bank (K := fun ij =>
    (detector m r (flags F (.inr (.inr ij))) (d.stop ij)).channel)
      (fun ij => detector_cost hm _ _)
  simp only [Port, Fintype.card_prod, Fintype.card_fin] at h
  unfold simulate
  refine ((layer_cost hm _ _ _).serial ((execute_cost hm _ _ _).serial h)).le ?_ ?_ ?_
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  · simp

/-- A common multiplicative bound on the three resources is convenient
when choosing the level before knowing the physical rates. -/
theorem simulation_budget (hm : 1 ≤ m) (p : Program n m t) (z : Data n m)
    (F : Finset (Clock n m t r)) (d : Plant n m t r) :
    Cost m (simulate p z F d).channel
      (roots n m t * width m ^ r) ((2 + t) * 3 ^ r) (n * m * (m * m) ^ r) := by
  refine (simulate_cost hm p z F d).le ?_ ?_ ?_
  · unfold roots
    rw [← add_assoc, add_mul (n + t * n) (n * m)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show m ≤ width m by rw [width_eq]; omega) r)) _
  · rw [show 2 + t = 1 + t + 1 by omega, add_mul (1 + t) 1, one_mul]
    exact Nat.add_le_add_left (by positivity : 0 < (3 : ℕ) ^ r) _
  · exact max_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hm) _))

end

end FTQCLean.AharonovBenOr.Repetition
