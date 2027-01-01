/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Production
import FTQCLean.FT.Surface.Live.Relay.Driver

/-!
# On-demand execution of the actual live-packet controller

A whole-register sweep precedes each protected action. Every T request
additionally runs the data cover for the full production time while
its factory executes. A single private table and fresh on-demand draws
give exactly the same law, even on bad draws and rejected tapes.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Clock

open Sweep (width idle)
open Sweep.Latency (steps count pairs step_size)
open Sweep.Latency.Concurrent (atPair group block block_pos)
open Sweep.Latency.Concurrent.Live (Driver)

variable {n m K k W t o : ℕ} {Y : Type} [DecidableEq Y]

abbrev Supply (K k : ℕ) := Fin (8 * k) → Draw (Packet (K + 1))

inductive Executes (hn : 0 < n) (K W k : ℕ) (D : Bank n (K + 1)) (S : Supply K k) :
    {t : ℕ} → Controller (n + 1) 1 Y t → ℕ → (RegisterKet n (K + 1) → Y → ℝ) → Prop
  | out {t o : ℕ} (z : Y) (fit : o ≤ steps n W k) :
      Executes hn K W k D S (t := t) (.output z) o (fun ψ y => if y = z then mass ψ else 0)
  | ordinary {t o : ℕ} (c : Fin 1) (a : Act (n + 1)) (free : Device.Clifford a)
      {next : F2 → Controller (n + 1) 1 Y t} {U : F2 → RegisterKet n (K + 1) → Y → ℝ}
      (fit : o + width n < steps n W k)
      (tail : ∀ b, Executes hn K W k D S (next b) (o + width n + 1) (U b)) :
      Executes hn K W k D S (.step c a next) o (fun ψ y =>
        D.empty.wait hn o 0 (width n) (fun φ =>
          (D.use (o + width n) (Packet.zero (K + 1)) a).eval (fun b χ => U b χ y) φ) ψ)
  | load {t o : ℕ} (c : Fin 1) (i : Fin (n + 1))
      {next : F2 → Controller (n + 1) 1 Y t} {U : F2 → RegisterKet n (K + 1) → Y → ℝ}
      (fit : o + width n + W * width n < steps n W k)
      (ready : Production K W (S (group (n := n) (W := W) (k := k)
        ⟨o + width n + W * width n, fit⟩)))
      (tail : ∀ b, Executes hn K W k D S (next b) (o + width n + W * width n + 1) (U b)) :
      Executes hn K W k D S (.step c (.read i .t) next) o (fun ψ y =>
        let j : Fin (steps n W k) := ⟨o + width n + W * width n, fit⟩
        D.empty.wait hn o 0 (width n) (fun φ =>
          (S (group j)).expect fun p =>
            D.empty.byTick hn W (o + width n)
              (fun χ => (D.use j.val p (.read i .t)).eval (fun b ξ => U b ξ y) χ) φ) ψ)

theorem Executes.congr {hn : 0 < n} {D : Bank n (K + 1)} {S : Supply K k}
    {P : Controller (n + 1) 1 Y t} {U V : RegisterKet n (K + 1) → Y → ℝ}
    (h : Executes hn K W k D S P o U) (e : U = V) : Executes hn K W k D S P o V := e ▸ h

/-- The next possible load and every later one use fresh entries. -/
def Future (n W k o : ℕ) (read : (Fin (8 * k) → Packet m) → ℕ → Packet m) : Prop :=
  ∀ x (i : Fin (steps n W k)), o + block n W ≤ i.val + 1 → read x i.val = x (group i)

theorem Future.after_load {read : (Fin (8 * k) → Packet m) → ℕ → Packet m}
    (h : Future n W k o read) (a : Packet m) (j : Fin (steps n W k))
    (hj : o + block n W = j.val + 1) :
    Future n W k (j.val + 1) (fun x => read (Function.update x (group j) a)) := by
  intro x i hi
  have ne : group i ≠ group j := by
    have gap : j.val + block n W ≤ i.val := by omega
    have lt : (group j).val < (group i).val := by
      refine lt_of_lt_of_le ?_ (Nat.div_le_div_right gap)
      rw [Nat.add_div_right _ (block_pos _ _)]
      exact Nat.lt_succ_self _
    exact fun e => lt.ne (congrArg Fin.val e.symm)
  exact (h (Function.update x (group j) a) i (by omega)).trans (Function.update_of_ne ne _ _)

abbrev Reader (K k : ℕ) := Roots K k → ℕ → Packet (K + 1)

noncomputable def lookup (n W : ℕ) (R : Roots K k) (i : ℕ) :=
  if h : i < steps n W k then R (group ⟨i, h⟩) else Packet.zero _

theorem lookup_at (R : Roots K k) (i : Fin (steps n W k)) :
    lookup n W R i.val = R (group i) :=
  dite_eq_left i.isLt

theorem uses_packet {a : Act (n + 1)} (h : ¬ Device.Clifford a) :
    ∃ i, a = .read i .t := by
  cases a with
  | gate | merge => exact (h trivial).elim
  | read i dst => exact ⟨i, by rw [show dst = .t from not_not.mp h]⟩

variable (D : Bank n (K + 1)) (S : Supply K k)

noncomputable def replay (hn : 0 < n) (W : ℕ) (read : Reader K k)
    (P : Controller (n + 1) 1 Y t) (o : ℕ) (ψ : RegisterKet n (K + 1)) (y : Y) :=
  (Draw.all S).expect fun x => D.run (read x) (Sweep.Latency.insert hn W P) o ψ y

theorem replay_exec (hn : 0 < n) (P : Controller (n + 1) 1 Y t)
    (fit : o + count n W t ≤ steps n W k) (ok : ∀ i, Production K W (S i)) :
    ∃ V : RegisterKet n (K + 1) → Y → ℝ, Executes hn K W k D S P o V ∧
      ∀ read : Reader K k, Future n W k o read →
        ∀ ψ y, replay D S hn W read P o ψ y = V ψ y := by
  induction P generalizing o with
  | output z =>
    refine ⟨_, Executes.out z (by omega), ?_⟩
    intro read fresh ψ y
    simp only [replay, Bank.run, Driver.fixed, Sweep.Latency.insert, Controller.eval,
      Draw.expect_const]
  | @step d c a next ih =>
    rw [← step_size, pairs] at fit
    by_cases free : Device.Clifford a
    · choose V hv hh using fun b => ih b (o := o + width n + 1) (by omega)
      refine ⟨_, Executes.ordinary c a free (by omega) hv, ?_⟩
      intro read fresh ψ y
      simp only [replay, Bank.short _ _ _ _ _ _ _ free]
      rw [Driver.overlap]
      apply congrArg (fun C => D.empty.wait hn o 0 (width n) C ψ)
      funext φ
      rw [Draw.expect_instrument]
      congr 1
      funext b χ
      exact hh b read (fun x i hi => fresh x i (by omega)) χ y
    · obtain ⟨i, rfl⟩ := uses_packet free
      have ht : o + width n + W * width n < steps n W k := by omega
      let j : Fin (steps n W k) := ⟨o + width n + W * width n, ht⟩
      have pos : o + block n W = j.val + 1 := by unfold block pairs; dsimp [j]; omega
      choose V hv hh using fun b => ih b (o := o + width n + W * width n + 1) (by omega)
      refine ⟨_, Executes.load c i ht (ok _) hv, ?_⟩
      intro read fresh ψ y
      simp only [replay, Bank.extended]
      rw [Driver.overlap]
      apply congrArg (fun C => D.empty.wait hn o 0 (width n) C ψ)
      funext φ
      rw [Draw.refresh S (group j)]
      apply congrArg (Draw.expect (S (group j)))
      funext p
      have here (x : Roots K k) :
          read (Function.update x (group j) p) (o + width n + W * width n) = p :=
        (fresh _ j pos.le).trans (Function.update_self _ _ _)
      simp only [here, ← Driver.ticks]
      rw [Driver.overlap]
      apply congrArg (fun C => D.empty.wait hn (o + width n) (width n) (W * width n) C φ)
      funext χ
      rw [Draw.expect_instrument]
      congr 1
      funext b ξ
      exact hh b _ (fresh.after_load p j pos) ξ y

end Clock

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
