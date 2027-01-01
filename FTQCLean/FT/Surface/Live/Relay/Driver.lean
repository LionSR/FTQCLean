/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Output

/-!
# Evaluating the live controller at a fixed table of packets

The earlier elapsed-sweep lemmas use a driver with an encoded patch
argument. At a fixed table the driver here reads only the live packet
at the current address. Its encoded argument is unused. Every wait is
independent of the table, which permits sampling on demand.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Clock

open Sweep (width idle)
open Sweep.Latency (steps count pairs step_size)
open Sweep.Latency.Concurrent (atPair group block block_pos)
open Sweep.Latency.Concurrent.Live (Driver)

variable {n m k : ℕ} {Y : Type} [DecidableEq Y]

structure Bank (n m : ℕ) where
  use : ℕ → Packet m → Act (n + 1) → Instrument (n + 1) m
  free : ∀ i p a, Device.Clifford a → use i p a = use i (Packet.zero m) a

namespace Bank

variable (D : Bank n m) (v : ℕ → Packet m)

noncomputable def fixed : Driver n m where
  act i _ := D.use i (v i)
  free _ _ _ _ := rfl

noncomputable def empty := D.fixed fun _ => Packet.zero m

noncomputable def run (P : Controller (n + 1) 1 Y k) (o : ℕ) :=
  (D.fixed v).fixed (fun _ => resetZero m) P o

variable (hn : 0 < n) (W : ℕ)

theorem wait_eq (o j w : ℕ) (C : RegisterKet n m → ℝ) (ψ : RegisterKet n m) :
    (D.fixed v).wait hn o j w C ψ = D.empty.wait hn o j w C ψ := by
  induction w generalizing j o ψ with
  | zero => rfl
  | succ w ih =>
    rw [Driver.wait, Driver.wait]
    have e : (D.fixed v).act o (resetZero m) (idle hn (atPair n j)) =
        D.empty.act o (resetZero m) (idle hn (atPair n j)) :=
      D.free _ _ _ (by trivial)
    rw [e, funext (ih (o + 1) (j + 1))]

theorem short (o : ℕ) (c : Fin 1) (a : Act (n + 1)) (free : Device.Clifford a)
    (next : F2 → Controller (n + 1) 1 Y k) (ψ : RegisterKet n m) (y : Y) :
    D.run v (Sweep.Latency.insert hn W (.step c a next)) o ψ y =
      D.empty.wait hn o 0 (width n) (fun φ =>
        (D.use (o + width n) (Packet.zero m) a).eval
          (fun b χ => D.run v (Sweep.Latency.insert hn W (next b)) (o + width n + 1) χ y) φ) ψ := by
  unfold run
  rw [Driver.short _ _ _ _ _ _ _ free, wait_eq]
  have e : (D.fixed v).act (o + width n) (resetZero m) a =
      D.use (o + width n) (Packet.zero m) a := D.free _ _ _ free
  simp only [e]

theorem extended (o : ℕ) (c : Fin 1) (i : Fin (n + 1))
    (next : F2 → Controller (n + 1) 1 Y k) (ψ : RegisterKet n m) (y : Y) :
    D.run v (Sweep.Latency.insert hn W (.step c (.read i .t) next)) o ψ y =
      D.empty.wait hn o 0 (width n)
        (D.empty.wait hn (o + width n) (width n) (W * width n)
          (fun φ => (D.use (o + width n + W * width n) (v (o + width n + W * width n))
            (.read i .t)).eval (fun b χ => D.run v (Sweep.Latency.insert hn W (next b))
              (o + width n + W * width n + 1) χ y) φ)) ψ := by
  unfold run
  rw [Driver.extended _ _ _ _ _ _ (.read i .t) rfl, wait_eq]
  apply congrArg (fun C => D.empty.wait hn o 0 (width n) C ψ)
  funext φ
  rw [wait_eq]
  rfl

end Bank

end Clock

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
