/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Network

/-!
# Equality of complete adaptive laws at every physical draw

The tape correspondence is used inside each controller branch.
No property of a conditional fault law is required. The compared
process can have a different global phase on every hidden record.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet Roots RegisterKet)
open Sweep.Latency (compile steps)
open Sweep.Latency.Concurrent (group)

variable {Y : Type} [DecidableEq Y]

section Program

variable {n m k s : ℕ}

theorem eval_match {P Q : Register.Instrument n m}
    (h : SameProcess (liftInstrument P) (liftInstrument Q))
    {C V : F2 → (SurfReg n m → ℂ) → ℝ}
    (eq : ∀ b ψ, C b ψ = V b ψ) (hom : Bell.Homogeneous V) (ψ : SurfReg n m → ℂ) :
    P.eval C ψ = Q.eval V ψ := by
  obtain ⟨e, he⟩ := h.records (Phase.refl ψ)
  refine Fintype.sum_equiv e _ _ fun t => ?_
  obtain ⟨hb, c, hc, hv⟩ := he t
  change P.bit t = Q.bit (e t) at hb
  change Q.op (e t) *ᵥ ψ = c • (P.op t *ᵥ ψ) at hv
  change C (P.bit t) (P.op t *ᵥ ψ) = V (Q.bit (e t)) (Q.op (e t) *ᵥ ψ)
  rw [hb, hv, eq, hom _ _ _, hc, one_mul]

theorem controller_same (P : Controller n s Y k) (D E : Implementation n m k s)
    (ok : ∀ i j a, SameProcess (liftInstrument (D i j a)) (liftInstrument (E i j a)))
    (ψ : SurfReg n m → ℂ) (y : Y) : P.eval D ψ y = P.eval E ψ y := by
  induction P generalizing ψ with
  | output => rfl
  | step c g next ih =>
    rw [Controller.eval, Controller.eval]
    refine eval_match (ok 0 c g) ?_ ?_ ψ
    · exact fun b φ => ih b _ _ (fun i => ok i.succ) φ
    · exact fun b x φ => (next b).eval_smul _ x φ y

end Program

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def program (ω : Ω) (R : Roots K k) :
    Implementation (n + 1) (K + 1) (steps n (Timing.ticks K r) k) 1 :=
  fun i _ => actual (row path L ω i) (R (group i))

variable (hn : 0 < n) (P : Logical.Circuit n Y k)

noncomputable def evaluate (ω : Ω) (ψ : RegisterKet n (K + 1)) (y : Y) :=
  (roots path L ω).expect fun R =>
    (compile hn (Timing.ticks K r) P).eval (program path L ω R) ψ y

noncomputable def output [Fintype Ω] (μ : Ω → ℝ) (ψ : Logical.State n) (y : Y) :=
  ∑ ω, μ ω * evaluate path L hn P ω (encode (K + 1) ψ) y

theorem evaluate_eq (ω : Ω) (ψ : RegisterKet n (K + 1)) :
    evaluate path L hn P ω ψ =
      Relay.evaluate (comparePath path) (compareLabels path L) hn P ω ψ := by
  funext y
  unfold evaluate Relay.evaluate
  apply (roots_same path L ω).expect
  intro x z h
  exact controller_same _ _ _ (fun i _ a => actual_same
    (row_same path L ω i) (h (group i)) a) ψ y

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
